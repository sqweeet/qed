//! Loops that free the elements of an array one by one, or give them away: the
//! next element is another one.

use std::collections::BTreeMap;

use super::heap::Heap;
use super::value::{Key, Place};

/// The number of an element, as far as the code shows it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Number {
    Variable(usize),
    Literal(i64),
}

/// An array, and where in its elements the pointer is.
type Column = (Key, usize);

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Steps {
    /// Pointers from the element that has this number now.
    from: BTreeMap<Key, (Column, Number)>,
    /// All stale elements have smaller numbers than this variable, or the same
    /// one if the flag is not set.
    past: BTreeMap<Column, (usize, bool)>,
    /// The only stale element.
    hole: BTreeMap<Column, Number>,
}

impl Steps {
    /// Is this element surely not a stale one?
    pub fn is_good(&self, array: Key, offset: usize, number: Number) -> bool {
        let hole = self.hole.get(&(array, offset));
        match number {
            Number::Variable(slot) => self.past.get(&(array, offset)) == Some(&(slot, true)),
            Number::Literal(at) => matches!(hole, Some(Number::Literal(other)) if *other != at),
        }
    }

    /// The element gets a new value. True if no other one is stale.
    pub fn fill(&mut self, array: Key, offset: usize, number: Number) -> bool {
        let column = (array, offset);
        let is_hole = array != 0 && self.hole.get(&column) == Some(&number);
        if is_hole {
            self.hole.remove(&column);
            self.past.remove(&column);
        }
        is_hole
    }

    /// `ptr = array[number]`.
    pub fn note_load(&mut self, ptr: Key, array: Key, offset: usize, number: Number) {
        if ptr != 0 && array != 0 {
            self.from.insert(ptr, ((array, offset), number));
        }
    }

    /// The object of `ptr` is given away. `places` hold it.
    pub fn note_give<'a>(&mut self, ptr: Key, places: impl Iterator<Item = &'a Place> + Clone, heap: &Heap) {
        let from = self.from.remove(&ptr);
        let only = |column: Column| places.clone().all(|place| (place.key, place.offset) == column);
        let from = from.filter(|(column, _)| only(*column) && !heap.repeats(column.0, column.1));
        let step = from.filter(|(column, number)| !is_stale(heap, *column) || self.is_good(column.0, column.1, *number));
        let first = from.filter(|(column, _)| !is_stale(heap, *column));
        let other = |column: &Column| places.clone().all(|place| place.offset != column.1);
        self.past.retain(|column, _| other(column));
        self.hole.retain(|column, _| other(column));
        if let Some((column, Number::Variable(slot))) = step {
            self.past.insert(column, (slot, false));
        }
        if let Some((column, number)) = first {
            self.hole.insert(column, number);
        }
    }

    /// The variable gets a new value. `grows`: a larger one than before.
    pub fn assign(&mut self, slot: usize, grows: bool) {
        self.from.retain(|_, (_, index)| *index != Number::Variable(slot));
        self.hole.retain(|_, index| *index != Number::Variable(slot));
        self.past.retain(|_, (index, _)| *index != slot || grows);
        for (_, is_past) in self.past.values_mut().filter(|(index, _)| *index == slot) {
            *is_past = true;
        }
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    pub fn rename(&mut self, map: &dyn Fn(Key) -> Key) {
        let column = |(array, offset): Column| (map(array), offset);
        let from = std::mem::take(&mut self.from).into_iter().map(|(ptr, (at, slot))| (map(ptr), (column(at), slot)));
        self.from = from.filter(|(ptr, ((array, _), _))| *ptr != 0 && *array != 0).collect();
        let past = std::mem::take(&mut self.past).into_iter().map(|(at, step)| (column(at), step));
        self.past = past.filter(|((array, _), _)| *array != 0).collect();
        let hole = std::mem::take(&mut self.hole).into_iter().map(|(at, number)| (column(at), number));
        self.hole = hole.filter(|((array, _), _)| *array != 0).collect();
    }

    /// `heap` belongs to this state, `other_heap` to the other one.
    pub fn join(&mut self, other: &Steps, heap: &Heap, other_heap: &Heap) {
        self.from.retain(|ptr, from| other.from.get(ptr) == Some(from));
        let holds = |steps: &Steps, heap: &Heap, column: &Column, step: &(usize, bool)| match steps.past.get(column) {
            Some((slot, is_past)) => *slot == step.0 && (*is_past || !step.1),
            None => !is_stale(heap, *column),
        };
        let same = |steps: &Steps, heap: &Heap, column: &Column, number: &Number| match steps.hole.get(column) {
            Some(other) => other == number,
            None => !is_stale(heap, *column),
        };
        let mine_hole = self.hole.iter().filter(|(column, number)| same(other, other_heap, column, number));
        let their_hole = other.hole.iter().filter(|(column, number)| same(self, heap, column, number));
        self.hole = mine_hole.chain(their_hole).map(|(column, number)| (*column, *number)).collect();
        let mine = self.past.iter().filter(|(column, step)| holds(other, other_heap, column, step));
        let theirs = other.past.iter().filter(|(column, step)| holds(self, heap, column, step));
        self.past = mine.chain(theirs).map(|(column, step)| (*column, *step)).collect();
    }
}

fn is_stale(heap: &Heap, (array, offset): Column) -> bool {
    heap.cells.iter().any(|((_, at), cell)| *at == offset && cell.stale.contains_key(&array))
}
