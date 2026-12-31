//! Loops that free the elements of an array one by one, or give them away: the
//! next element is another one.

use std::collections::BTreeMap;

use super::heap::Heap;
use super::value::{Key, Place};

/// An array, and where in its elements the pointer is.
type Column = (Key, usize);

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Steps {
    /// Pointers from the element whose number is in this variable now.
    from: BTreeMap<Key, (Column, usize)>,
    /// All stale elements have smaller numbers than this variable, or the same
    /// one if the flag is not set.
    past: BTreeMap<Column, (usize, bool)>,
}

impl Steps {
    pub fn is_past(&self, array: Key, offset: usize, slot: usize) -> bool {
        self.past.get(&(array, offset)) == Some(&(slot, true))
    }

    /// `ptr = array[slot]`.
    pub fn note_load(&mut self, ptr: Key, array: Key, offset: usize, slot: usize) {
        if ptr != 0 && array != 0 {
            self.from.insert(ptr, ((array, offset), slot));
        }
    }

    /// The object of `ptr` is given away. `places` hold it.
    pub fn note_give<'a>(&mut self, ptr: Key, places: impl Iterator<Item = &'a Place> + Clone, heap: &Heap) {
        let from = self.from.remove(&ptr);
        let only = |column: Column| places.clone().all(|place| (place.key, place.offset) == column);
        let step = from.filter(|(column, slot)| {
            only(*column) && (!is_stale(heap, *column) || self.is_past(column.0, column.1, *slot))
        });
        match step {
            Some((column, slot)) => {
                self.past.insert(column, (slot, false));
            }
            None => self.past.retain(|column, _| places.clone().all(|place| place.offset != column.1)),
        }
    }

    /// The variable gets a new value. `grows`: a larger one than before.
    pub fn assign(&mut self, slot: usize, grows: bool) {
        self.from.retain(|_, (_, index)| *index != slot);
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
    }

    /// `heap` belongs to this state, `other_heap` to the other one.
    pub fn join(&mut self, other: &Steps, heap: &Heap, other_heap: &Heap) {
        self.from.retain(|ptr, from| other.from.get(ptr) == Some(from));
        let holds = |steps: &Steps, heap: &Heap, column: &Column, step: &(usize, bool)| match steps.past.get(column) {
            Some((slot, is_past)) => *slot == step.0 && (*is_past || !step.1),
            None => !is_stale(heap, *column),
        };
        let mine = self.past.iter().filter(|(column, step)| holds(other, other_heap, column, step));
        let theirs = other.past.iter().filter(|(column, step)| holds(self, heap, column, step));
        self.past = mine.chain(theirs).map(|(column, step)| (*column, *step)).collect();
    }
}

fn is_stale(heap: &Heap, (array, offset): Column) -> bool {
    heap.cells.iter().any(|((_, at), cell)| *at == offset && cell.stale.contains_key(&array))
}
