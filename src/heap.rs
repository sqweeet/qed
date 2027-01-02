//! The allocator of the `qedc` program. Checking a program makes millions of
//! small, short-lived objects, and a general allocator spent a third of the time
//! on them. Here each thread cuts them from blocks of its own and keeps freed
//! ones in a list per size. Blocks go back to the system when qedc exits.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ptr::null_mut;

/// Sizes are rounded up to a multiple of this. Larger alignments and sizes go
/// to the system.
const STEP: usize = 16;
const CLASSES: usize = 64;
const BLOCK: usize = 1 << 20;

pub struct Heap;

struct Local {
    free: [Cell<*mut u8>; CLASSES + 1],
    next: Cell<*mut u8>,
    left: Cell<usize>,
}

thread_local! {
    // Constant and without a destructor, so using it never allocates and it
    // stays usable while a thread ends.
    static LOCAL: Local = const {
        Local { free: [const { Cell::new(null_mut()) }; CLASSES + 1], next: Cell::new(null_mut()), left: Cell::new(0) }
    };
}

/// None for what the system handles. It follows from the layout alone, so an
/// object is always freed the way it was made, on whatever thread.
fn class(layout: Layout) -> Option<usize> {
    let class = layout.size().div_ceil(STEP);
    (layout.align() <= STEP && (1..=CLASSES).contains(&class)).then_some(class)
}

impl Local {
    fn take(&self, class: usize) -> *mut u8 {
        let free = &self.free[class];
        let object = free.get();
        if !object.is_null() {
            // SAFETY: a freed object holds the address of the next one.
            free.set(unsafe { object.cast::<*mut u8>().read() });
            return object;
        }
        let size = class * STEP;
        if self.left.get() < size {
            // SAFETY: the size is not zero. What is left of the old block is lost.
            let block = unsafe { System.alloc(Layout::from_size_align_unchecked(BLOCK, STEP)) };
            if block.is_null() {
                return block;
            }
            self.next.set(block);
            self.left.set(BLOCK);
        }
        let object = self.next.get();
        // SAFETY: the block has room for the object.
        self.next.set(unsafe { object.add(size) });
        self.left.set(self.left.get() - size);
        object
    }

    /// The object joins the list of this thread, wherever it came from.
    fn give(&self, object: *mut u8, class: usize) {
        let free = &self.free[class];
        // SAFETY: nobody uses the object, and it has at least 16 aligned bytes.
        unsafe { object.cast::<*mut u8>().write(free.get()) };
        free.set(object);
    }
}

// SAFETY: every object is an unused part of a block or comes from the system.
// `alloc_zeroed` and `realloc` have correct default versions for small objects.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        match class(layout) {
            Some(class) => LOCAL.with(|local| local.take(class)),
            None => unsafe { System.alloc(layout) },
        }
    }

    unsafe fn dealloc(&self, object: *mut u8, layout: Layout) {
        match class(layout) {
            Some(class) => LOCAL.with(|local| local.give(object, class)),
            None => unsafe { System.dealloc(object, layout) },
        }
    }

    unsafe fn realloc(&self, object: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller promises that the new size fits a layout.
        let new = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        match (class(layout), class(new)) {
            (None, None) => unsafe { System.realloc(object, layout, size) },
            (old, new) if old == new => object,
            _ => unsafe {
                let copy = self.alloc(new);
                if !copy.is_null() {
                    copy.copy_from_nonoverlapping(object, layout.size().min(size));
                    self.dealloc(object, layout);
                }
                copy
            },
        }
    }
}
