mod heap;

#[global_allocator]
static HEAP: heap::Heap = heap::Heap;

fn main() {
    qed::cli::run();
}
