//! Nodes that a container owns, linked with plain pointers: queues, caches,
//! graphs. A plain field of a local is null until something is stored in it.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/map { Map, new_map };
import std/option { Option };
import std/vec { Vec, new_vec };
struct Node { n: int; next: *Node; prev: *Node; }
struct Queue { own all: *Vec<*Node>; first: *Node; last: *Node; }
struct App { own q: *Queue; n: int; }
fn node(n: int) -> *Node { return new Node { n: n, next: null, prev: null }; }
fn queue() -> *Queue { return new Queue { all: new_vec<*Node>(), first: null, last: null }; }
fn add(q: *Queue, n: int) {
    q.all.push(node(n));
    let e = q.all.get(q.all.len - 1);
    if q.last == null { q.first = e; } else { q.last.next = e; e.prev = q.last; }
    q.last = e;
}
fn show(q: *Queue) { let e = q.first; while e != null { print(e.n, ""); e = e.next; } println(""); }
// Nobody owns the node that is stored here.
fn lost() -> *Queue { let q = queue(); q.last = node(3); return q; }
"#;

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn nodes_of_a_container_link_to_each_other() {
    good(
        "queue",
        r#"fn main() {
            let q = queue(); let r = new Queue { all: new_vec<*Node>(), first: null, last: null };
            for i in 0..3 { add(q, i); add(r, 10 * i); }
            show(q); show(r); println(q.last.prev.n);
        }"#,
        "0 1 2 \n0 10 20 \n1\n",
    );
    good(
        "queue_in_place",
        r#"fn main() {
            let q = queue();
            for i in 0..3 {
                q.all.push(node(i)); let e = q.all.get(q.all.len - 1);
                if q.last == null { q.first = e; } else { q.last.next = e; }
                q.last = e;
            }
            show(q);
        }"#,
        "0 1 2 \n",
    );
    good(
        "queue_inside",
        r#"impl App { fn step(self) { add(self.q, self.n); self.n += 1; } }
        fn main() { let a = new App { q: queue(), n: 5 }; a.step(); a.step(); show(a.q); add(a.q, 1); show(a.q); }"#,
        "5 6 \n5 6 1 \n",
    );
}

#[test]
fn a_cache_keeps_its_entries_in_order() {
    good(
        "lru",
        r#"struct Entry { own key: str; own value: str; prev: *Entry; next: *Entry; }
        struct Cache { own all: *Vec<*Entry>; own index: *Map<str, int>; head: *Entry; tail: *Entry; }
        impl Cache {
            fn unlink(self, e: *Entry) {
                if e.prev != null { e.prev.next = e.next; } else { self.head = e.next; }
                if e.next != null { e.next.prev = e.prev; } else { self.tail = e.prev; }
                e.prev = null; e.next = null;
            }
            fn front(self, e: *Entry) {
                e.next = self.head;
                if self.head != null { self.head.prev = e; }
                self.head = e;
                if self.tail == null { self.tail = e; }
            }
            fn put(self, k: str, v: str) {
                match self.index.get(k) {
                    Option.Some(i) => { if i >= 0 && i < self.all.len { let e = self.all.get(i); e.value = v; self.unlink(e); self.front(e); } }
                    Option.None => {
                        self.all.push(new Entry { key: k, value: v, prev: null, next: null });
                        self.index.insert(k, self.all.len - 1);
                        self.front(self.all.get(self.all.len - 1));
                    }
                }
            }
            fn keys(self) { let e = self.head; while e != null { print(e.key, e.value, ""); e = e.next; } println(self.tail.key); }
        }
        fn main() {
            let c = new Cache { all: new_vec<*Entry>(), index: new_map<str, int>(), head: null, tail: null };
            c.put("a", "1"); c.put("b", "2"); c.put("c", "3"); c.keys(); c.put("a", "4"); c.keys();
        }"#,
        "c 3 b 2 a 1 a\na 4 c 3 b 2 b\n",
    );
}

/// `k` takes the pointer of unknown origin, then the queue ends.
#[test]
fn a_pointer_of_unknown_origin_may_lead_anywhere() {
    let queues = [
        ("lost_here", "", "let q = queue(); q.last = node(3);"),
        ("lost_result", "", "let q = lost();"),
        ("lost_popped", "", "let v = new_vec<*Queue>(); v.push(lost()); let q = v.pop();"),
        ("lost_element", "", "let v = new_vec<*Queue>(); v.push(lost()); let q = v.get(0);"),
        ("lost_field", "", "let a = new App { q: queue(), n: 1 }; a.q = lost(); let q = a.q;"),
        ("lost_taken", "", "let a = new App { q: lost(), n: 1 }; let q = move a.q;"),
        ("lost_moved", "fn hold(q: *Queue, own n: *Node) { q.last = n; }", "let q = queue(); hold(q, node(3));"),
        ("lost_callback", "fn odd(q: *Queue) { q.last = node(3); } fn run(f: fn(*Queue) -> void, q: *Queue) { f(q); }", "let q = queue(); run(odd, q);"),
        ("lost_swapped", "fn swap(q: *Queue, r: *Queue) { q.last = r.last; }", "let q = queue(); let r = lost(); swap(q, r);"),
        ("lost_array", "", "let q = queue(); let nodes = [node(3), node(4)]; q.last = nodes[0];"),
        ("lost_extern", "extern fn calloc(n: int, size: int) -> *Node;", "let q = queue(); q.last = calloc(1, 64);"),
        (
            "lost_extern_argument",
            "extern fn calloc(n: int, size: int) -> *Node; fn put(q: *Queue, n: *Node) { q.last = n; }",
            "let q = queue(); put(q, calloc(1, 64));",
        ),
    ];
    for (name, items, make) in queues {
        let body = format!("{items} fn main() {{ let k = queue(); {{ {make} k.last = q.last; add(q, 1); }} println(k.last.next.n); }}");
        rejected(name, &format!("{HEAD}{body}"), "E0406", &["does not live long enough to be stored here"]);
    }
}

#[test]
fn a_node_goes_to_its_owner_first() {
    rejected(
        "queue_early",
        &format!(
            "{HEAD}fn put(q: *Queue, n: int) {{ let e = node(n); if q.last != null {{ q.last.next = e; }} q.all.push(e); }}
            fn main() {{ let q = queue(); put(q, 1); show(q); }}"
        ),
        "E0406",
        &["'e' does not live long enough", "list.push(e); item.next = list.get(list.len - 1);"],
    );
}

#[test]
fn a_known_pointer_ends_with_its_owner() {
    rejected(
        "queue_longer",
        &format!(
            "{HEAD}fn main() {{ let r = queue(); add(r, 7); {{ let q = queue(); q.last = r.last; add(q, 1); }} println(r.last.next.n); }}"
        ),
        "E0406",
        &["points to freed memory", "'q'"],
    );
}

const GROW: &str = "fn grow(own q: *Queue, n: int) -> *Queue { if n == 0 { return q; } add(q, n); return grow(q, n - 1); }
    fn end(own q: *Queue) { add(q, 1); show(q); }
";

#[test]
fn a_function_that_owns_a_queue_links_its_nodes() {
    good(
        "queue_owned",
        &format!("{GROW}fn main() {{ let q = grow(queue(), 3); show(q); let r = grow(q, 2); show(r); end(r); end(queue()); }}"),
        "3 2 1 \n3 2 1 2 1 \n3 2 1 2 1 1 \n1 \n",
    );
    // The queue ends in the function, and `r.last` would lead to its node.
    let programs = [
        ("queue_leads_out", "let r = queue(); add(r, 7); let q = queue(); q.last = r.last; end(q); println(r.last.next.n);"),
        ("queue_lost", "let r = queue(); let q = lost(); r.last = q.last; end(q); println(r.last.next.n);"),
        (
            "queue_neighbour",
            "let v = new_vec<*Queue>(); v.push(queue()); v.push(queue()); add(v.get(0), 7); v.get(1).last = v.get(0).last;
             end(v.pop()); println(v.get(0).last.next.n);",
        ),
    ];
    for (name, body) in programs {
        rejected(
            name,
            &format!("{HEAD}{GROW}fn main() {{ {body} }}"),
            "E0406",
            &["'end' stores a part of", "which may lead to another object"],
        );
    }
    // What the function linked is known after it returns.
    rejected(
        "queue_shorter",
        &format!(
            "{HEAD}{GROW}fn main() {{ let q = queue(); add(q, 0); q = grow(q, 1); q.last = null; q.all.pop(); println(q.first.next.n); }}"
        ),
        "E0406",
        &["points to freed memory"],
    );
}
