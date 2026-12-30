//! Entries of a container that point to another part of the same object, as the
//! pages of a journal point to its pager. Taking one entry out says nothing
//! about the others, and the one that is out must not outlive the pager.

use super::{rejected, runs};

const SHELL: &str = "
    struct Pager { n: int; }
    struct Entry { pager: *Pager; k: int; }
    struct Journal { own entries: *Vec<*Entry>; }
    struct Db { own pager: *Pager; own journal: *Journal; }
    struct Shell { own db: *Db; own dbs: *Vec<*Db>; own spare: *Vec<*Entry>; }
    fn journal() -> *Journal { return new Journal { entries: new_vec<*Entry>() }; }
    fn fresh(n: int) -> *Db {
        let db = new Db { pager: new Pager { n: n }, journal: journal() };
        db.journal.entries.push(new Entry { pager: db.pager, k: 1 });
        db.journal.entries.push(new Entry { pager: db.pager, k: 2 });
        return db;
    }
    fn shell() -> *Shell {
        let s = new Shell { db: fresh(7), dbs: new_vec<*Db>(), spare: new_vec<*Entry>() };
        s.dbs.push(fresh(1));
        s.dbs.push(fresh(2));
        return s;
    }
    fn pop(s: *Shell) -> *Entry { return s.db.journal.entries.pop(); }
    fn cross(s: *Shell) { s.dbs[1].journal.entries.push(s.dbs[0].journal.entries.pop()); }
    fn hand_over(s: *Shell) {
        let j = move s.dbs[0].journal;
        s.dbs[0].journal = journal();
        s.dbs[1].journal = j;
    }
    fn drop_journal(s: *Shell) {
        let j = move s.dbs[0].journal;
        s.dbs[0].journal = journal();
        free(j);
    }
";

#[test]
fn the_other_entries_stay_valid() {
    let main = "
        fn main() {
            let s = shell();
            let e = pop(s);
            println(e.pager.n, s.db.journal.entries[0].pager.n);
            while !s.db.journal.entries.is_empty() {
                let last = s.db.journal.entries.pop();
                println(last.k, last.pager.n);
            }
            s.db.journal.entries.push(new Entry { pager: s.db.pager, k: 5 });
            s.db.journal.entries.clear();
            println(s.db.journal.entries.len, s.db.pager.n);
            drop_journal(s);
            println(s.dbs[1].journal.entries[1].pager.n);
        }";
    runs("sibling_entries_stay", &format!("{SHELL}{main}"), "7 7\n1 7\n0 7\n2\n");
}

/// `body` reads an entry whose pager is gone.
fn outlives(name: &str, body: &str) {
    let source = format!("{SHELL} fn main() {{ let s = shell(); {body} }}");
    rejected(&format!("sibling_{name}"), &source, "E0406", &["'s'"]);
}

/// The journal goes away and comes back. In a function that gets the outer
/// object, the compiler cannot tell this from a move to another `Db`.
#[test]
fn a_journal_that_comes_back_keeps_its_entries() {
    let main = "
        fn turn(db: *Db) {
            let j = move db.journal;
            j.entries.push(new Entry { pager: db.pager, k: 9 });
            db.journal = j;
        }
        fn main() {
            let s = shell();
            turn(s.db);
            turn(s.db);
            println(s.db.journal.entries.len, s.db.journal.entries[3].pager.n);
        }";
    runs("sibling_turn", &format!("{SHELL}{main}"), "4 7\n");
}

#[test]
fn an_entry_must_not_outlive_its_pager() {
    outlives("call", "let e = pop(s); s.db.pager = new Pager { n: 9 }; println(e.pager.n);");
    outlives(
        "direct",
        "let e = s.db.journal.entries.pop(); s.db.pager = new Pager { n: 9 }; println(e.pager.n);",
    );
    outlives("rest", "let e = pop(s); s.db.pager = new Pager { n: 9 }; println(s.db.journal.entries[0].pager.n);");
    outlives("kept", "s.spare.push(s.db.journal.entries.pop()); s.db = fresh(3); println(s.spare[0].pager.n);");
}

#[test]
fn an_entry_moved_to_another_object_still_borrows() {
    let after = "let d = s.dbs.remove(0); free(d); println(s.dbs[0].journal.entries[0].pager.n);";
    outlives("cross_call", &format!("cross(s); {after}"));
    outlives(
        "cross_direct",
        &format!("s.dbs[1].journal.entries.push(s.dbs[0].journal.entries.pop()); {after}"),
    );
    outlives("journal_call", &format!("hand_over(s); {after}"));
    outlives(
        "journal_direct",
        &format!("let j = move s.dbs[0].journal; s.dbs[0].journal = journal(); s.dbs[1].journal = j; {after}"),
    );
}
