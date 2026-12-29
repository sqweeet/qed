//! The unknowns of one function. Their machine ranges live here instead of in
//! every path, and the solver adds the range of each unknown it meets.

/// What a counterexample that picks a value for the unknown is worth.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// An input or an unconstrained local: any value in range is possible.
    Free,
    /// A field of an object the function borrowed, or a result about which the
    /// called function promises nothing: such a value may never come up.
    Field,
    /// A variable that a loop changes: some values may never come up.
    Loop,
    /// The prover lost track of the real value, so a model proves nothing.
    Lost,
}

#[derive(Debug)]
pub struct Symbol {
    pub name: String,
    /// Inclusive.
    pub range: (i128, i128),
    pub origin: Origin,
}
