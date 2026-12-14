//! Byte buffers with proved growth (9b2): `CapVec`, a `Vec` that is never pushed past the capacity it was created
//! with, so it never reallocates; `avl` (9b1, moved from quic in 9b3), a verified AVL tree keyed by `u64` with a
//! ghost cost per op; and `budget` (9b4), the linear cost budget.
pub mod arena;
pub mod avl;
pub mod budget;
pub mod capvec;
pub mod chunks;
pub mod queue;
