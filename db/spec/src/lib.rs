//! The vocabulary the database's layers share (docs/db/architecture.md): byte strings and their order (`bytes`), the
//! disk premise (`disk`), and the seams between layers (`seams`). Specifications and traits only; no layer's code.
pub mod bytes;
pub mod disk;
pub mod lift;
pub mod seams;
pub mod serial;
