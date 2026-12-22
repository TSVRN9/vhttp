//! The vocabulary the database's layers share (docs/db/architecture.md): byte strings and their order (`bytes`), the
//! seams between layers and crash safety across them (`seams`, `lift`), and serializability (`serial`). Specifications and
//! traits only; no layer's code.
pub mod bytes;
pub mod lift;
pub mod seams;
pub mod serial;
pub mod walk;
