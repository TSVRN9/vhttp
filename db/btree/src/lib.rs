//! A verified B+-tree over an abstract page store (`store::PageStore`): `btree::BTree`'s get, put, delete and scan are
//! proved against a `Map` from keys to values, with page reads logarithmic in the number of entries and every call's
//! page operations bounded. Design: docs/db/btree/design.md. Interface: docs/db/btree/interface.md.
pub mod big;
pub mod btree;
pub mod chain;
pub mod check;
pub mod mem;
pub mod node;
pub mod page;
pub mod order;
pub mod space;
pub mod store;
pub mod tree;
pub mod update;
