//! A verified B+-tree over an abstract page store (`store::PageTxn`): `btree::BTree`'s get, put, delete and scan are
//! proved against a `Map` from keys to values, with page reads logarithmic in the number of entries and every call's
//! page operations bounded. Design: docs/db/btree/design.md. Interface: docs/db/btree/interface.md.
pub mod btree;
pub mod mem;
pub mod node;
pub mod order;
pub mod store;
pub mod tree;
pub mod unique;
pub mod update;
