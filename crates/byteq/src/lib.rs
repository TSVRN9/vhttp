//! Byte buffers with proved growth (9b2): `CapVec`, a `Vec` that is never pushed past the capacity it was created
//! with, so it never reallocates; `avl` (9b1, moved from quic in 9b3), a verified AVL tree keyed by `u64` with a
//! ghost cost per op; `budget` (9b4), the linear cost budget; `room`,
//! the constructors that count the bytes they ask for; `live`, a meter of the bytes held, for start-up; and `wipe` (tr-43), the zeroing writes for secrets.
// The `ct::` tool attributes (`wipe`'s labels, read by ctmir) are in every build. Verus and the shipped config
// (.cargo/shipped.toml) enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod arena;
pub mod avl;
pub mod budget;
pub mod capvec;
pub mod chunks;
pub mod live;
pub mod queue;
pub mod room;
pub mod wipe;
