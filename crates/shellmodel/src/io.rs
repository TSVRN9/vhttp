//! The constants, specs and small lemmas of shell's `io` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::wire::{came, went, Seen};
use crate::theorem::{Addr, MAX_RECV};
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecRand;
use crate::theorem::{DRAW_K, SPARE_OFF};
use byteq::wipe::*;

verus! {

/// The bytes of a pool that go out in the clear or name what does: the three connection pools and the ServerHello random of
/// `quictls`' `Rand`, then `DRAW_K` 8-byte spares a unit redraws colliding CID ranges from (SCT-R10).
pub const OPEN_LEN: usize = SPARE_OFF + 8 * DRAW_K;

/// The bytes of a pool that are secret: the ECDHE scalar and the signature's salt; at boot, the keys.
pub const SEC_LEN: usize = 64;

pub const RAND_POOL: usize = OPEN_LEN + SEC_LEN;

/// One draw (`Io::random`): two pools, the first for a turn's timer, the second for its other unit. One `Rand` event holds
/// both, the first's bytes and then the second's.
pub const RAND_DRAW: usize = 2 * RAND_POOL;

/// The pool `random` filled, split the way `quictls::glue::Rand` is (today's `crates/server` layout): the
/// connection's, the refeed's, the completion's, then TLS's: its ServerHello random, and the secret bytes.
pub open spec fn rand_of(p: Seq<u8>) -> SpecRand {
    SpecRand {
        conn: p.subrange(0, RAND_LEN as int),
        refeed: p.subrange(RAND_LEN as int, 2 * RAND_LEN as int),
        complete: p.subrange(2 * RAND_LEN as int, 3 * RAND_LEN as int),
        tls: p.subrange(3 * RAND_LEN as int, SPARE_OFF as int) + p.subrange(OPEN_LEN as int, RAND_POOL as int),
    }
}

/// The two pools of one draw (`Io::random`): a turn's timer runs on the first, its work on the second.
pub open spec fn first_of(bytes: Seq<u8>) -> Seq<u8> {
    bytes.subrange(0, RAND_POOL as int)
}

pub open spec fn second_of(bytes: Seq<u8>) -> Seq<u8> {
    bytes.subrange(RAND_POOL as int, RAND_DRAW as int)
}

} // verus!
