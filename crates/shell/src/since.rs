//! What the clauses about a datagram read of the acts before it (`master::all_opened`: at the turn's clock read) is what the life's connection had when
//! the datagram's unit came (`calm.rs`): the same keys, packets and TLS.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::heard::*;
use crate::heard_fold::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::opens_here::opens_under;
use crate::theorem::*;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::was_got;

verus! {

/// The acts `a` and `b` heard the same.
#[verifier::opaque]
pub open spec fn heard_alike(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>) -> bool {
    norm(raw(h, a)) == norm(raw(h, b))
}

} // verus!
