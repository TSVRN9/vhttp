//! `master::path_failed` of an address across acts that go on: the steps of the road's half of `chal_run::sends_settled`.
//! A packet the connection follows clears the address it came from; and while the server's clock stands, the address does not
//! fail unless a new send's wait is over already. So a path the connection moves back to, marked or not yet validated, is one
//! a packet came from after every wait.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::counted::lemma_taken_grows;
use crate::master::*;
use crate::theorem::{Addr, Ev, SpecConfig};
use quic::frame::SpecFrame;

verus! {

/// What the path had carried, the longer acts have it carry.
pub(crate) proof fn lemma_carried_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        carried_full(h, a, x),
    ensures
        carried_full(h, b, x),
{
    reveal(answered_in);
    assert(crate::amps::no_drop(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
            assert(a[i] == b[i]);
        }
    }
    crate::amps::lemma_since_all(h, a, x);
    crate::amps::lemma_since_all(h, b, x);
    if answered_in(h, a, x, true) {
        let (i, d) = choose|i: int, d: Seq<u8>| 0 <= i < a.len() && #[trigger] answered_by(a[i], d) && answer_counts(h, a.take(i), x, d, true);
        assert(b[i] == a[i]);
        assert(b.take(i) =~= a.take(i));
        assert(answered_by(b[i], d));
        assert(answered_in(h, b, x, true));
    } else {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
            && ev_peer(h[at]) == x);
        assert(b[i] == a[i]);
    }
}

} // verus!
