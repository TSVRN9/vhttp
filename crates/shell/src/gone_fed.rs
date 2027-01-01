//! A packet taken right after TLS's call (`fed_kept`): a pump hands TLS what waits and then takes the 1-RTT packet it had kept (RFC 9001 §5.7).
//! What `gone_excused` still excuses of the bytes TLS had before the packet that ended, or was last heard by, a connection is this alone. Both
//! are of the acts without loss recovery's, so they hold alike with and without them (`strip`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use quic::payload::PacketKind;

verus! {

/// What stands before act `s`, recovery's acts aside, is bytes for TLS.
pub open spec fn just_fed(a: Seq<Act>, s: int) -> bool {
    strip(a.take(s)).len() > 0 && strip(a.take(s)).last() is Tls
}

/// A datagram came in after the draw `h[r]` and before the datagram `h[at]`: so a call of TLS with that draw was not of the turn that took
/// up `h[at]`.
#[verifier::opaque]
pub open spec fn came_between(h: Seq<Ev>, r: int, at: int) -> bool {
    exists|i: int| r < i < at && 0 <= i < h.len() && (#[trigger] h[i]) is Recv
}

/// ... act `s` is a 1-RTT packet, and no datagram came in between that call's turn and the packet's datagram: a kept packet taken by the
/// call that completed the handshake (RFC 9001 §5.7).
pub open spec fn fed_kept(h: Seq<Ev>, a: Seq<Act>, s: int) -> bool {
    &&& just_fed(a, s) && a[s]->Opened_p.kind is OneRtt
    &&& !came_between(h, strip(a.take(s)).last()->Tls_rand, a[s]->Opened_at)
}

/// Act `s` of `a` is the last packet taken: nothing was taken or done by an open connection after it.
pub open spec fn last_taken(a: Seq<Act>, s: int) -> bool {
    &&& 0 < s < a.len() && a[s] is Opened && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
}

/// A call of TLS right before.
pub proof fn lemma_before_fed(a: Seq<Act>, s: int)
    requires
        0 < s <= a.len(),
        a[s - 1] is Tls,
    ensures
        just_fed(a, s),
{
    assert(a.take(s).last() == a[s - 1]);
}

/// The call that `just_fed` speaks of.
pub proof fn lemma_just_fed(a: Seq<Act>, s: int) -> (t: int)
    requires
        0 <= s <= a.len(),
        just_fed(a, s),
    ensures
        0 <= t < s,
        a[t] is Tls,
        forall|k: int| t < k < s ==> is_rec(#[trigger] a[k]),
    decreases s,
{
    if s == 0 {
        assert(a.take(0) =~= Seq::<Act>::empty());
        assert(false);
        0
    } else {
        assert(a.take(s).drop_last() =~= a.take(s - 1));
        assert(a.take(s).last() == a[s - 1]);
        if is_rec(a[s - 1]) {
            lemma_just_fed(a, s - 1)
        } else {
            s - 1
        }
    }
}

} // verus!
