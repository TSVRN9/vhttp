//! `master::close_wanted` at a connection's end, a witness on each side: a close is owed until the closing or draining period is over, and
//! not from then on (RFC 9000 §10.2: the state may then be discarded, `gone_ok`'s first clause, and no CONNECTION_CLOSE with it).
#![allow(unused_imports)]
use quic::payload::PacketKind;
use vstd::prelude::*;

use crate::exact::*;
use crate::master::*;
use crate::theorem::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# Once its closing or draining state ends, an endpoint SHOULD discard
//# all connection state.
/// One moment before the end the close is still owed: a server that says nothing of an error is refused.
pub proof fn lemma_close_before_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, t: int)
    requires
        end_at(h, cfg, l, a, false) == Some(t),
        time_of(h, a) < t,
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a) && may_answer(h, cfg, l, a),
        !close_in(a, k) && keys_of(h, cfg, l, a, k, 0) is Some && !space_done(h, cfg, l, a, k),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
        k is Handshake ==> hs_offered(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_close_debt(h, cfg, l, a, until, k);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Close(k));
}

/// The rule before this one, that the close stays owed: at the end and after it none is, and the statement refuses no server for the state it dropped.
pub proof fn lemma_close_owed_after_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, t: int)
    requires
        end_at(h, cfg, l, a, false) == Some(t),
        t <= time_of(h, a),
    ensures
        !owes(h, cfg, l, a, until, Duty::Close(k)),
{
    hide(end_at);
}

} // verus!
