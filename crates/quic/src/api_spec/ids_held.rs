//! The client holds no more of our connection IDs than it allows (RFC 9000 §5.1.1): one, the handshake's, until its transport parameters
//! are there, and at most its active_connection_id_limit after. The connection keeps it (`conn_inv`); by the frames, `lemma_ids_held`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::conn::conn_inv;
use crate::api_spec::conn_step::conn_step_poll_transmit;
use crate::api_spec::conn_view::SpecConn;
use crate::cid::*;
use crate::conn::{ids_of, sent_frames};
use crate::datagram::SpecOutDatagram;
use crate::frame::SpecFrame;
use crate::rfc_conn::*;
use crate::tp::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint MUST NOT
//# provide more connection IDs than the peer's limit.
/// Of our connection IDs `l`, with the client's parameters `t`.
#[verifier::opaque]
pub open spec fn ids_allowed(l: LocalCids, t: Option<TransportParams>) -> bool {
    l.active_spec().len() <= 1 || (t matches Some(p) && l.active_spec().len() <= p@.active_connection_id_limit)
}

pub proof fn lemma_allowed_new(l: LocalCids, t: Option<TransportParams>)
    requires
        l.active_spec().len() <= 1,
    ensures
        ids_allowed(l, t),
{
    reveal(ids_allowed);
}

/// The parameters came.
pub proof fn lemma_allowed_tp(l: LocalCids, t: Option<TransportParams>)
    requires
        ids_allowed(l, None),
    ensures
        ids_allowed(l, t),
{
    reveal(ids_allowed);
}

/// One more was issued, within the limit.
pub proof fn lemma_allowed_issue(l: LocalCids, p: TransportParams)
    requires
        l.active_spec().len() <= p@.active_connection_id_limit,
    ensures
        ids_allowed(l, Some(p)),
{
    reveal(ids_allowed);
}

/// No more are in use than were.
pub proof fn lemma_allowed_less(l: LocalCids, l2: LocalCids, t: Option<TransportParams>)
    requires
        ids_allowed(l, t),
        l2.active_spec().len() <= l.active_spec().len(),
    ensures
        ids_allowed(l2, t),
{
    reveal(ids_allowed);
}

/// Numbers of IDs in use are no more than those.
proof fn lemma_count(a: Seq<LocalEntry>, s: Set<u64>)
    requires
        forall|q: u64| #[trigger] s.contains(q) ==> local_has_seq(a, q),
    ensures
        s.finite(),
        s.len() <= a.len(),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(s =~= Set::<u64>::empty());
    } else {
        let (b, x) = (a.drop_last(), a.last().0);
        let r = s.remove(x);
        assert forall|q: u64| #[trigger] r.contains(q) implies local_has_seq(b, q) by {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == q;
            assert(b[i].0 == q);
        }
        lemma_count(b, r);
        assert(s =~= r || s =~= r.insert(x));
    }
}

/// The numbers `s` were issued, and the client retired none of them: they are at most its limit.
pub proof fn lemma_ids_held(l: LocalCids, t: TransportParams, s: Set<u64>)
    requires
        ids_allowed(l, Some(t)),
        forall|q: u64| #[trigger] s.contains(q) ==> q < l.issued().len() && !id_ended(l, q),
    ensures
        s.len() <= 1 || s.len() <= t@.active_connection_id_limit,
{
    reveal(ids_allowed);
    lemma_count(l.active_spec(), s);
}

// =====================================================================================================================
// By the frames
// =====================================================================================================================

/// Each of our IDs that datagram `d` gives is in use by the connection `v`.
#[verifier::opaque]
pub open spec fn ids_live(v: SpecConn, d: SpecOutDatagram) -> bool {
    let y = ids_of(sent_frames(d.packets));
    forall|i: int| 0 <= i < y.len() ==> local_has_seq(v.cids.local_cids.active_spec(), (#[trigger] y[i]).0)
}

pub proof fn lemma_ids_live(o: SpecConn, v: SpecConn, d: SpecOutDatagram)
    requires
        crate::conn::conn_ids_sent(o, v, Some(d)),
        o.cids.local_cids.active_spec() == v.cids.local_cids.active_spec(),
    ensures
        ids_live(v, d),
{
    reveal(ids_live);
    lemma_stale_none(o.cids.local_cids.sent_spec(), ids_of(sent_frames(d.packets)), v.cids.local_cids.active_spec());
}

/// Our ID number `q` was given in one of the frames `s`.
pub open spec fn id_given_in(s: Seq<SpecFrame>, q: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i] matches SpecFrame::NewConnectionId { seq, .. } && seq == q)
}

proof fn lemma_given_of(s: Seq<SpecFrame>, q: u64) -> (i: int)
    requires
        id_given_in(s, q),
    ensures
        0 <= i < ids_of(s).len(),
        ids_of(s)[i].0 == q,
    decreases s.len(),
{
    let x = choose|x: int| 0 <= x < s.len() && (#[trigger] s[x] matches SpecFrame::NewConnectionId { seq, .. } && seq == q);
    let b = s.drop_last();
    if x == s.len() - 1 {
        ids_of(b).len() as int
    } else {
        assert(b[x] == s[x]);
        lemma_given_of(b, q)
    }
}

proof fn lemma_ids_append(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        ids_of(a + b) == ids_of(a) + ids_of(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(ids_of(a) + ids_of(b) =~= ids_of(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_ids_append(a, b.drop_last());
        assert(ids_of(a + b) =~= ids_of(a) + ids_of(b));
    }
}

/// Datagram `d`, that `poll_transmit` gave: our IDs `s`, each the handshake's or given before or in `d`, and none retired by a frame received but one that
/// `d` gives, are no more than the client allows.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_held(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram, s: Set<u64>)
    requires
        conn_step_poll_transmit(o, v, now, Some(d)),
        conn_inv(v),
        v.v_phase_spec() is Open,
        forall|q: u64| #[trigger] s.contains(q) ==> id_given_in(sent_frames(d.packets), q) || (q == 0 || id_given_in(
            log_frames(o.out_log),
            q,
        )) && !frames_of(rx_of(v.rx_log)).contains(SpecFrame::RetireConnectionId(q)),
    ensures
        s.len() <= 1 || (v.hs.peer_tp matches Some(t) && s.len() <= t@.active_connection_id_limit),
{
    hide(crate::api_spec::conn_vocab::v_transmit_ok);
    let l = v.cids.local_cids;
    let y = ids_of(sent_frames(d.packets));
    assert(ids_live(v, d));
    assert(conn_tied(v));
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(v);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(o);
    assert(v.out_log.drop_last() =~= o.out_log);
    lemma_ids_append(log_frames(o.out_log), sent_frames(d.packets));
    assert(q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, crate::conn::rxq_of(v)));
    assert(ids_gone(frames_of(rx_of(v.rx_log)), l)) by {
        reveal(q_tied);
    }
    assert(l.sent_spec() == ids_of(log_frames(v.out_log))) by {
        reveal(ids_logged);
    }
    l.lemma_wf();
    reveal(local_sent_ok);
    reveal(ids_live);
    assert forall|q: u64| #[trigger] s.contains(q) implies q < l.issued().len() && !id_ended(l, q) by {
        if id_given_in(sent_frames(d.packets), q) {
            let i = lemma_given_of(sent_frames(d.packets), q);
            assert(local_has_seq(l.active_spec(), y[i].0));
        } else {
            if q != 0 {
                let i = lemma_given_of(log_frames(o.out_log), q);
                assert(l.sent_spec()[i] == ids_of(log_frames(o.out_log))[i]);
            }
            reveal(ids_gone);
        }
    }
    reveal(ids_allowed);
    lemma_count(l.active_spec(), s);
}

} // verus!
