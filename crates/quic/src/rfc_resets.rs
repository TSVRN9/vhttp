//! Whose Stateless Resets a connection takes (RFC 9000 §10.3.1): a token is looked for only if the client gave it in a
//! NEW_CONNECTION_ID frame, for a connection ID that we have sent with and that is not retired, neither by the client's Retire
//! Prior To nor by a RETIRE_CONNECTION_ID of ours. All of it is read off the packets received and sent (`reset_told`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api_spec::acks::frames_retire;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[allow(unused_imports)]
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::cid::{reset_match_on, sent_on, tok_is};
#[cfg(verus_keep_ghost)]
use crate::cid_went::{cid_given, gone_on, gone_under, log_given, log_marked, went, went_on};
#[cfg(verus_keep_ghost)]
use crate::api_spec::cid_hist::cid_once;
#[cfg(verus_keep_ghost)]
use crate::conn::{rxq_of, sent_frames};
#[allow(unused_imports)]
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::{contradicts, gave, gives, peer_tied, rets_tied, tok_view, told_prior};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_tied, ends_of, frames_of, log_frames, q_tied, rx_of};

verus! {

/// Each of the client's connection IDs marked as sent with was the Destination Connection ID of a datagram sent.
#[verifier::opaque]
pub open spec fn used_sent(v: SpecConn) -> bool {
    let e = v.cids.peer_cids.entries();
    &&& forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 != 0 ==> gone_under(v.out_log, e[i].1@)
    &&& forall|i: int, p: u64| 0 <= i < e.len() && #[trigger] sent_on(e[i].4, p) ==> gone_on(v.out_log, e[i].1@, p)
}

/// Frame `i` of those received, `g`, gave the connection ID numbered `s` with the token `t`; a datagram of `log` went under it; and
/// it is not retired: no frame of `g` tells us to retire it, and none we sent does.
pub open spec fn reset_by(g: Seq<SpecFrame>, log: Seq<SpecOutDatagram>, i: int, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    &&& 0 <= i < g.len() && gives(g[i], s, c, t)
    &&& s >= told_prior(g)
    &&& !log_frames(log).contains(SpecFrame::RetireConnectionId(s))
    &&& gone_under(log, c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// `t` is the token of such an ID.
pub open spec fn reset_told(v: SpecConn, t: Seq<u8>) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t)
}

/// Frame `j` of packet `i` received gave `t` with the ID `c` numbered `s`, which a datagram went under; we sent no RETIRE_CONNECTION_ID for
/// it, and no packet but the last, whose frames may not all have been acted on, told us to.
pub open spec fn held_at(v: SpecConn, t: Seq<u8>, i: int, j: int, s: u64, c: Seq<u8>) -> bool {
    &&& 0 <= i < v.rx_log.len() && 0 <= j < v.rx_log[i].p.frames.len()
    &&& v.rx_log[i].p.frames[j] matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && seq == s && cid == c && reset_token == t
    &&& gone_under(v.out_log, c)
    &&& !log_frames(v.out_log).contains(SpecFrame::RetireConnectionId(s))
    &&& forall|k: int, l: int| 0 <= k < v.rx_log.len() - 1 && 0 <= l < v.rx_log[k].p.frames.len()
        ==> crate::conn::frame_retires_below(#[trigger] v.rx_log[k].p.frames[l], s)
}

/// What the logs say of the token `t` a connection drained for: one to take (`reset_told`, an open connection's), or one that was.
pub open spec fn token_held(v: SpecConn, t: Seq<u8>) -> bool {
    reset_told(v, t) || exists|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] held_at(v, t, i, j, s, c)
}

/// The logs are all it reads.
pub proof fn lemma_token_held_logs(a: SpecConn, b: SpecConn, t: Seq<u8>)
    requires
        token_held(a, t),
        b.rx_log == a.rx_log,
        b.out_log == a.out_log,
    ensures
        token_held(b, t),
{
    if reset_told(a, t) {
        let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(a.rx_log)), a.out_log, i, s, c, t);
        assert(reset_by(frames_of(rx_of(b.rx_log)), b.out_log, i, s, c, t));
    } else {
        let (i, j, s, c) = choose|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] held_at(a, t, i, j, s, c);
        assert(held_at(b, t, i, j, s, c));
    }
}

/// The frames of the packets `l` retire no ID past `s`: nor then does any of them in a row.
proof fn lemma_frames_below(l: Seq<RxPkt>, s: u64)
    requires
        forall|k: int, m: int| 0 <= k < l.len() && 0 <= m < l[k].p.frames.len() ==> crate::conn::frame_retires_below(#[trigger] l[k].p.frames[m], s),
    ensures
        forall|q: int| 0 <= q < frames_of(rx_of(l)).len() ==> crate::conn::frame_retires_below(#[trigger] frames_of(rx_of(l))[q], s),
    decreases l.len(),
{
    reveal_with_fuel(rx_of, 2);
    if l.len() > 0 {
        let e = l.drop_last();
        assert forall|k: int, m: int| 0 <= k < e.len() && 0 <= m < e[k].p.frames.len() implies crate::conn::frame_retires_below(
            #[trigger] e[k].p.frames[m], s) by {
            assert(e[k] == l[k]);
        }
        lemma_frames_below(e, s);
        assert forall|q: int| 0 <= q < frames_of(rx_of(l)).len() implies crate::conn::frame_retires_below(#[trigger] frames_of(rx_of(l))[q], s) by {
            let n = rx_of(e).len() as int;
            if q < n {
                assert(frames_of(rx_of(l))[q] == frames_of(rx_of(e))[q]);
            } else {
                assert(frames_of(rx_of(l))[q] == l[l.len() - 1].p.frames[q - n]);
            }
        }
    }
}

/// Each frame of a packet of `l` is one of them in a row.
proof fn lemma_frame_row(l: Seq<RxPkt>, i: int, j: int) -> (q: int)
    requires
        0 <= i < l.len(),
        0 <= j < l[i].p.frames.len(),
    ensures
        0 <= q < frames_of(rx_of(l)).len(),
        frames_of(rx_of(l))[q] == l[i].p.frames[j],
    decreases l.len(),
{
    let e = l.drop_last();
    assert(rx_of(l) == rx_of(e) + crate::rfc_conn::pkt_frames(l.last()));
    if i == l.len() - 1 {
        rx_of(e).len() + j
    } else {
        assert(e[i] == l[i]);
        lemma_frame_row(e, i, j)
    }
}

proof fn lemma_prior_below(g: Seq<SpecFrame>, s: u64)
    requires
        forall|q: int| 0 <= q < g.len() ==> crate::conn::frame_retires_below(#[trigger] g[q], s),
    ensures
        told_prior(g) <= s,
    decreases g.len(),
{
    if g.len() > 0 {
        assert forall|q: int| 0 <= q < g.drop_last().len() implies crate::conn::frame_retires_below(#[trigger] g.drop_last()[q], s) by {
            assert(g.drop_last()[q] == g[q]);
        }
        lemma_prior_below(g.drop_last(), s);
        assert(crate::conn::frame_retires_below(g[g.len() - 1], s));
    }
}

/// A token held that is one to take no more: a frame of the last packet told us to retire its ID.
pub proof fn lemma_held_retired(v: SpecConn, t: Seq<u8>) -> (m: int)
    requires
        token_held(v, t),
        !reset_told(v, t),
    ensures
        v.rx_log.len() > 0,
        0 <= m < v.rx_log.last().p.frames.len(),
        v.rx_log.last().p.frames[m] matches SpecFrame::NewConnectionId { retire_prior_to, .. } && retire_prior_to > 0,
{
    let (i, j, s, c) = choose|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] held_at(v, t, i, j, s, c);
    let (l, x) = (v.rx_log, v.rx_log.last());
    if forall|m: int| 0 <= m < x.p.frames.len() ==> crate::conn::frame_retires_below(#[trigger] x.p.frames[m], s) {
        assert forall|k: int, m: int| 0 <= k < l.len() && 0 <= m < l[k].p.frames.len() implies crate::conn::frame_retires_below(
            #[trigger] l[k].p.frames[m], s) by {
            if k == l.len() - 1 {
                assert(l[k] == x);
            }
        }
        lemma_frames_below(l, s);
        lemma_prior_below(frames_of(rx_of(l)), s);
        let q = lemma_frame_row(l, i, j);
        assert(reset_by(frames_of(rx_of(v.rx_log)), v.out_log, q, s, c, t));
        assert(false);
    }
    choose|m: int| 0 <= m < x.p.frames.len() && !crate::conn::frame_retires_below(#[trigger] x.p.frames[m], s)
}

/// `on_reset_candidate`'s clause: only such a token ends an open connection, and one that was closing drains only for a token the client gave.
pub open spec fn reset_so(old: SpecConn, new: SpecConn, t: Seq<u8>) -> bool {
    &&& old.v_phase_spec() is Open && !(new.v_phase_spec() is Open) ==> reset_told(old, t)
    &&& new.v_phase_spec() is Draining && !(old.v_phase_spec() is Draining) ==> crate::rfc_tokens::token_told(old.rx_log, t)
        && token_held(new, t)
}

/// A reset that moves the end of a closing connection is refused, whichever way and whenever it comes (RFC 9000 §10.2.2, quoted at
/// `lifecycle::shut_went`; docs/rca/2026-12-28-reset-moved-the-end.md).
pub proof fn lemma_reset_moves_end_rejects(old: SpecConn, new: SpecConn, t: Seq<u8>, now: u64)
    requires
        old.v_phase_spec() is Closing,
        new.v_phase_spec() is Draining,
        new.lc.lc.deadline_spec() != old.lc.lc.deadline_spec(),
    ensures
        !crate::api_spec::conn_step::conn_step_on_reset_candidate(old, new, t, now),
{
}

/// An open connection looks for no other token.
pub proof fn lemma_reset_told(v: SpecConn, t: Seq<u8>)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        v.v_reset_matches(t),
    ensures
        reset_told(v, t),
{
    let (q, g, l) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    let e = q.entries();
    unfold::lemma_unfold_v_reset_matches(v, t);
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).4 != 0 && tok_is(e[k].2, t);
    let (s, c) = (e[k].0, e[k].1@);
    let cs = ends_of(v).cs;
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(cs, rxq_of(v).cid_limit, g, q) && rets_tied(l, q)) by {
        reveal(q_tied);
    }
    reveal(peer_tied);
    reveal(rets_tied);
    reveal(used_sent);
    q.lemma_wf();
    assert(q.received_cids().dom().contains(e[k].0));
    assert(gave(cs, g, s, c, crate::rfc_cids::tok_view(e[k].2)));
    let i = choose|i: int| 0 <= i < g.len() && gives(#[trigger] g[i], s, c, t);
    assert(reset_by(g, v.out_log, i, s, c, t));
}

/// An open connection's tokens in the shell's route table are all ones to take, by its logs. So they are after each poll of its updates
/// (`lemma_polled_held`), and until it receives again (`lemma_held_on`): a datagram the table takes for its Stateless Reset is one.
#[verifier::opaque]
pub open spec fn tokens_held(v: SpecConn) -> bool {
    v.v_phase_spec() is Open ==> forall|t: [u8; 16]| #[trigger] v.cids.tokens_registered.contains(t) ==> reset_told(v, t@)
}

/// A step that keeps the registered tokens, the phase and both logs keeps them told.
pub proof fn lemma_held_same(a: SpecConn, b: SpecConn)
    requires
        tokens_held(a),
        b.v_phase_spec() == a.v_phase_spec(),
        b.cids.tokens_registered == a.cids.tokens_registered,
        b.rx_log == a.rx_log,
        b.out_log == a.out_log,
    ensures
        tokens_held(b),
{
    reveal(tokens_held);
    if b.v_phase_spec() is Open {
        assert forall|t: [u8; 16]| #[trigger] b.cids.tokens_registered.contains(t) implies reset_told(b, t@) by {
            assert(a.cids.tokens_registered.contains(t));
            assert(reset_told(a, t@));
            let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(a.rx_log)), a.out_log, i, s, c, t@);
            assert(reset_by(frames_of(rx_of(b.rx_log)), b.out_log, i, s, c, t@));
        }
    }
}

/// The poll registers the tokens looked for.
pub proof fn lemma_polled_held(v: SpecConn)
    requires
        conn_inv(v),
        v.v_tokens_in_sync(),
    ensures
        tokens_held(v),
{
    reveal(tokens_held);
    if v.v_phase_spec() is Open {
        assert forall|t: [u8; 16]| #[trigger] v.cids.tokens_registered.contains(t) implies reset_told(v, t@) by {
            unfold::lemma_unfold_v_tokens_in_sync(v);
            unfold::lemma_unfold_v_reset_matches(v, t@);
            lemma_reset_told(v, t@);
        }
    }
}

/// A call that receives no packet and polls nothing leaves them so: what it sent stays sent, and it retires no ID but those that the
/// client's Retire Prior To names.
pub proof fn lemma_held_on(o: SpecConn, n: SpecConn)
    requires
        tokens_held(o),
        conn_inv(n),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        n.cids.tokens_registered == o.cids.tokens_registered,
        n.rx_log == o.rx_log,
        crate::conn::log_grown(o.out_log, n.out_log),
    ensures
        tokens_held(n),
{
    reveal(tokens_held);
    if n.v_phase_spec() is Open {
        assert forall|t: [u8; 16]| #[trigger] n.cids.tokens_registered.contains(t) implies reset_told(n, t@) by {
            let g = frames_of(rx_of(o.rx_log));
            let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(g, o.out_log, i, s, c, t@);
            let k = choose|k: int| 0 <= k < o.out_log.len() && (#[trigger] o.out_log[k]).packets.len() > 0 && o.out_log[k].packets[0].dcid == c;
            assert(n.out_log[k] == o.out_log[k]);
            let l = log_frames(n.out_log);
            assert(!l.contains(SpecFrame::RetireConnectionId(s))) by {
                let q = n.cids.peer_cids;
                assert(rxq_of(n).peer_cids == q);
                assert(peer_tied(ends_of(n).cs, rxq_of(n).cid_limit, g, q) && rets_tied(l, q)) by {
                    reveal(q_tied);
                }
                reveal(peer_tied);
                reveal(rets_tied);
                if l.contains(SpecFrame::RetireConnectionId(s)) {
                    let x = choose|x: int| 0 <= x < l.len() && l[x] == SpecFrame::RetireConnectionId(s);
                    assert(l[x] is RetireConnectionId);
                }
            }
            assert(reset_by(g, n.out_log, i, s, c, t@));
        }
    }
}

/// The RETIRE_CONNECTION_IDs of the packets `ps` are ones `q` may send if each packet's are.
proof fn lemma_retires_in(ps: Seq<SpecOutPacket>, q: PeerCids)
    requires
        forall|x: int| 0 <= x < ps.len() ==> frames_retire((#[trigger] ps[x]).frames, q),
    ensures
        frames_retire(sent_frames(ps), q),
    decreases ps.len(),
{
    reveal(frames_retire);
    if ps.len() > 0 {
        let r = ps.drop_last();
        assert forall|x: int| 0 <= x < r.len() implies frames_retire((#[trigger] r[x]).frames, q) by {
            assert(r[x] == ps[x]);
        }
        lemma_retires_in(r, q);
        assert(frames_retire(ps.last().frames, q));
    }
}

/// `poll_transmit` retires none but those it may.
pub proof fn lemma_retires_sent(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        crate::api_spec::conn_vocab::v_transmit_ok(old, new, d),
    ensures
        frames_retire(sent_frames(d.packets), old.cids.peer_cids),
{
    unfold::lemma_unfold_v_transmit_ok(old, new, d);
    assert forall|x: int| 0 <= x < d.packets.len() implies frames_retire((#[trigger] d.packets[x]).frames, old.cids.peer_cids) by {
        unfold::lemma_unfold_v_packet_said(new, old, d.packets[x]);
    }
    lemma_retires_in(d.packets, old.cids.peer_cids);
}

/// `t` is a token to take (`reset_told`), of an ID that the client did not contradict (`contradicts`, against §19.15): it gave the ID, its number
/// and the token once each.
pub open spec fn told_alone(v: SpecConn, t: Seq<u8>) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t) && !contradicts(ends_of(v).cs, frames_of(rx_of(v.rx_log)), s, c, t)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// The other way round from `lemma_reset_told`: an open connection looks for every such token (`v_reset_matches`, on which `on_reset_candidate`
/// ends it).
pub proof fn lemma_told_matches(v: SpecConn, t: Seq<u8>)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        told_alone(v, t),
    ensures
        v.v_reset_matches(t),
{
    let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t) && !contradicts(ends_of(v).cs, frames_of(rx_of(v.rx_log)), s, c, t);
    let (q, g, cs) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), ends_of(v).cs);
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(cs, rxq_of(v).cid_limit, g, q) && log_marked(v.out_log, q)) by {
        reveal(q_tied);
    }
    crate::rfc_cids::lemma_given_there(cs, rxq_of(v).cid_limit, g, q, i);
    let rc = q.received_cids();
    assert(s >= q.largest_rpt_spec() && rc[s].0 == c && tok_view(rc[s].1) == Some(t) && cid_once(rc, c)) by {
        reveal(peer_tied);
        assert(gave(cs, g, s, rc[s].0, tok_view(rc[s].1)));
        assert forall|x: u64| #[trigger] rc.dom().contains(x) && rc[x].0 == c implies x == s by {
            assert(gave(cs, g, x, rc[x].0, tok_view(rc[x].1)));
        }
    }
    assert(went(q.entries(), s)) by {
        reveal(log_marked);
    }
    q.lemma_wf();
    reveal(went);
    let k = choose|k: int| 0 <= k < q.entries().len() && (#[trigger] q.entries()[k]).0 == s && q.entries()[k].4 != 0;
    assert(rc[q.entries()[k].0] == (q.entries()[k].1@, q.entries()[k].2));
    assert(tok_is(q.entries()[k].2, t));
    unfold::lemma_unfold_v_reset_matches(v, t);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// `reset_told` of an ID that a datagram went under on path `p`'s slot: what counts for a datagram that came by that path.
pub open spec fn reset_told_on(v: SpecConn, t: Seq<u8>, p: u64) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t) && gone_on(v.out_log, c, p)
}

/// `told_alone`, of an ID that a datagram went under on path `p`'s slot.
pub open spec fn told_alone_on(v: SpecConn, t: Seq<u8>, p: u64) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t) && gone_on(v.out_log, c, p)
        && !contradicts(ends_of(v).cs, frames_of(rx_of(v.rx_log)), s, c, t)
}

/// An open connection looks on a path for no token but of an ID sent with on it.
pub proof fn lemma_reset_told_on(v: SpecConn, t: Seq<u8>, p: u64)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        v.v_reset_matches_on(t, p),
    ensures
        reset_told_on(v, t, p),
{
    let (q, g, l) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), log_frames(v.out_log));
    let e = q.entries();
    unfold::lemma_unfold_v_reset_matches_on(v, t, p);
    let k = choose|k: int| 0 <= k < e.len() && sent_on((#[trigger] e[k]).4, p) && tok_is(e[k].2, t);
    let (s, c) = (e[k].0, e[k].1@);
    let cs = ends_of(v).cs;
    crate::cid_went::lemma_slot_bit(e[k].4, p, p);
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(cs, rxq_of(v).cid_limit, g, q) && rets_tied(l, q)) by {
        reveal(q_tied);
    }
    reveal(peer_tied);
    reveal(rets_tied);
    reveal(used_sent);
    q.lemma_wf();
    assert(q.received_cids().dom().contains(e[k].0));
    assert(gave(cs, g, s, c, crate::rfc_cids::tok_view(e[k].2)));
    let i = choose|i: int| 0 <= i < g.len() && gives(#[trigger] g[i], s, c, t);
    assert(reset_by(g, v.out_log, i, s, c, t) && gone_on(v.out_log, c, p));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# However, the comparison MUST be performed
//# when the first packet in an incoming datagram either cannot be
//# associated with a connection or cannot be decrypted.
/// The other way round from `lemma_reset_told_on`: a datagram that went to path `p` under an ID marked that path's slot, so an open connection
/// looks for its token in what comes by `p` (`cid_went::log_marked`).
pub proof fn lemma_told_matches_on(v: SpecConn, t: Seq<u8>, p: u64)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
        told_alone_on(v, t, p),
    ensures
        v.v_reset_matches_on(t, p),
{
    let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t) && gone_on(v.out_log, c, p)
        && !contradicts(ends_of(v).cs, frames_of(rx_of(v.rx_log)), s, c, t);
    let (q, g, cs) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), ends_of(v).cs);
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(cs, rxq_of(v).cid_limit, g, q) && log_marked(v.out_log, q)) by {
        reveal(q_tied);
    }
    crate::rfc_cids::lemma_given_there(cs, rxq_of(v).cid_limit, g, q, i);
    let rc = q.received_cids();
    assert(s >= q.largest_rpt_spec() && rc[s].0 == c && tok_view(rc[s].1) == Some(t) && cid_once(rc, c)) by {
        reveal(peer_tied);
        assert(gave(cs, g, s, rc[s].0, tok_view(rc[s].1)));
        assert forall|x: u64| #[trigger] rc.dom().contains(x) && rc[x].0 == c implies x == s by {
            assert(gave(cs, g, x, rc[x].0, tok_view(rc[x].1)));
        }
    }
    assert(went_on(q.entries(), s, p)) by {
        reveal(log_marked);
    }
    q.lemma_wf();
    reveal(went_on);
    let k = choose|k: int| 0 <= k < q.entries().len() && (#[trigger] q.entries()[k]).0 == s && sent_on(q.entries()[k].4, p);
    assert(rc[q.entries()[k].0] == (q.entries()[k].1@, q.entries()[k].2));
    assert(tok_is(q.entries()[k].2, t));
    unfold::lemma_unfold_v_reset_matches_on(v, t, p);
}

/// Every datagram sent went under an ID that the client gave: its first, or one of a frame received (`log_given`).
pub proof fn lemma_sent_given(v: SpecConn)
    requires
        conn_inv(v),
        v.v_phase_spec() is Open,
    ensures
        forall|n: int| 0 <= n < v.out_log.len() && (#[trigger] v.out_log[n]).packets.len() > 0 ==> {
            let c = v.out_log[n].packets[0].dcid;
            c == ends_of(v).cs || exists|i: int| 0 <= i < frames_of(rx_of(v.rx_log)).len() && ((#[trigger] frames_of(rx_of(v.rx_log))[i]) matches
                SpecFrame::NewConnectionId { cid, .. } && cid == c)
        },
{
    let (q, g, cs) = (v.cids.peer_cids, frames_of(rx_of(v.rx_log)), ends_of(v).cs);
    assert(rxq_of(v).peer_cids == q);
    assert(peer_tied(cs, rxq_of(v).cid_limit, g, q) && log_given(v.out_log, q.received_cids())) by {
        reveal(q_tied);
    }
    assert forall|n: int| 0 <= n < v.out_log.len() && (#[trigger] v.out_log[n]).packets.len() > 0 implies {
        let c = v.out_log[n].packets[0].dcid;
        c == cs || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches SpecFrame::NewConnectionId { cid, .. } && cid == c)
    } by {
        let c = v.out_log[n].packets[0].dcid;
        let rc = q.received_cids();
        assert(cid_given(rc, c)) by {
            reveal(log_given);
        }
        let s = choose|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == c;
        let t = tok_view(rc[s].1);
        assert(gave(cs, g, s, c, t)) by {
            reveal(peer_tied);
        }
        if !(s == 0 && c == cs && t is None) {
            let i = choose|i: int| 0 <= i < g.len() && t is Some && crate::rfc_cids::gives(#[trigger] g[i], s, c, t->0);
        }
    }
}

// ---- What the statement refuses.

/// The token of an ID that nothing was sent with: the server may not look for it.
pub proof fn lemma_unused_rejects(g: Seq<SpecFrame>, log: Seq<SpecOutDatagram>, i: int, s: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        !gone_under(log, c),
    ensures
        !reset_by(g, log, i, s, c, t),
{
}

/// The token of an ID the client told us to retire.
pub proof fn lemma_retired_rejects(g: Seq<SpecFrame>, log: Seq<SpecOutDatagram>, i: int, s: u64, c: Seq<u8>, t: Seq<u8>)
    requires
        s < told_prior(g),
    ensures
        !reset_by(g, log, i, s, c, t),
{
}

} // verus!
