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
use crate::cid::tok_is;
#[cfg(verus_keep_ghost)]
use crate::cid_went::{gone_under, log_marked, went};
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
use crate::rfc_conn::{conn_tied, ends_of, frames_of, log_frames, pkt_frames, q_tied, rx_of};
#[cfg(verus_keep_ghost)]
use crate::rfc_tokens::{cid_at, cid_told, recorded_told, tokens_given};

verus! {

/// Each of the client's connection IDs marked as sent with was the Destination Connection ID of a datagram sent.
#[verifier::opaque]
pub open spec fn used_sent(v: SpecConn) -> bool {
    let e = v.cids.peer_cids.entries();
    forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).4 ==> gone_under(v.out_log, e[i].1@)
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
/// Frame `i` of those received gave the connection ID numbered `s` with the token `t`, and a datagram of `log` went under it: an ID that was
/// used, retired since or not.
pub open spec fn sent_by(g: Seq<SpecFrame>, log: Seq<SpecOutDatagram>, i: int, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    0 <= i < g.len() && gives(g[i], s, c, t) && gone_under(log, c)
}

/// `t` is the token of such an ID.
pub open spec fn token_sent(v: SpecConn, t: Seq<u8>) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] sent_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t)
}

/// A frame of a packet is one of the frames of the log.
proof fn lemma_rx_has(l: Seq<RxPkt>, i: int, j: int) -> (k: int)
    requires
        0 <= i < l.len(),
        0 <= j < l[i].p.frames.len(),
    ensures
        0 <= k < frames_of(rx_of(l)).len(),
        frames_of(rx_of(l))[k] == l[i].p.frames[j],
    decreases l.len(),
{
    let a = l.drop_last();
    let y = pkt_frames(l.last());
    assert(rx_of(l) == rx_of(a) + y);
    if i == l.len() - 1 {
        assert(y[j].f == l[i].p.frames[j]);
        rx_of(a).len() + j
    } else {
        assert(a[i] == l[i]);
        lemma_rx_has(a, i, j)
    }
}

/// The token of an ID in use, one that was sent under, is one of them, open or not.
pub proof fn lemma_matched_sent(v: SpecConn, t: Seq<u8>)
    requires
        conn_inv(v),
        v.v_reset_matches(t),
    ensures
        token_sent(v, t),
{
    let q = v.cids.peer_cids;
    let e = q.entries();
    unfold::lemma_unfold_v_reset_matches(v, t);
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).4 && tok_is(e[k].2, t);
    let (s, c) = (e[k].0, e[k].1@);
    assert(tokens_given(v) && used_sent(v)) by {
        reveal(crate::rfc_conn::conn_tied);
    }
    q.lemma_wf();
    assert(q.received_cids().dom().contains(s));
    assert(q.received_cids()[s] == (e[k].1@, e[k].2));
    reveal(recorded_told);
    assert(cid_told(v.rx_log, s, c, t));
    let (i, j) = choose|i: int, j: int| #[trigger] cid_at(v.rx_log, i, j, s, c, t);
    let n = lemma_rx_has(v.rx_log, i, j);
    reveal(used_sent);
    assert(sent_by(frames_of(rx_of(v.rx_log)), v.out_log, n, s, c, t));
}

/// `t` is the token of an ID to take.
pub open spec fn reset_told(v: SpecConn, t: Seq<u8>) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t)
}

/// `on_reset_candidate`'s clause: only such a token ends an open connection, and one that was closing drains only for a token the client gave.
pub open spec fn reset_so(old: SpecConn, new: SpecConn, t: Seq<u8>) -> bool {
    &&& old.v_phase_spec() is Open && !(new.v_phase_spec() is Open) ==> reset_told(old, t)
    &&& new.v_phase_spec() is Draining && !(old.v_phase_spec() is Draining) ==> crate::rfc_tokens::token_told(old.rx_log, t)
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
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).4 && tok_is(e[k].2, t);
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

/// The tokens in the shell's route table: each is of an ID that a datagram went under (`token_sent`), whatever became of the connection; and
/// an open connection's are all ones to take, by its logs. So they are after each poll of its updates (`lemma_polled_held`), and until it
/// receives again (`lemma_held_on`): a datagram the table takes for its Stateless Reset is one.
#[verifier::opaque]
pub open spec fn tokens_held(v: SpecConn) -> bool {
    &&& v.v_phase_spec() is Open ==> forall|t: [u8; 16]| #[trigger] v.cids.tokens_registered.contains(t) ==> reset_told(v, t@)
    &&& forall|t: [u8; 16]| #[trigger] v.cids.tokens_registered.contains(t) ==> token_sent(v, t@)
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
    assert forall|t: [u8; 16]| #[trigger] v.cids.tokens_registered.contains(t) implies token_sent(v, t@) && (v.v_phase_spec() is Open
        ==> reset_told(v, t@)) by {
        unfold::lemma_unfold_v_tokens_in_sync(v);
        unfold::lemma_unfold_v_reset_matches(v, t@);
        lemma_matched_sent(v, t@);
        if v.v_phase_spec() is Open {
            lemma_reset_told(v, t@);
        }
    }
}

/// A call that receives no packet and polls nothing leaves them so: what it sent stays sent, and it retires no ID but those that the
/// client's Retire Prior To names.
#[verifier::spinoff_prover]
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
    assert forall|t: [u8; 16]| #[trigger] n.cids.tokens_registered.contains(t) implies token_sent(n, t@) by {
        let g = frames_of(rx_of(o.rx_log));
        let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] sent_by(g, o.out_log, i, s, c, t@);
        let k = choose|k: int| 0 <= k < o.out_log.len() && (#[trigger] o.out_log[k]).packets.len() > 0 && o.out_log[k].packets[0].dcid == c;
        assert(n.out_log[k] == o.out_log[k]);
        assert(sent_by(g, n.out_log, i, s, c, t@));
    }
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
#[verifier::spinoff_prover]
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
    let k = choose|k: int| 0 <= k < q.entries().len() && (#[trigger] q.entries()[k]).0 == s && q.entries()[k].4;
    assert(rc[q.entries()[k].0] == (q.entries()[k].1@, q.entries()[k].2));
    assert(tok_is(q.entries()[k].2, t));
    unfold::lemma_unfold_v_reset_matches(v, t);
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
