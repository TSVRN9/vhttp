//! Whose Stateless Resets a connection takes (RFC 9000 §10.3.1): a token is looked for only if the client gave it in a
//! NEW_CONNECTION_ID frame, for a connection ID that we have sent with and that is not retired, neither by the client's Retire
//! Prior To nor by a RETIRE_CONNECTION_ID of ours. All of it is read off the packets received and sent (`reset_told`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api_spec::acks::frames_retire;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[allow(unused_imports)]
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::cid::tok_is;
#[cfg(verus_keep_ghost)]
use crate::cid_went::gone_under;
#[cfg(verus_keep_ghost)]
use crate::conn::{rxq_of, sent_frames};
#[allow(unused_imports)]
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::{gave, gives, peer_tied, rets_tied, told_prior};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{conn_tied, ends_of, frames_of, log_frames, q_tied, rx_of};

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
/// `t` is the token of such an ID.
pub open spec fn reset_told(v: SpecConn, t: Seq<u8>) -> bool {
    exists|i: int, s: u64, c: Seq<u8>| #[trigger] reset_by(frames_of(rx_of(v.rx_log)), v.out_log, i, s, c, t)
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

/// `on_reset_candidate`'s clause: only such a token ends an open connection, and one that was closing drains only for a token the client gave.
pub open spec fn reset_closes(old: SpecConn, new: SpecConn, t: Seq<u8>) -> bool {
    &&& old.v_phase_spec() is Open && !(new.v_phase_spec() is Open) ==> reset_told(old, t)
    &&& new.v_phase_spec() is Draining && !(old.v_phase_spec() is Draining) ==> crate::rfc_tokens::token_told(old.rx_log, t)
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
