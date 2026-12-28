//! What a client's connection ID frames may and must end the connection with (RFC 9000 §5.1, §19.15, §19.16), read off
//! the frames received (`g`) and sent (`s`) only, as `rfc_close.rs` does for the stream frames. `cs` is the client's
//! handshake connection ID, the one with sequence number 0. `*_must` is a MUST; `*_may` holds every code an RFC
//! allows. `*_tied` says that our record of the IDs judges as they do.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cid::{clash_at, count_below, local_sent_ok, peer_clash, peer_distinct, peer_has_seq, peer_same, peer_shape, peer_sorted, same_at, tok_is, PeerEntry};
#[allow(unused_imports)]
use crate::cid::{LocalCids, PeerCids, PEER_CID_CAP};
#[allow(unused_imports)]
use crate::codes::{CONNECTION_ID_LIMIT_ERROR, PROTOCOL_VIOLATION};
#[cfg(verus_keep_ghost)]
use crate::conn::{ids_of, new_cid_moves, new_cid_stop, peer_ids_held, peer_ids_left, retire_due, retire_stop, rets_kept, rets_out, rets_sent};
#[allow(unused_imports)]
use crate::frame::SpecFrame;

verus! {

// ---- The client's connection IDs ----

/// The sequence numbers the client gave a connection ID for: 0, in the handshake, and those of its NEW_CONNECTION_IDs.
pub open spec fn given_seqs(g: Seq<SpecFrame>) -> Set<u64>
    decreases g.len(),
{
    if g.len() == 0 {
        Set::empty().insert(0u64)
    } else {
        match g.last() {
            SpecFrame::NewConnectionId { seq, .. } => given_seqs(g.drop_last()).insert(seq),
            _ => given_seqs(g.drop_last()),
        }
    }
}

/// The largest Retire Prior To received: we retire every sequence number below it.
pub open spec fn told_prior(g: Seq<SpecFrame>) -> u64
    decreases g.len(),
{
    if g.len() == 0 {
        0
    } else {
        let t = told_prior(g.drop_last());
        match g.last() {
            SpecFrame::NewConnectionId { retire_prior_to, .. } => if retire_prior_to > t { retire_prior_to } else { t },
            _ => t,
        }
    }
}

/// The active ones: given and not to be retired. The server retires none unasked: `peer_tied` says so, and a server that
/// did (`PeerCids::evict_cid`, with a path) would have to leave them out here.
pub open spec fn active_seqs(g: Seq<SpecFrame>) -> Set<u64> {
    given_seqs(g).filter(|s: u64| s >= told_prior(g))
}

/// The client gave the connection ID `c` with the sequence number `s`; `t` is its stateless reset token, which the
/// handshake's has not.
pub open spec fn gave(cs: Seq<u8>, g: Seq<SpecFrame>, s: u64, c: Seq<u8>, t: Option<Seq<u8>>) -> bool {
    ||| s == 0 && c == cs && t is None
    ||| exists|i: int| 0 <= i < g.len() && t is Some && gives(#[trigger] g[i], s, c, t->0)
}

pub open spec fn gives(f: SpecFrame, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && seq == s && cid == c && reset_token == t
}

/// The connection ID (`s`, `c`, `t`) contradicts one given before: the same sequence number for another ID or token,
/// or the same ID or token under another number.
pub open spec fn contradicts(cs: Seq<u8>, g: Seq<SpecFrame>, s: u64, c: Seq<u8>, t: Seq<u8>) -> bool {
    exists|s0: u64, c0: Seq<u8>, t0: Option<Seq<u8>>| #[trigger] gave(cs, g, s0, c0, t0) && if s0 == s {
        !(c0 == c && t0 == Some(t))
    } else {
        c0 == c || t0 == Some(t)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# An endpoint that is sending packets with a zero-length Destination
//# Connection ID MUST treat receipt of a NEW_CONNECTION_ID frame as a
//# connection error of type PROTOCOL_VIOLATION.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# After processing a NEW_CONNECTION_ID frame and
//# adding and retiring active connection IDs, if the number of active
//# connection IDs exceeds the value advertised in its
//# active_connection_id_limit transport parameter, an endpoint MUST
//# close the connection with an error of type CONNECTION_ID_LIMIT_ERROR.
/// The NEW_CONNECTION_ID `f`, received after `g`, must end the connection, `c` a code for it.
pub open spec fn new_cid_must(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, f: SpecFrame, c: u64) -> bool {
    ||| c == PROTOCOL_VIOLATION && cs.len() == 0
    ||| c == CONNECTION_ID_LIMIT_ERROR && active_seqs(g.push(f)).len() > limit
}

/// The same, `c` any code an RFC allows that the server closes with: also a contradiction (§19.15 MAY). How many IDs wait to be
/// retired it takes for no error (a MAY of §5.1.2): it limits those unacknowledged, and the rest wait (`PeerCids::retire_ready`).
pub open spec fn new_cid_may(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, f: SpecFrame, c: u64) -> bool {
    ||| new_cid_must(cs, limit, g, f, c)
    ||| c == PROTOCOL_VIOLATION && contradicts(cs, g, f->NewConnectionId_seq, f->NewConnectionId_cid, f->reset_token)
}

/// Each RETIRE_CONNECTION_ID among the frames `s` sent is for a connection ID that a Retire Prior To in `g` told us to retire.
pub open spec fn rets_told(s: Seq<SpecFrame>, g: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]) matches SpecFrame::RetireConnectionId(x) ==> x < told_prior(g))
}

pub proof fn lemma_rets_told(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, s: Seq<SpecFrame>, q: PeerCids)
    requires
        peer_tied(cs, limit, g, q),
        rets_tied(s, q),
    ensures
        rets_told(s, g),
{
    reveal(peer_tied);
    reveal(rets_tied);
}

/// The view of a recorded token.
pub open spec fn tok_view(t: Option<[u8; 16]>) -> Option<Seq<u8>> {
    match t {
        Some(x) => Some(x@),
        None => None,
    }
}

/// Each connection ID retired was so at the client's Retire Prior To.
pub open spec fn none_evicted(q: PeerCids) -> bool {
    forall|s: u64| s >= q.largest_rpt_spec() ==> !#[trigger] q.evicted(s)
}

/// The NEW_CONNECTION_IDs `a` and `b` contradict each other (`contradicts`, of two frames).
pub open spec fn clash(a: SpecFrame, b: SpecFrame) -> bool {
    a matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && b matches SpecFrame::NewConnectionId {
        seq: s2,
        cid: c2,
        reset_token: t2,
        ..
    } && if s2 == seq {
        c2 != cid || t2 != reset_token
    } else {
        c2 == cid || t2 == reset_token
    }
}

/// A connection ID given and still active is contradicted by no later frame of `g`: that one ends the connection, and its packet is not recorded
/// (`PeerCids::on_new_cid`). Nor does a frame give number 0, the handshake's, while that one is active.
pub open spec fn frames_apart(g: Seq<SpecFrame>) -> bool {
    &&& forall|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches SpecFrame::NewConnectionId { seq, .. } && seq >= told_prior(g)) ==> g[i]->NewConnectionId_seq != 0
    &&& forall|i: int, j: int| 0 <= i < j < g.len() && (g[i] matches SpecFrame::NewConnectionId { seq, .. } && seq >= told_prior(g)) ==> !#[trigger] clash(g[i], g[j])
}

/// `q` records what `g` gave.
#[verifier::opaque]
pub open spec fn peer_tied(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids) -> bool {
    &&& q.wf()
    &&& q.entries().len() <= limit
    &&& q.zero_len_spec() == (cs.len() == 0)
    &&& q.largest_rpt_spec() == told_prior(g)
    &&& none_evicted(q)
    &&& forall|s: u64| s >= told_prior(g) ==> (#[trigger] q.received_cids().dom().contains(s) <==> given_seqs(g).contains(s))
    &&& forall|s: u64| #[trigger] q.received_cids().dom().contains(s) ==> gave(cs, g, s, q.received_cids()[s].0, tok_view(q.received_cids()[s].1))
    &&& frames_apart(g)
}

/// The number, ID and token of an active frame are those of the entry of that number.
proof fn lemma_entry_of(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, i: int) -> (x: int)
    requires
        peer_tied(cs, limit, g, q),
        0 <= i < g.len(),
        g[i] matches SpecFrame::NewConnectionId { seq, .. } && seq >= told_prior(g),
    ensures
        0 <= x < q.entries().len(),
        same_at(q.entries()[x], g[i]->NewConnectionId_seq, g[i]->NewConnectionId_cid, g[i]->reset_token),
{
    let s = g[i]->NewConnectionId_seq;
    lemma_given_in(g, i);
    reveal(peer_tied);
    q.lemma_wf();
    let e = q.entries();
    assert(q.received_cids().dom().contains(s));
    let x = choose|x: int| 0 <= x < e.len() && (#[trigger] e[x]).0 == s;
    let m = q.received_cids();
    assert(m[e[x].0] == (e[x].1@, e[x].2));
    assert(gave(cs, g, s, m[s].0, tok_view(m[s].1)));
    assert(s != 0);
    let k = choose|k: int| 0 <= k < g.len() && tok_view(m[s].1) is Some && gives(#[trigger] g[k], s, m[s].0, tok_view(m[s].1)->0);
    if k < i {
        assert(!clash(g[k], g[i]));
    } else if i < k {
        assert(!clash(g[i], g[k]));
    }
    x
}

/// Number 0 is the handshake's while it is active.
proof fn lemma_first_entry(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids) -> (x: int)
    requires
        peer_tied(cs, limit, g, q),
        told_prior(g) == 0,
    ensures
        0 <= x < q.entries().len(),
        q.entries()[x].0 == 0,
        q.entries()[x].1@ == cs,
        q.entries()[x].2 is None,
{
    lemma_zero_given(g);
    reveal(peer_tied);
    q.lemma_wf();
    let (e, m) = (q.entries(), q.received_cids());
    assert(m.dom().contains(0u64));
    let x = choose|x: int| 0 <= x < e.len() && (#[trigger] e[x]).0 == 0u64;
    assert(m[e[x].0] == (e[x].1@, e[x].2));
    assert(gave(cs, g, 0, m[0].0, tok_view(m[0].1)));
    if !(m[0].0 == cs && tok_view(m[0].1) is None) {
        let k = choose|k: int| 0 <= k < g.len() && tok_view(m[0].1) is Some && gives(#[trigger] g[k], 0, m[0].0, tok_view(m[0].1)->0);
        assert(g[k]->NewConnectionId_seq != 0);
    }
    x
}

proof fn lemma_zero_given(g: Seq<SpecFrame>)
    ensures
        given_seqs(g).contains(0u64),
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_zero_given(g.drop_last());
    }
}

/// A NEW_CONNECTION_ID taken keeps the frames apart.
proof fn lemma_apart_ran(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, f: SpecFrame)
    requires
        peer_tied(cs, limit, g, q),
        f is NewConnectionId,
        new_cid_stop(q, limit, f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token) is None,
    ensures
        frames_apart(g.push(f)),
{
    let (seq, cid, tok) = (f->NewConnectionId_seq, f->NewConnectionId_cid, f->reset_token);
    let (g2, e) = (g.push(f), q.entries());
    assert(g2.drop_last() =~= g);
    assert(told_prior(g2) >= told_prior(g));
    assert(!peer_clash(e, seq, cid, tok));
    assert(frames_apart(g)) by {
        reveal(peer_tied);
    }
    assert forall|i: int| 0 <= i < g2.len() && ((#[trigger] g2[i]) matches SpecFrame::NewConnectionId { seq: s, .. } && s >= told_prior(g2))
        implies g2[i]->NewConnectionId_seq != 0 by {
        if i < g.len() {
            assert(g2[i] == g[i]);
        } else if seq == 0 && told_prior(g2) == 0 {
            let x = lemma_first_entry(cs, limit, g, q);
            assert(clash_at(e[x], seq, cid, tok));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < g2.len() && (g2[i] matches SpecFrame::NewConnectionId { seq: s, .. } && s >= told_prior(g2))
        implies !#[trigger] clash(g2[i], g2[j]) by {
        assert(g2[i] == g[i]);
        if j < g.len() {
            assert(g2[j] == g[j]);
        } else if clash(g[i], f) {
            let x = lemma_entry_of(cs, limit, g, q, i);
            assert(clash_at(e[x], seq, cid, tok));
        }
    }
}

/// A frame that is no NEW_CONNECTION_ID keeps them apart.
proof fn lemma_apart_other(g: Seq<SpecFrame>, f: SpecFrame)
    requires
        frames_apart(g),
        !(f is NewConnectionId),
    ensures
        frames_apart(g.push(f)),
{
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    assert(told_prior(g2) == told_prior(g));
    assert forall|i: int| 0 <= i < g2.len() && ((#[trigger] g2[i]) matches SpecFrame::NewConnectionId { seq: s, .. } && s >= told_prior(g2))
        implies g2[i]->NewConnectionId_seq != 0 by {
        assert(g2[i] == g[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < g2.len() && (g2[i] matches SpecFrame::NewConnectionId { seq: s, .. } && s >= told_prior(g2))
        implies !#[trigger] clash(g2[i], g2[j]) by {
        assert(g2[i] == g[i]);
        if j < g.len() {
            assert(g2[j] == g[j]);
        }
    }
}

/// The sequence numbers of the entries `e` from `r` on.
spec fn seqs_from(e: Seq<PeerEntry>, r: u64) -> Set<u64>
    decreases e.len(),
{
    if e.len() == 0 {
        Set::empty()
    } else if e.last().0 >= r {
        seqs_from(e.drop_last(), r).insert(e.last().0)
    } else {
        seqs_from(e.drop_last(), r)
    }
}

proof fn lemma_seqs_from(e: Seq<PeerEntry>, r: u64)
    requires
        peer_sorted(e),
    ensures
        seqs_from(e, r).len() == e.len() - count_below(e, r),
        forall|s: u64| #[trigger] seqs_from(e, r).contains(s) <==> s >= r && peer_has_seq(e, s),
    decreases e.len(),
{
    if e.len() > 0 {
        let d = e.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < d.len() implies (#[trigger] d[i]).0 < (#[trigger] d[j]).0 by {
            assert(e[i].0 < e[j].0);
        }
        lemma_seqs_from(d, r);
        assert forall|s: u64| #[trigger] seqs_from(e, r).contains(s) <==> s >= r && peer_has_seq(e, s) by {
            if peer_has_seq(e, s) {
                let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s;
                if i < d.len() {
                    assert(d[i].0 == s);
                }
            }
            if peer_has_seq(d, s) {
                let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 == s;
                assert(e[i].0 == s);
            }
            if s == e.last().0 {
                assert(e[e.len() - 1].0 == s);
            }
        }
        if peer_has_seq(d, e.last().0) {
            let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i]).0 == e.last().0;
            assert(e[i].0 < e[e.len() - 1].0);
        }
    }
}

/// The active connection IDs given are exactly the entries.
proof fn lemma_active_len(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids)
    requires
        peer_tied(cs, limit, g, q),
    ensures
        active_seqs(g).len() == q.entries().len(),
{
    reveal(peer_tied);
    q.lemma_wf();
    let (e, r) = (q.entries(), told_prior(g));
    lemma_seqs_from(e, 0);
    lemma_count_zero(e);
    assert forall|s: u64| active_seqs(g).contains(s) <==> #[trigger] seqs_from(e, 0).contains(s) by {
        if peer_has_seq(e, s) {
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s;
            assert(q.received_cids().dom().contains(e[i].0));
        }
        if s >= r && given_seqs(g).contains(s) {
            assert(q.received_cids().dom().contains(s));
        }
    }
    assert(active_seqs(g) =~= seqs_from(e, 0));
}

proof fn lemma_count_zero(e: Seq<PeerEntry>)
    ensures
        count_below(e, 0) == 0,
    decreases e.len(),
{
    if e.len() > 0 {
        lemma_count_zero(e.drop_last());
    }
}

proof fn lemma_gave_more(cs: Seq<u8>, g: Seq<SpecFrame>, f: SpecFrame, s: u64, c: Seq<u8>, t: Option<Seq<u8>>)
    requires
        gave(cs, g, s, c, t),
    ensures
        gave(cs, g.push(f), s, c, t),
{
    if exists|i: int| 0 <= i < g.len() && t is Some && gives(#[trigger] g[i], s, c, t->0) {
        let i = choose|i: int| 0 <= i < g.len() && t is Some && gives(#[trigger] g[i], s, c, t->0);
        assert(gives(g.push(f)[i], s, c, t->0));
    }
}

/// The code a tied record refuses a NEW_CONNECTION_ID with is one an RFC allows.
pub proof fn lemma_new_cid_may(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, f: SpecFrame, c: u64)
    requires
        peer_tied(cs, limit, g, q),
        f is NewConnectionId && f->retire_prior_to <= f->NewConnectionId_seq,
        new_cid_stop(q, limit, f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token) == Some(c),
    ensures
        new_cid_may(cs, limit, g, f, c),
{
    reveal(peer_tied);
    q.lemma_wf();
    let (seq, rpt, cid, tok) = (f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token);
    let (e, r) = (q.entries(), told_prior(g));
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    if q.zero_len_spec() {
    } else if peer_clash(e, seq, cid, tok) {
        let i = choose|i: int| 0 <= i < e.len() && clash_at(#[trigger] e[i], seq, cid, tok);
        assert(q.received_cids().dom().contains(e[i].0));
        assert(gave(cs, g, e[i].0, e[i].1@, tok_view(e[i].2)));
        assert(contradicts(cs, g, seq, cid, tok));
    } else if !peer_same(e, seq, cid, tok) && e.len() + 1 - count_below(e, rpt) > limit {
        let a = seqs_from(e, rpt);
        lemma_seqs_from(e, rpt);
        if peer_has_seq(e, seq) {
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == seq;
            assert(!clash_at(e[i], seq, cid, tok));
            assert(same_at(e[i], seq, cid, tok));
        }
        // Each entry kept, and the new one, is active.
        let b = if seq >= rpt { a.insert(seq) } else { a };
        assert forall|s: u64| b.contains(s) implies active_seqs(g2).contains(s) by {
            if s != seq {
                assert(a.contains(s));
                let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s;
                assert(q.received_cids().dom().contains(e[i].0));
            }
        }
        vstd::set_lib::lemma_len_subset(b, active_seqs(g2));
    }
}

/// A NEW_CONNECTION_ID a tied record does not refuse broke no MUST.
pub proof fn lemma_new_cid_no_must(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, f: SpecFrame)
    requires
        peer_tied(cs, limit, g, q),
        f is NewConnectionId && f->retire_prior_to <= f->NewConnectionId_seq,
        new_cid_stop(q, limit, f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token) is None,
    ensures
        forall|c: u64| !#[trigger] new_cid_must(cs, limit, g, f, c),
{
    reveal(peer_tied);
    q.lemma_wf();
    let (seq, rpt, cid, tok) = (f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token);
    let (e, r) = (q.entries(), told_prior(g));
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    let a = seqs_from(e, rpt);
    lemma_seqs_from(e, rpt);
    if peer_same(e, seq, cid, tok) {
        let i = choose|i: int| 0 <= i < e.len() && same_at(#[trigger] e[i], seq, cid, tok);
        assert(e[i].0 == seq);
    }
    let b = if peer_same(e, seq, cid, tok) || seq < r { a } else { a.insert(seq) };
    assert forall|s: u64| active_seqs(g2).contains(s) implies b.contains(s) by {
        if s != seq || seq < r {
            assert(q.received_cids().dom().contains(s));
        }
    }
    vstd::set_lib::lemma_len_subset(active_seqs(g2), b);
}

/// A NEW_CONNECTION_ID taken broke no MUST, and `q2` records it.
pub proof fn lemma_new_cid_ran(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, f: SpecFrame, q2: PeerCids)
    requires
        peer_tied(cs, limit, g, q),
        f is NewConnectionId,
        new_cid_stop(q, limit, f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token) is None,
        new_cid_moves(q, limit, f->NewConnectionId_seq, f->retire_prior_to, f->NewConnectionId_cid, f->reset_token, q2),
    ensures
        peer_tied(cs, limit, g.push(f), q2),
        forall|c: u64| !#[trigger] new_cid_must(cs, limit, g, f, c),
{
    let (seq, cid, tok) = (f->NewConnectionId_seq, f->NewConnectionId_cid, f->reset_token);
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    lemma_apart_ran(cs, limit, g, q, f);
    assert(peer_tied(cs, limit, g2, q2)) by {
        reveal(peer_tied);
        q.lemma_wf();
        let (m, m2) = (q.received_cids(), q2.received_cids());
        assert forall|s: u64| #[trigger] m2.dom().contains(s) implies gave(cs, g2, s, m2[s].0, tok_view(m2[s].1)) by {
            if m.dom().contains(s) && m2[s] == m[s] {
                lemma_gave_more(cs, g, f, s, m[s].0, tok_view(m[s].1));
            } else {
                assert(gives(g2[g.len() as int], seq, cid, tok));
            }
        }
        assert forall|s: u64| s >= told_prior(g2) implies (#[trigger] m2.dom().contains(s) <==> given_seqs(g2).contains(s)) by {
            assert(m.dom().contains(s) <==> given_seqs(g).contains(s));
            if peer_has_seq(q.entries(), seq) {
                let i = choose|i: int| 0 <= i < q.entries().len() && (#[trigger] q.entries()[i]).0 == seq;
                assert(m.dom().contains(q.entries()[i].0));
            }
        }
    }
    lemma_active_len(cs, limit, g2, q2);
    reveal(peer_tied);
}

/// A frame that is no NEW_CONNECTION_ID, or a step that receives none.
pub proof fn lemma_peer_other(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, f: SpecFrame)
    requires
        peer_tied(cs, limit, g, q),
        !(f is NewConnectionId),
    ensures
        peer_tied(cs, limit, g.push(f), q),
{
    reveal(peer_tied);
    lemma_apart_other(g, f);
    let g2 = g.push(f);
    assert(g2.drop_last() =~= g);
    let m = q.received_cids();
    assert forall|s: u64| #[trigger] m.dom().contains(s) implies gave(cs, g2, s, m[s].0, tok_view(m[s].1)) by {
        lemma_gave_more(cs, g, f, s, m[s].0, tok_view(m[s].1));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# An endpoint that receives a NEW_CONNECTION_ID frame with a sequence
//# number smaller than the Retire Prior To field of a previously
//# received NEW_CONNECTION_ID frame MUST send a corresponding
//# RETIRE_CONNECTION_ID frame that retires the newly received connection
//# ID, unless it has already done so for that sequence number.
/// Each connection ID the client told us to retire, by the largest Retire Prior To received, has had its RETIRE_CONNECTION_ID in a datagram
/// sent (`s` are the frames of those) or is owed one, which goes as soon as a 1-RTT packet has room (`cids_clear`). And no other has.
#[verifier::opaque]
pub open spec fn rets_tied(s: Seq<SpecFrame>, q: PeerCids) -> bool {
    &&& forall|x: u64| x < q.largest_rpt_spec() ==> #[trigger] retire_due(q.retire_pending_spec(), s, x)
    &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]) matches SpecFrame::RetireConnectionId(x) ==> x < q.largest_rpt_spec())
}

/// No NEW_CONNECTION_ID received, none owed.
pub proof fn lemma_rets_new(s: Seq<SpecFrame>, q: PeerCids)
    requires
        q.largest_rpt_spec() == 0,
        s.len() == 0,
    ensures
        rets_tied(s, q),
{
    reveal(rets_tied);
}

/// A step that neither receives a NEW_CONNECTION_ID nor sends.
pub proof fn lemma_rets_held(s: Seq<SpecFrame>, q: PeerCids, q2: PeerCids)
    requires
        rets_tied(s, q),
        peer_ids_left(q, q2),
        rets_kept(q, q2),
    ensures
        rets_tied(s, q2),
{
    reveal(rets_tied);
    assert forall|x: u64| x < q2.largest_rpt_spec() implies #[trigger] retire_due(q2.retire_pending_spec(), s, x) by {
        assert(retire_due(q.retire_pending_spec(), s, x));
    }
}

/// A NEW_CONNECTION_ID taken: each sequence number its Retire Prior To passes is owed.
pub proof fn lemma_rets_ran(s: Seq<SpecFrame>, q: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, q2: PeerCids)
    requires
        rets_tied(s, q),
        new_cid_moves(q, limit, seq, rpt, cid, token, q2),
    ensures
        rets_tied(s, q2),
{
    reveal(rets_tied);
    let (p, r) = (q.retire_pending_spec(), q.largest_rpt_spec());
    let p2 = q2.retire_pending_spec();
    assert forall|x: u64| x < q2.largest_rpt_spec() implies #[trigger] retire_due(p2, s, x) by {
        if x < r {
            assert(retire_due(p, s, x));
            if p.contains(x) {
                let i = choose|i: int| 0 <= i < p.len() && p[i] == x;
                assert(p2[i] == x);
            }
        } else {
            assert(p2[p.len() + (x - r)] == x);
        }
    }
}

/// With no frame sent, none left those owed.
pub proof fn lemma_rets_none(q: PeerCids, q2: PeerCids)
    requires
        rets_sent(q, q2, None),
    ensures
        rets_kept(q, q2),
{
    reveal(rets_out);
    let e = Seq::<SpecFrame>::empty();
    assert forall|x: u64| #[trigger] q.retire_pending_spec().contains(x) implies q2.retire_pending_spec().contains(x) by {
        assert(retire_due(q.retire_pending_spec(), e, x));
        assert(retire_due(q2.retire_pending_spec(), e, x));
    }
}

/// The frames `f` sent after `s`: what left those owed is among them.
pub proof fn lemma_rets_sent(s: Seq<SpecFrame>, q: PeerCids, f: Seq<SpecFrame>, q2: PeerCids)
    requires
        rets_tied(s, q),
        q2.largest_rpt_spec() == q.largest_rpt_spec(),
        rets_out(q.retire_pending_spec(), Seq::empty(), q2.retire_pending_spec(), f),
        q.wf(),
        none_evicted(q),
        crate::api_spec::acks::frames_retire(f, q),
    ensures
        rets_tied(s + f, q2),
{
    reveal(rets_tied);
    reveal(crate::api_spec::acks::frames_retire);
    q.lemma_wf();
    assert forall|i: int| 0 <= i < (s + f).len() implies ((#[trigger] (s + f)[i]) matches SpecFrame::RetireConnectionId(x) ==> x
        < q2.largest_rpt_spec()) by {
        if i < s.len() {
            assert((s + f)[i] == s[i]);
        } else {
            assert((s + f)[i] == f[i - s.len()]);
        }
    }
    reveal(rets_out);
    let (p, p2) = (q.retire_pending_spec(), q2.retire_pending_spec());
    assert forall|x: u64| x < q2.largest_rpt_spec() implies #[trigger] retire_due(p2, s + f, x) by {
        let r = SpecFrame::RetireConnectionId(x);
        assert(retire_due(p, s, x));
        if s.contains(r) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == r;
            assert((s + f)[i] == r);
        } else {
            assert(retire_due(p, Seq::empty(), x));
            assert(retire_due(p2, f, x));
            if f.contains(r) {
                let i = choose|i: int| 0 <= i < f.len() && f[i] == r;
                assert((s + f)[s.len() + i] == r);
            }
        }
    }
}

/// A server that forgets one: told to retire `x`, it neither sent the frame nor owes it.
pub proof fn lemma_ret_forgotten_rejects(s: Seq<SpecFrame>, q: PeerCids, x: u64)
    requires
        x < q.largest_rpt_spec(),
        !q.retire_pending_spec().contains(x),
        !s.contains(SpecFrame::RetireConnectionId(x)),
    ensures
        !rets_tied(s, q),
{
    reveal(rets_tied);
    if rets_tied(s, q) {
        assert(retire_due(q.retire_pending_spec(), s, x));
    }
}

/// Two records of the same connection IDs have as many entries.
pub proof fn lemma_entries_len(q: PeerCids, q2: PeerCids)
    requires
        q.wf(),
        q2.wf(),
        peer_ids_left(q, q2),
    ensures
        q2.entries().len() == q.entries().len(),
{
    q.lemma_wf();
    q2.lemma_wf();
    let (e, e2) = (q.entries(), q2.entries());
    lemma_seqs_from(e, 0);
    lemma_seqs_from(e2, 0);
    lemma_count_zero(e);
    lemma_count_zero(e2);
    assert forall|s: u64| #[trigger] seqs_from(e, 0).contains(s) <==> seqs_from(e2, 0).contains(s) by {
        if peer_has_seq(e, s) {
            let i = choose|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s;
            assert(q2.received_cids().dom().contains(e[i].0));
            assert(e[i].0 >= q.largest_rpt_spec());
            assert(!q.evicted(s) && !q2.evicted(s));
        }
        if peer_has_seq(e2, s) {
            let i = choose|i: int| 0 <= i < e2.len() && (#[trigger] e2[i]).0 == s;
            assert(q.received_cids().dom().contains(e2[i].0));
            assert(e2[i].0 >= q2.largest_rpt_spec());
            assert(s >= q2.largest_rpt_spec() && peer_has_seq(q2.entries(), s));
            assert(!q2.evicted(s));
            assert(q2.evicted(s) == q.evicted(s));
            assert(q.received_cids().dom().contains(s) && s >= q.largest_rpt_spec());
            assert(peer_has_seq(q.entries(), s));
        }
    }
    assert(seqs_from(e, 0) =~= seqs_from(e2, 0));
}

pub proof fn lemma_peer_kept(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, q2: PeerCids)
    requires
        peer_tied(cs, limit, g, q),
        peer_ids_left(q, q2),
        q2.wf(),
    ensures
        peer_tied(cs, limit, g, q2),
{
    reveal(peer_tied);
    lemma_entries_len(q, q2);
}

/// `PeerCids::new`.
pub proof fn lemma_peer_new(cs: Seq<u8>, limit: u64, q: PeerCids)
    requires
        q.wf(),
        q.entries().len() <= limit,
        q.zero_len_spec() == (cs.len() == 0),
        q.largest_rpt_spec() == 0,
        none_evicted(q),
        q.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (cs, None)),
    ensures
        peer_tied(cs, limit, Seq::empty(), q),
{
    reveal(peer_tied);
}

/// A NEW_CONNECTION_ID received, with a number that is not told to retire, is recorded.
pub proof fn lemma_given_there(cs: Seq<u8>, limit: u64, g: Seq<SpecFrame>, q: PeerCids, i: int)
    requires
        peer_tied(cs, limit, g, q),
        0 <= i < g.len(),
        g[i] matches SpecFrame::NewConnectionId { seq, .. } && seq >= told_prior(g),
    ensures
        q.received_cids().dom().contains(g[i]->NewConnectionId_seq),
{
    reveal(peer_tied);
    lemma_given_in(g, i);
}

proof fn lemma_given_in(g: Seq<SpecFrame>, i: int)
    requires
        0 <= i < g.len(),
        g[i] is NewConnectionId,
    ensures
        given_seqs(g).contains(g[i]->NewConnectionId_seq),
    decreases g.len(),
{
    if i < g.len() - 1 {
        lemma_given_in(g.drop_last(), i);
    }
}

// ---- Our connection IDs ----

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
//# greater than any previously sent to the peer MUST be treated as a
//# connection error of type PROTOCOL_VIOLATION.
/// A RETIRE_CONNECTION_ID for `seq`, received when the frames `s` had been sent, must end the connection. Sequence
/// number 0 went to the client in the handshake.
pub open spec fn retire_must(s: Seq<SpecFrame>, seq: u64, c: u64) -> bool {
    c == PROTOCOL_VIOLATION && seq > 0 && forall|i: int| 0 <= i < ids_of(s).len() ==> (#[trigger] ids_of(s)[i]).0 < seq
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST
//# NOT refer to the Destination Connection ID field of the packet in
//# which the frame is contained.
/// The same, `c` any code an RFC allows: also when it names `dcid`, the ID its own packet was sent to (§19.16 MAY).
/// `our0` is our handshake connection ID.
pub open spec fn retire_may(our0: Option<Seq<u8>>, s: Seq<SpecFrame>, dcid: Seq<u8>, seq: u64, c: u64) -> bool {
    ||| retire_must(s, seq, c)
    ||| c == PROTOCOL_VIOLATION && (seq == 0 && our0 == Some(dcid) || ids_of(s).contains((seq, dcid)))
}

/// `l` records the connection IDs `s` gave.
#[verifier::opaque]
pub open spec fn local_tied(our0: Option<Seq<u8>>, s: Seq<SpecFrame>, l: LocalCids) -> bool {
    &&& l.wf()
    &&& l.sent_spec() == ids_of(s)
    &&& our0 == Some(l.issued()[0])
}

pub proof fn lemma_retire_may(our0: Option<Seq<u8>>, s: Seq<SpecFrame>, l: LocalCids, dcid: Seq<u8>, seq: u64, c: u64)
    requires
        local_tied(our0, s, l),
        retire_stop(l, dcid, seq) == Some(c),
    ensures
        retire_may(our0, s, dcid, seq, c),
{
    reveal(local_tied);
    reveal(local_sent_ok);
    l.lemma_wf();
    if seq <= l.max_sent_spec() {
        let i = choose|i: int| 0 <= i < l.active_spec().len() && (#[trigger] l.active_spec()[i]).0 == seq && l.active_spec()[i].1@ == dcid;
        assert(l.active_spec()[i].0 == seq);
    }
}

pub proof fn lemma_retire_ran(our0: Option<Seq<u8>>, s: Seq<SpecFrame>, l: LocalCids, dcid: Seq<u8>, seq: u64)
    requires
        local_tied(our0, s, l),
        retire_stop(l, dcid, seq) is None,
    ensures
        forall|c: u64| !#[trigger] retire_must(s, seq, c),
{
    reveal(local_tied);
    reveal(local_sent_ok);
    l.lemma_wf();
    if l.max_sent_spec() > 0 {
        let i = choose|i: int| 0 <= i < l.sent_spec().len() && (#[trigger] l.sent_spec()[i]).0 == l.max_sent_spec();
        assert(ids_of(s)[i].0 >= seq);
    }
}

/// `l2` after a step that sent none.
pub proof fn lemma_local_kept(our0: Option<Seq<u8>>, s: Seq<SpecFrame>, l: LocalCids, l2: LocalCids)
    requires
        local_tied(our0, s, l),
        l2.wf(),
        l2.issued()[0] == l.issued()[0],
        l2.sent_spec() == l.sent_spec(),
    ensures
        local_tied(our0, s, l2),
{
    reveal(local_tied);
}

pub proof fn lemma_local_new(our0: Option<Seq<u8>>, l: LocalCids)
    requires
        l.wf(),
        l.sent_spec().len() == 0,
        our0 == Some(l.issued()[0]),
    ensures
        local_tied(our0, Seq::empty(), l),
{
    reveal(local_tied);
    assert(l.sent_spec() =~= ids_of(Seq::empty()));
}

/// `l2` after a step that sent the frames `d`.
pub proof fn lemma_local_sent(our0: Option<Seq<u8>>, s: Seq<SpecFrame>, l: LocalCids, d: Seq<SpecFrame>, l2: LocalCids)
    requires
        local_tied(our0, s, l),
        l2.wf(),
        l2.issued()[0] == l.issued()[0],
        l2.sent_spec() == l.sent_spec() + ids_of(d),
    ensures
        local_tied(our0, s + d, l2),
{
    reveal(local_tied);
    crate::conn::lemma_ids_cat(s, d);
}

} // verus!
