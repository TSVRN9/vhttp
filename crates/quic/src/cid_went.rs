//! Which of the client's connection IDs we have sent with (RFC 9000 §10.3.1: only their reset tokens are looked for). The mark is the
//! last field of a `PeerEntry`: a NEW_CONNECTION_ID, a retirement or a path's choice of an ID leaves it as it was (`went_kept`), and
//! `PeerCids::mark_sent` alone sets it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cid::{peer_has_seq, peer_sorted};
#[cfg(verus_keep_ghost)]
use crate::api_spec::cid_hist::cid_once;
#[allow(unused_imports)]
use crate::cid::PeerCids;
use crate::cid::PeerEntry;
#[cfg(verus_keep_ghost)]
use crate::cid::{cids_step, entry_from};
#[allow(unused_imports)]
use crate::datagram::SpecOutDatagram;

verus! {

/// A datagram of `log` went under the connection ID `c`.
pub open spec fn gone_under(log: Seq<SpecOutDatagram>, c: Seq<u8>) -> bool {
    exists|n: int| 0 <= n < log.len() && (#[trigger] log[n]).packets.len() > 0 && log[n].packets[0].dcid == c
}

/// `n` is `o` with the entries of the ID `c` marked as sent with, and nothing else.
pub open spec fn marked_sent(o: Seq<PeerEntry>, n: Seq<PeerEntry>, c: Seq<u8>) -> bool {
    &&& n.len() == o.len()
    &&& forall|i: int| 0 <= i < o.len() ==> #[trigger] n[i] == (o[i].0, o[i].1, o[i].2, o[i].3, o[i].4 || o[i].1@ == c)
}

/// Entry `x` is one of `o` with the same mark, or a new one that nothing was sent with.
pub open spec fn went_as(o: Seq<PeerEntry>, x: PeerEntry) -> bool {
    ||| exists|i: int| 0 <= i < o.len() && (#[trigger] o[i]).0 == x.0 && o[i].4 == x.4
    ||| !x.4 && !peer_has_seq(o, x.0)
}

/// The entry numbered `s` is marked as sent with.
#[verifier::opaque]
pub open spec fn went(e: Seq<PeerEntry>, s: u64) -> bool {
    exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0 == s && e[i].4
}

/// The client gave the connection ID `c`.
pub open spec fn cid_given(rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>, c: Seq<u8>) -> bool {
    exists|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == c
}

/// Every datagram of `log` went under an ID that the client gave.
#[verifier::opaque]
pub open spec fn log_given(log: Seq<SpecOutDatagram>, rc: Map<u64, (Seq<u8>, Option<[u8; 16]>)>) -> bool {
    forall|n: int| 0 <= n < log.len() && (#[trigger] log[n]).packets.len() > 0 ==> cid_given(rc, log[n].packets[0].dcid)
}

/// The other way round from `rfc_resets::used_sent`: an ID with a reset token, not told to retire, that a datagram of `log` went under is marked as sent
/// with, so that its token is looked for (RFC 9000 §10.3.1). Of an ID that the client gave under one number, as §5.1 asks of it.
#[verifier::opaque]
pub open spec fn log_marked(log: Seq<SpecOutDatagram>, q: PeerCids) -> bool {
    let rc = q.received_cids();
    forall|s: u64| #[trigger] rc.dom().contains(s) && s >= q.largest_rpt_spec() && rc[s].1 is Some && cid_once(rc, rc[s].0) && gone_under(log, rc[s].0)
        ==> went(q.entries(), s)
}

/// No ID is marked or unmarked.
#[verifier::opaque]
pub open spec fn went_kept(o: Seq<PeerEntry>, n: Seq<PeerEntry>) -> bool {
    forall|j: int| 0 <= j < n.len() ==> went_as(o, #[trigger] n[j])
}

pub proof fn lemma_went_same(o: Seq<PeerEntry>)
    ensures
        went_kept(o, o),
{
    reveal(went_kept);
}

pub proof fn lemma_went_trans(a: Seq<PeerEntry>, b: Seq<PeerEntry>, c: Seq<PeerEntry>)
    requires
        went_kept(a, b),
        went_kept(b, c),
        forall|s: u64| #[trigger] peer_has_seq(c, s) && peer_has_seq(a, s) ==> peer_has_seq(b, s),
    ensures
        went_kept(a, c),
{
    reveal(went_kept);
    assert forall|j: int| 0 <= j < c.len() implies went_as(a, #[trigger] c[j]) by {
        assert(went_as(b, c[j]));
        assert(peer_has_seq(c, c[j].0));
        if peer_has_seq(b, c[j].0) {
            let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == c[j].0 && b[i].4 == c[j].4;
            assert(went_as(a, b[i]));
        }
    }
}

/// The entries of `n` are some of `o`'s.
pub proof fn lemma_went_fewer(o: Seq<PeerEntry>, n: Seq<PeerEntry>)
    requires
        forall|j: int| 0 <= j < n.len() ==> o.contains(#[trigger] n[j]),
    ensures
        went_kept(o, n),
{
    reveal(went_kept);
    assert forall|j: int| 0 <= j < n.len() implies went_as(o, #[trigger] n[j]) by {
        let i = choose|i: int| 0 <= i < o.len() && o[i] == n[j];
        assert(o[i].0 == n[j].0);
    }
}

pub proof fn lemma_went_skip(o: Seq<PeerEntry>, k: int)
    requires
        0 <= k <= o.len(),
    ensures
        went_kept(o, o.skip(k)),
{
    let n = o.skip(k);
    assert forall|j: int| 0 <= j < n.len() implies o.contains(#[trigger] n[j]) by {
        assert(n[j] == o[j + k]);
    }
    lemma_went_fewer(o, n);
}

pub proof fn lemma_went_insert(o: Seq<PeerEntry>, pos: int, x: PeerEntry)
    requires
        0 <= pos <= o.len(),
        !x.4,
        !peer_has_seq(o, x.0),
    ensures
        went_kept(o, o.insert(pos, x)),
{
    reveal(went_kept);
    let n = o.insert(pos, x);
    assert forall|j: int| 0 <= j < n.len() implies went_as(o, #[trigger] n[j]) by {
        if j != pos {
            let i = if j < pos { j } else { j - 1 };
            assert(n[j] == o[i]);
        }
    }
}

/// One entry changed, but not in its number or its mark.
pub proof fn lemma_went_update(o: Seq<PeerEntry>, i: int, x: PeerEntry)
    requires
        0 <= i < o.len(),
        x.0 == o[i].0,
        x.4 == o[i].4,
    ensures
        went_kept(o, o.update(i, x)),
{
    reveal(went_kept);
    let n = o.update(i, x);
    assert forall|j: int| 0 <= j < n.len() implies went_as(o, #[trigger] n[j]) by {
        assert(o[j].0 == n[j].0 && o[j].4 == n[j].4);
    }
}

/// The mark of an entry with the same number is the same.
pub proof fn lemma_went_at(o: Seq<PeerEntry>, n: Seq<PeerEntry>, j: int)
    requires
        went_kept(o, n),
        peer_sorted(o),
        0 <= j < n.len(),
    ensures
        forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]).0 == n[j].0 ==> o[i].4 == n[j].4,
        !peer_has_seq(o, n[j].0) ==> !n[j].4,
{
    reveal(went_kept);
    assert(went_as(o, n[j]));
    assert forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]).0 == n[j].0 implies o[i].4 == n[j].4 by {
        assert(peer_has_seq(o, n[j].0));
        let w = choose|w: int| 0 <= w < o.len() && (#[trigger] o[w]).0 == n[j].0 && o[w].4 == n[j].4;
        assert(w == i) by {
            if w < i {
                assert(o[w].0 < o[i].0);
            } else if i < w {
                assert(o[i].0 < o[w].0);
            }
        }
    }
}

/// A longer log.
pub proof fn lemma_gone_more(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, c: Seq<u8>)
    requires
        gone_under(log, c) || d.packets.len() > 0 && d.packets[0].dcid == c,
    ensures
        gone_under(log.push(d), c),
{
    let l = log.push(d);
    if gone_under(log, c) {
        let n = choose|n: int| 0 <= n < log.len() && (#[trigger] log[n]).packets.len() > 0 && log[n].packets[0].dcid == c;
        assert(l[n] == log[n]);
    } else {
        assert(l[log.len() as int] == d);
    }
}

/// `PeerCids::on_new_cid` took a frame: what was marked and is not told to retire is marked still.
#[verifier::spinoff_prover]
pub proof fn lemma_new_went(p: PeerCids, q: PeerCids)
    requires
        p.wf(),
        q.wf(),
        cids_step(p.entries(), p.received_cids(), q.entries(), q.received_cids()),
        forall|s: u64| s >= q.largest_rpt_spec() ==> #[trigger] q.evicted(s) == p.evicted(s),
        p.largest_rpt_spec() <= q.largest_rpt_spec(),
    ensures
        forall|s: u64| s >= q.largest_rpt_spec() && went(p.entries(), s) ==> #[trigger] went(q.entries(), s),
{
    p.lemma_wf();
    q.lemma_wf();
    let (e0, e1) = (p.entries(), q.entries());
    reveal(cids_step);
    assert forall|s: u64| s >= q.largest_rpt_spec() && went(e0, s) implies #[trigger] went(e1, s) by {
        reveal(went);
        let i = choose|i: int| 0 <= i < e0.len() && (#[trigger] e0[i]).0 == s && e0[i].4;
        assert(p.received_cids().dom().contains(e0[i].0));
        assert(peer_has_seq(e0, s));
        assert(q.received_cids().dom().contains(s) && !p.evicted(s) && !q.evicted(s));
        assert(peer_has_seq(e1, s));
        let j = choose|j: int| 0 <= j < e1.len() && (#[trigger] e1[j]).0 == s;
        assert(entry_from(e0, e1[j]));
        let k = choose|k: int| 0 <= k < e0.len() && (#[trigger] e0[k]).0 == e1[j].0 && e0[k].1@ == e1[j].1@ && (e0[k].3 ==> e1[j].3) && e1[j].4 == e0[k].4;
        assert(k == i) by {
            if k < i {
                assert(e0[k].0 < e0[i].0);
            } else if i < k {
                assert(e0[i].0 < e0[k].0);
            }
        }
    }
}

/// One entry changed, not its number nor its mark.
pub proof fn lemma_went_one(o: Seq<PeerEntry>, n: Seq<PeerEntry>, w: int)
    requires
        0 <= w < o.len(),
        n == o.update(w, (o[w].0, o[w].1, o[w].2, true, o[w].4)),
    ensures
        forall|s: u64| went(o, s) ==> #[trigger] went(n, s),
{
    reveal(went);
    assert forall|s: u64| went(o, s) implies #[trigger] went(n, s) by {
        let i = choose|i: int| 0 <= i < o.len() && (#[trigger] o[i]).0 == s && o[i].4;
        assert(n[i].0 == s && n[i].4);
    }
}

/// `PeerCids::mark_sent` unmarks none, and marks the entry of `c`.
pub proof fn lemma_went_marked(o: Seq<PeerEntry>, n: Seq<PeerEntry>, c: Seq<u8>)
    requires
        marked_sent(o, n, c),
    ensures
        forall|s: u64| went(o, s) ==> #[trigger] went(n, s),
{
    reveal(went);
    assert forall|s: u64| went(o, s) implies #[trigger] went(n, s) by {
        let i = choose|i: int| 0 <= i < o.len() && (#[trigger] o[i]).0 == s && o[i].4;
        assert(n[i].0 == s && n[i].4);
    }
}

/// Nothing sent.
pub proof fn lemma_marked_new(q: PeerCids)
    ensures
        log_marked(Seq::empty(), q),
        log_given(Seq::empty(), q.received_cids()),
{
    reveal(log_marked);
    reveal(log_given);
}

/// A step that receives no connection ID and sends nothing.
pub proof fn lemma_marked_kept(log: Seq<SpecOutDatagram>, q: PeerCids, q2: PeerCids)
    requires
        log_marked(log, q),
        log_given(log, q.received_cids()),
        crate::conn::peer_ids_left(q, q2),
    ensures
        log_marked(log, q2),
        log_given(log, q2.received_cids()),
{
    reveal(log_marked);
}

/// A NEW_CONNECTION_ID taken. Its ID is new and nothing went under it, or the client gave the ID before under another number.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_ran(log: Seq<SpecOutDatagram>, q: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, q2: PeerCids)
    requires
        q.wf(),
        log_marked(log, q),
        log_given(log, q.received_cids()),
        crate::conn::new_cid_moves(q, limit, seq, rpt, cid, token, q2),
    ensures
        log_marked(log, q2),
        log_given(log, q2.received_cids()),
{
    q.lemma_wf();
    let (rc, rc2) = (q.received_cids(), q2.received_cids());
    assert forall|s: u64| #[trigger] rc.dom().contains(s) implies rc2.dom().contains(s) && rc2[s] == rc[s] by {}
    assert(log_given(log, rc2)) by {
        reveal(log_given);
        assert forall|n: int| 0 <= n < log.len() && (#[trigger] log[n]).packets.len() > 0 implies cid_given(rc2, log[n].packets[0].dcid) by {
            let s = choose|s: u64| #[trigger] rc.dom().contains(s) && rc[s].0 == log[n].packets[0].dcid;
            assert(rc2.dom().contains(s));
        }
    }
    reveal(log_marked);
    assert forall|s: u64| #[trigger] rc2.dom().contains(s) && s >= q2.largest_rpt_spec() && rc2[s].1 is Some && cid_once(rc2, rc2[s].0) && gone_under(log, rc2[s].0)
        implies went(q2.entries(), s) by {
        if rc.dom().contains(s) {
            assert(cid_once(rc, rc[s].0));
            assert(went(q.entries(), s));
        } else {
            reveal(log_given);
            let n = choose|n: int| 0 <= n < log.len() && (#[trigger] log[n]).packets.len() > 0 && log[n].packets[0].dcid == rc2[s].0;
            let t = choose|t: u64| #[trigger] rc.dom().contains(t) && rc[t].0 == log[n].packets[0].dcid;
            assert(rc2.dom().contains(t) && rc2[t].0 == rc2[s].0);
            assert(false);
        }
    }
}

/// A datagram sent, and the ID it went under marked.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_sent(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, q: PeerCids, q2: PeerCids)
    requires
        q2.wf(),
        crate::rfc_cids::none_evicted(q2),
        log_marked(log, q),
        log_given(log, q.received_cids()),
        crate::conn::peer_ids_left(q, q2),
        d.packets.len() > 0 ==> cid_given(q2.received_cids(), d.packets[0].dcid),
        forall|i: int| 0 <= i < q2.entries().len() && (#[trigger] q2.entries()[i]).1@ == d.packets[0].dcid && d.packets.len() > 0 && q2.entries()[i].2 is Some
            ==> q2.entries()[i].4,
    ensures
        log_marked(log.push(d), q2),
        log_given(log.push(d), q2.received_cids()),
{
    q2.lemma_wf();
    let (l, rc) = (log.push(d), q2.received_cids());
    assert(log_given(l, rc)) by {
        reveal(log_given);
        assert forall|n: int| 0 <= n < l.len() && (#[trigger] l[n]).packets.len() > 0 implies cid_given(rc, l[n].packets[0].dcid) by {
            if n < log.len() {
                assert(l[n] == log[n]);
            }
        }
    }
    reveal(log_marked);
    assert forall|s: u64| #[trigger] rc.dom().contains(s) && s >= q2.largest_rpt_spec() && rc[s].1 is Some && cid_once(rc, rc[s].0) && gone_under(l, rc[s].0)
        implies went(q2.entries(), s) by {
        let n = choose|n: int| 0 <= n < l.len() && (#[trigger] l[n]).packets.len() > 0 && l[n].packets[0].dcid == rc[s].0;
        if n < log.len() {
            assert(log[n] == l[n]);
            assert(gone_under(log, rc[s].0));
            assert(went(q.entries(), s));
        } else {
            assert(!q2.evicted(s));
            assert(peer_has_seq(q2.entries(), s));
            let i = choose|i: int| 0 <= i < q2.entries().len() && (#[trigger] q2.entries()[i]).0 == s;
            assert(q2.entries()[i].1@ == rc[s].0 && q2.entries()[i].2 is Some);
            reveal(went);
        }
    }
}

} // verus!
