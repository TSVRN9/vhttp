//! Which of the client's connection IDs we have sent with (RFC 9000 §10.3.1: only their reset tokens are looked for). The mark is the
//! last field of a `PeerEntry`: a NEW_CONNECTION_ID, a retirement or a path's choice of an ID leaves it as it was (`went_kept`), and
//! `PeerCids::mark_sent` alone sets it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cid::{peer_has_seq, peer_sorted};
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

pub proof fn lemma_went_remove(o: Seq<PeerEntry>, i: int)
    requires
        0 <= i < o.len(),
    ensures
        went_kept(o, o.remove(i)),
{
    let n = o.remove(i);
    assert forall|j: int| 0 <= j < n.len() implies o.contains(#[trigger] n[j]) by {
        assert(n[j] == o[if j < i { j } else { j + 1 }]);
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

} // verus!
