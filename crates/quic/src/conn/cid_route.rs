//! N11 (SCT-R10, ruling COORD-R5): the CIDs the shell's table routes to this connection. `routed_g` is the set a
//! poll last left routed (`route_fold` of the log over it; only `poll_cid_updates` writes it). The log, applied in
//! order, removes only routed CIDs and keeps at most `PER_CONN` routed after every update, and its result is the
//! CIDs now routed: the client's original DCID until a Handshake packet is processed, then every CID issued, retired ones too
//! (`routed_seq`): a packet to a retired CID still reaches the connection, which drops it, so it is never answered with
//! a Stateless Reset while the connection lives (RFC 9000 §11, §21.11). That
//! holds while every `Add` so far was of a CID not routed at its point (`log_fresh`), which the shell's fresh draws
//! give it; `dirty_g` counts the polls that did not (`routed_inv`). The spec fns are closed (rlimit: their
//! bodies' sequence and set axioms stay out of every `Connection` proof); the lemmas below are their interface.
use vstd::prelude::*;
use crate::cid::ISSUE_CAP_LIFETIME;
use crate::route::{CidUpdate, PER_CONN};

verus! {

/// The CIDs routed after the updates `l` applied in order to `s`: an `Add` routes its CID, a `Remove` unroutes it, a
/// token update leaves the CIDs.
pub closed spec fn route_fold(s: Set<Seq<u8>>, l: Seq<CidUpdate>) -> Set<Seq<u8>>
    decreases l.len(),
{
    if l.len() == 0 {
        s
    } else {
        let p = route_fold(s, l.drop_last());
        match l.last() {
            CidUpdate::Add(k) => p.insert(k@),
            CidUpdate::Remove(k) => p.remove(k@),
            _ => p,
        }
    }
}

/// `l` applied in order to `s`: each `Remove` unroutes a CID routed at its point, and at most `PER_CONN` are routed
/// after every prefix.
pub closed spec fn route_valid(s: Set<Seq<u8>>, l: Seq<CidUpdate>) -> bool {
    &&& forall|j: int|
        0 <= j < l.len() && (#[trigger] l[j]) is Remove ==> route_fold(s, l.take(j)).contains(l[j]->Remove_0@)
    &&& forall|j: int| 0 <= j <= l.len() ==> (#[trigger] route_fold(s, l.take(j))).len() <= PER_CONN
}

/// Each `Add` of `l` routes a CID not routed at its point.
pub closed spec fn log_fresh(s: Set<Seq<u8>>, l: Seq<CidUpdate>) -> bool {
    forall|j: int| 0 <= j < l.len() && (#[trigger] l[j]) is Add ==> !route_fold(s, l.take(j)).contains(l[j]->Add_0@)
}

/// The CIDs in use: the client's original DCID while it is (`live`), then the CIDs issued, `a`.
pub closed spec fn routed_seq(live: bool, od: Seq<u8>, a: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    (if live {
        seq![od]
    } else {
        Seq::<Seq<u8>>::empty()
    }) + a
}

/// N11's invariant (in `wf_cidq`) over the CIDs in use `a`.
pub closed spec fn routed_inv(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, a: Seq<Seq<u8>>) -> bool {
    clean && log_fresh(r, l) ==> {
        &&& route_valid(r, l)
        &&& route_fold(r, l) == a.to_set()
        &&& a.no_duplicates()
    }
}

/// One update more.
pub proof fn lemma_fold_push(s: Set<Seq<u8>>, l: Seq<CidUpdate>, u: CidUpdate)
    ensures
        route_fold(s, l.push(u)) == match u {
            CidUpdate::Add(k) => route_fold(s, l).insert(k@),
            CidUpdate::Remove(k) => route_fold(s, l).remove(k@),
            _ => route_fold(s, l),
        },
        forall|j: int| 0 <= j <= l.len() ==> #[trigger] l.push(u).take(j) == l.take(j),
{
    assert(l.push(u).drop_last() =~= l);
    assert forall|j: int| 0 <= j <= l.len() implies #[trigger] l.push(u).take(j) == l.take(j) by {
        assert(l.push(u).take(j) =~= l.take(j));
    }
}

/// The facts of `l` kept by `l.push(u)`.
proof fn lemma_push_prefix(r: Set<Seq<u8>>, l: Seq<CidUpdate>, u: CidUpdate)
    ensures
        log_fresh(r, l.push(u)) ==> log_fresh(r, l),
        log_fresh(r, l.push(u)) && u is Add ==> !route_fold(r, l).contains(u->Add_0@),
        log_fresh(r, l) && !(u is Add) ==> log_fresh(r, l.push(u)),
        route_fold(r, l.push(u).take(l.len() as int)) == route_fold(r, l),
{
    let l2 = l.push(u);
    lemma_fold_push(r, l, u);
    assert(l2.take(l.len() as int) =~= l);
    if log_fresh(r, l2) {
        assert forall|j: int| 0 <= j < l.len() && (#[trigger] l[j]) is Add implies !route_fold(r, l.take(j)).contains(
            l[j]->Add_0@,
        ) by {
            assert(l2[j] == l[j]);
            assert(l2.take(j) == l.take(j));
        }
        if u is Add {
            assert(l2[l.len() as int] == u);
        }
    }
    if log_fresh(r, l) && !(u is Add) {
        assert forall|j: int| 0 <= j < l2.len() && (#[trigger] l2[j]) is Add implies !route_fold(r, l2.take(j)).contains(
            l2[j]->Add_0@,
        ) by {
            assert(j < l.len());
            assert(l2[j] == l[j]);
            assert(l2.take(j) == l.take(j));
        }
    }
}

/// `route_valid` one update more, when the update is valid and the new set within `PER_CONN`.
proof fn lemma_valid_push(r: Set<Seq<u8>>, l: Seq<CidUpdate>, u: CidUpdate)
    requires
        route_valid(r, l),
        u is Remove ==> route_fold(r, l).contains(u->Remove_0@),
        route_fold(r, l.push(u)).len() <= PER_CONN,
    ensures
        route_valid(r, l.push(u)),
{
    let l2 = l.push(u);
    lemma_fold_push(r, l, u);
    assert(l2.take(l2.len() as int) =~= l2);
    assert(l2.take(l.len() as int) =~= l);
    assert forall|j: int| 0 <= j < l2.len() && (#[trigger] l2[j]) is Remove implies route_fold(r, l2.take(j)).contains(
        l2[j]->Remove_0@,
    ) by {
        if j < l.len() {
            assert(l2[j] == l[j]);
            assert(l2.take(j) == l.take(j));
        } else {
            assert(l2[j] == u);
        }
    }
    assert forall|j: int| 0 <= j <= l2.len() implies (#[trigger] route_fold(r, l2.take(j))).len() <= PER_CONN by {
        if j <= l.len() {
            assert(l2.take(j) == l.take(j));
        }
    }
}

/// An `Add` of a CID put in use (`a.push(k)`, within `PER_CONN`).
pub proof fn lemma_route_add(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, a: Seq<Seq<u8>>, u: CidUpdate)
    requires
        routed_inv(r, clean, l, a),
        u is Add,
        a.len() + 1 <= PER_CONN,
    ensures
        routed_inv(r, clean, l.push(u), a.push(u->Add_0@)),
{
    let k = u->Add_0@;
    let l2 = l.push(u);
    let a2 = a.push(k);
    lemma_push_prefix(r, l, u);
    lemma_fold_push(r, l, u);
    if clean && log_fresh(r, l2) {
        assert(!a.contains(k));
        assert(route_fold(r, l2) =~= a2.to_set()) by {
            assert forall|x: Seq<u8>| a2.to_set().contains(x) == (a.to_set().contains(x) || x == k) by {
                if x == k {
                    assert(a2[a.len() as int] == k);
                } else if a2.contains(x) {
                    let i = choose|i: int| 0 <= i < a2.len() && a2[i] == x;
                    assert(a[i] == x);
                } else if a.contains(x) {
                    let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
                    assert(a2[i] == x);
                }
            }
        }
        assert(a2.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < a2.len() && 0 <= j < a2.len() && i != j implies a2[i] != a2[j] by {
                if i < a.len() && j < a.len() {
                } else if i < a.len() {
                    assert(a.contains(a[i]));
                } else if j < a.len() {
                    assert(a.contains(a[j]));
                }
            }
        }
        a2.lemma_cardinality_of_set();
        lemma_valid_push(r, l, u);
    }
}

/// A `Remove` of the CID at `i` of those in use, put out of use (`a.remove(i)`).
pub proof fn lemma_route_remove(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, a: Seq<Seq<u8>>, i: int, u: CidUpdate)
    requires
        routed_inv(r, clean, l, a),
        0 <= i < a.len(),
        u is Remove,
        u->Remove_0@ == a[i],
    ensures
        routed_inv(r, clean, l.push(u), a.remove(i)),
{
    let k = a[i];
    let l2 = l.push(u);
    let a2 = a.remove(i);
    lemma_push_prefix(r, l, u);
    lemma_fold_push(r, l, u);
    if clean && log_fresh(r, l2) {
        assert(a.to_set().contains(k));
        assert(route_fold(r, l2) =~= a2.to_set()) by {
            assert forall|x: Seq<u8>| a2.to_set().contains(x) == (a.to_set().contains(x) && x != k) by {
                if a2.contains(x) {
                    let m = choose|m: int| 0 <= m < a2.len() && a2[m] == x;
                    if m < i {
                        assert(a[m] == x);
                    } else {
                        assert(a[m + 1] == x);
                    }
                }
                if a.contains(x) && x != k {
                    let m = choose|m: int| 0 <= m < a.len() && a[m] == x;
                    if m < i {
                        assert(a2[m] == x);
                    } else {
                        assert(m != i);
                        assert(a2[m - 1] == x);
                    }
                }
            }
        }
        assert(a2.no_duplicates()) by {
            assert forall|p: int, q: int| 0 <= p < a2.len() && 0 <= q < a2.len() && p != q implies a2[p] != a2[q] by {
                let p1 = if p < i { p } else { p + 1 };
                let q1 = if q < i { q } else { q + 1 };
                assert(a2[p] == a[p1] && a2[q] == a[q1]);
            }
        }
        vstd::set_lib::lemma_len_subset(route_fold(r, l2), route_fold(r, l));
        assert(l.take(l.len() as int) =~= l);
        lemma_valid_push(r, l, u);
    }
}

/// A poll: the log applied to the routed set and taken. The routed set after is the log's fold; `clean` records
/// whether the log was fresh.
pub proof fn lemma_route_poll(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, a: Seq<Seq<u8>>)
    requires
        routed_inv(r, clean, l, a),
        a.len() <= PER_CONN,
    ensures
        routed_inv(route_fold(r, l), clean && log_fresh(r, l), Seq::empty(), a),
{
    let e = Seq::<CidUpdate>::empty();
    let r2 = route_fold(r, l);
    if clean && log_fresh(r, l) {
        assert(route_fold(r2, e) == r2);
        assert(e.take(0) =~= e);
        a.lemma_cardinality_of_set();
    }
}

/// `accept`: nothing routed, the log the original DCID's `Add` then the first issued CID's.
pub proof fn lemma_route_accept(u0: CidUpdate, u1: CidUpdate)
    requires
        u0 is Add,
        u1 is Add,
    ensures
        routed_inv(Set::empty(), true, seq![u0, u1], seq![u0->Add_0@, u1->Add_0@]),
{
    let e = Seq::<CidUpdate>::empty();
    let a = Seq::<Seq<u8>>::empty();
    assert(route_fold(Set::empty(), e) =~= a.to_set());
    assert(e.take(0) =~= e);
    assert(routed_inv(Set::empty(), true, e, a));
    lemma_route_add(Set::empty(), true, e, a, u0);
    assert(e.push(u0) =~= seq![u0]);
    assert(a.push(u0->Add_0@) =~= seq![u0->Add_0@]);
    lemma_route_add(Set::empty(), true, seq![u0], seq![u0->Add_0@], u1);
    assert(seq![u0].push(u1) =~= seq![u0, u1]);
    assert(seq![u0->Add_0@].push(u1->Add_0@) =~= seq![u0->Add_0@, u1->Add_0@]);
}

/// The fold over a log followed by token updates only is the log's; valid if the log is.
pub proof fn lemma_fold_tokens(s: Set<Seq<u8>>, l: Seq<CidUpdate>, out: Seq<CidUpdate>)
    requires
        l.len() <= out.len(),
        forall|i: int| 0 <= i < l.len() ==> #[trigger] out[i] == l[i],
        forall|i: int| l.len() <= i < out.len() ==> (#[trigger] out[i]) is AddToken || out[i] is RemoveToken,
    ensures
        forall|j: int| l.len() <= j <= out.len() ==> #[trigger] route_fold(s, out.take(j)) == route_fold(s, l),
        route_fold(s, out) == route_fold(s, l),
        route_valid(s, l) ==> route_valid(s, out),
    decreases out.len(),
{
    assert(out.take(out.len() as int) =~= out);
    if out.len() == l.len() {
        assert(out =~= l);
    } else {
        let p = out.drop_last();
        lemma_fold_tokens(s, l, p);
        assert(out =~= p.push(out.last()));
        lemma_fold_push(s, p, out.last());
        assert forall|j: int| l.len() <= j <= out.len() implies #[trigger] route_fold(s, out.take(j)) == route_fold(s, l) by {
            if j < out.len() {
                assert(out.take(j) =~= p.take(j));
            }
        }
    }
    if route_valid(s, l) {
        assert forall|j: int| 0 <= j < out.len() && (#[trigger] out[j]) is Remove implies route_fold(s, out.take(j)).contains(
            out[j]->Remove_0@,
        ) by {
            assert(out[j] == l[j]);
            assert(out.take(j) =~= l.take(j));
        }
        assert forall|j: int| 0 <= j <= out.len() implies (#[trigger] route_fold(s, out.take(j))).len() <= PER_CONN by {
            if j <= l.len() {
                assert(out.take(j) =~= l.take(j));
            } else {
                assert(l.take(l.len() as int) =~= l);
            }
        }
    }
}

/// Every CID of `s` was issued, or is the original while that is in use.
#[verifier::opaque]
pub open spec fn routed_ours(s: Set<Seq<u8>>, live: bool, od: Seq<u8>, a: Seq<Seq<u8>>) -> bool {
    forall|x: Seq<u8>| #[trigger] s.contains(x) ==> a.contains(x) || live && x == od
}

/// What the invariant gives a reset: while every `Add` was fresh, the log leaves every CID issued routed, and no other but the original.
pub proof fn lemma_issued_routed(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, live: bool, od: Seq<u8>, a: Seq<Seq<u8>>)
    requires
        routed_inv(r, clean, l, routed_seq(live, od, a)),
        clean && log_fresh(r, l),
    ensures
        forall|i: int| 0 <= i < a.len() ==> route_fold(r, l).contains(#[trigger] a[i]),
        live ==> route_fold(r, l).contains(od),
        routed_ours(route_fold(r, l), live, od, a),
{
    reveal(routed_ours);
    let s = routed_seq(live, od, a);
    let off: int = if live { 1 } else { 0 };
    if live {
        assert(s[0] == od);
        assert(s.to_set().contains(od));
    }
    assert forall|i: int| 0 <= i < a.len() implies route_fold(r, l).contains(#[trigger] a[i]) by {
        assert(s[off + i] == a[i]);
        assert(s.to_set().contains(a[i]));
    }
    assert forall|x: Seq<u8>| #[trigger] route_fold(r, l).contains(x) implies a.contains(x) || live && x == od by {
        assert(s.contains(x));
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        if i >= off {
            assert(a[i - off] == x);
        }
    }
}

/// The fold over no update; no update is fresh.
pub proof fn lemma_fold_empty(s: Set<Seq<u8>>)
    ensures
        route_fold(s, Seq::empty()) == s,
        log_fresh(s, Seq::empty()),
{
}

/// The fold over a log with no `Add` routes nothing new.
pub proof fn lemma_fold_none(s: Set<Seq<u8>>, l: Seq<CidUpdate>)
    requires
        forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Add),
    ensures
        route_fold(s, l).subset_of(s),
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies !((#[trigger] p[i]) is Add) by {
            assert(p[i] == l[i]);
        }
        assert(!(l[l.len() - 1] is Add));
        lemma_fold_none(s, p);
    }
}

/// The fold over a log that moves no route.
pub proof fn lemma_fold_still(s: Set<Seq<u8>>, l: Seq<CidUpdate>)
    requires
        forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is Add) && !(l[i] is Remove),
    ensures
        route_fold(s, l) == s,
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies !((#[trigger] p[i]) is Add) && !(p[i] is Remove) by {
            assert(p[i] == l[i]);
        }
        assert(!(l[l.len() - 1] is Add) && !(l[l.len() - 1] is Remove));
        lemma_fold_still(s, p);
    }
}

/// What `route_valid` says of the prefix ending at `j`.
pub proof fn lemma_valid_at(s: Set<Seq<u8>>, l: Seq<CidUpdate>, j: int)
    requires
        route_valid(s, l),
        0 <= j <= l.len(),
    ensures
        route_fold(s, l.take(j)).len() <= PER_CONN,
        j < l.len() && l[j] is Remove ==> route_fold(s, l.take(j)).contains(l[j]->Remove_0@),
{
}

/// `log_fresh` from its clause.
pub proof fn lemma_fresh_intro(s: Set<Seq<u8>>, l: Seq<CidUpdate>)
    requires
        forall|j: int| 0 <= j < l.len() && (#[trigger] l[j]) is Add ==> !route_fold(s, l.take(j)).contains(l[j]->Add_0@),
    ensures
        log_fresh(s, l),
{
}

/// `accept`: the original DCID, then the first issued CID (`e`), both in use.
pub proof fn lemma_route_accept_conn(od: Seq<u8>, e: Seq<u8>, u0: CidUpdate, u1: CidUpdate)
    requires
        u0 is Add,
        u1 is Add,
        u0->Add_0@ == od,
        u1->Add_0@ == e,
    ensures
        routed_inv(Set::empty(), true, seq![u0, u1], routed_seq(true, od, seq![e])),
{
    lemma_route_accept(u0, u1);
    assert(routed_seq(true, od, seq![e]) =~= seq![u0->Add_0@, u1->Add_0@]);
}

/// `issue_cids`: a CID issued (`a1` is `a0` and one entry more) and its `Add` logged.
pub proof fn lemma_route_issue(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, live: bool, od: Seq<u8>,
    a0: Seq<Seq<u8>>, a1: Seq<Seq<u8>>, u: CidUpdate)
    requires
        routed_inv(r, clean, l, routed_seq(live, od, a0)),
        u is Add,
        a1 == a0.push(u->Add_0@),
        a0.len() < ISSUE_CAP_LIFETIME,
    ensures
        routed_inv(r, clean, l.push(u), routed_seq(live, od, a1)),
{
    assert(routed_seq(live, od, a1) =~= routed_seq(live, od, a0).push(u->Add_0@));
    lemma_route_add(r, clean, l, routed_seq(live, od, a0), u);
}

/// The first Handshake packet processed: the original DCID out of use and its `Remove` logged.
pub proof fn lemma_route_drop_od(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, od: Seq<u8>, a: Seq<Seq<u8>>,
    u: CidUpdate)
    requires
        routed_inv(r, clean, l, routed_seq(true, od, a)),
        u is Remove,
        u->Remove_0@ == od,
    ensures
        routed_inv(r, clean, l.push(u), routed_seq(false, od, a)),
{
    assert(routed_seq(false, od, a) =~= routed_seq(true, od, a).remove(0));
    lemma_route_remove(r, clean, l, routed_seq(true, od, a), 0, u);
}

/// `poll_cid_updates`: the log folded into the routed CIDs and taken.
pub proof fn lemma_route_poll_conn(r: Set<Seq<u8>>, clean: bool, l: Seq<CidUpdate>, live: bool, od: Seq<u8>,
    a: Seq<Seq<u8>>)
    requires
        routed_inv(r, clean, l, routed_seq(live, od, a)),
        a.len() <= ISSUE_CAP_LIFETIME,
    ensures
        routed_inv(route_fold(r, l), clean && log_fresh(r, l), Seq::empty(), routed_seq(live, od, a)),
        clean && log_fresh(r, l) ==> route_valid(r, l),
{
    lemma_route_poll(r, clean, l, routed_seq(live, od, a));
}

} // verus!
