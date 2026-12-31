//! A connection that ends on an address it never validated did not move to it late: every other way off an address leads to a validated one
//! (`master::current_path`: a packet, a `Path` act, or the path's failure, which goes back to `last_valid`), and an address once validated
//! stays so. So with no packet and no `Path` act from act `k` on, the path is one from there (`gone_closed::stays`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::no_drop;
use crate::gone_closed::stays;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;

verus! {

/// `y` was validated by some act of `a`.
spec fn valid_once(h: Seq<Ev>, a: Seq<Act>, y: Addr) -> bool {
    exists|m: int| 0 <= m <= a.len() && #[trigger] validated(h, a.take(m), y)
}

/// What the server goes back to is validated.
#[verifier::spinoff_prover]
proof fn lemma_back_valid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        last_valid(h, cfg, l, a, n) is Some ==> valid_once(h, a, last_valid(h, cfg, l, a, n)->0),
    decreases n,
{
    reveal_with_fuel(last_valid, 2);
    if n == 0 || n > a.len() {
        assert(last_valid(h, cfg, l, a, n) is None);
    } else if exists|x: Addr| #[trigger] heard_at(h, a, n, x) && !path_failed(h, cfg, l, a, x) {
        let y = choose|x: Addr| #[trigger] heard_at(h, a, n, x) && !path_failed(h, cfg, l, a, x);
        reveal(heard_at);
        assert(validated(h, a.take(n as int), y));
        assert(last_valid(h, cfg, l, a, n) == Some(y));
        assert(validated(h, a.take(n as int), y) && 0 <= n as int <= a.len());
        assert(valid_once(h, a, y));
    } else if exists|x: Addr| #[trigger] validated_by(h, a, n, x) && !path_failed(h, cfg, l, a, x) {
        reveal(last_answered);
        let y = last_answered(h, cfg, l, a, n);
        // the `choose` has a witness: an address of the last such frame, or with none any that was validated
        let w = choose|x: Addr| #[trigger] validated_by(h, a, n, x) && !path_failed(h, cfg, l, a, x);
        let last = |x: Addr|
            forall|y: Addr, j: int| #[trigger] answer_frame(h, a, n, y, j) && validated_by(h, a, n, y) && !path_failed(h, cfg, l, a, y)
                ==> exists|k: int| j <= k && #[trigger] answer_frame(h, a, n, x, k);
        if exists|z: Addr| #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) && last(z) {
            let z = choose|z: Addr| #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) && last(z);
            assert(validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z));
        }
        assert(validated_by(h, a, n, y));
        reveal(validated_by);
        assert(validated(h, a.take(n as int), y));
        assert(last_valid(h, cfg, l, a, n) == Some(y));
        assert(validated(h, a.take(n as int), y) && 0 <= n as int <= a.len());
        assert(valid_once(h, a, y));
    } else {
        lemma_back_valid(h, cfg, l, a, (n - 1) as nat);
        assert(last_valid(h, cfg, l, a, n) == last_valid(h, cfg, l, a, (n - 1) as nat));
    }
}

/// An address validated by some act is validated at the end: no act forgets a path.
proof fn lemma_valid_at_end(h: Seq<Ev>, a: Seq<Act>, m: int, y: Addr)
    requires
        0 <= m <= a.len(),
        no_drop(a),
        validated(h, a.take(m), y),
    ensures
        validated(h, a, y),
{
    assert(a.take(m).is_prefix_of(a));
    crate::paths_valid::lemma_validated_more(h, a.take(m), a, y);
}

/// One act that is no packet and no `Path`: the path is as before, or a validated one.
#[verifier::spinoff_prover]
proof fn lemma_one_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 < n < a.len(),
        no_drop(a),
        !(a[n] is Opened) && !(a[n] is Path),
    ensures
        ({
            let x = current_path(h, cfg, l, a.take(n));
            let y = current_path(h, cfg, l, a.take(n + 1));
            y == x || validated(h, a, y)
        }),
{
    let f = a.take(n + 1);
    assert(f.len() == n + 1 && f.last() == a[n] && f.drop_last() =~= a.take(n));
    let x = current_path(h, cfg, l, a.take(n));
    if current_path(h, cfg, l, f) != x {
        assert(current_path(h, cfg, l, f) == last_valid(h, cfg, l, f, f.len())->0 && last_valid(h, cfg, l, f, f.len()) is Some) by {
            reveal_with_fuel(current_path, 2);
        }
        let y = current_path(h, cfg, l, f);
        lemma_back_valid(h, cfg, l, f, f.len());
        assert(valid_once(h, f, y));
        let m = choose|m: int| 0 <= m <= f.len() && #[trigger] validated(h, f.take(m), y);
        assert(f.take(m) =~= a.take(m));
        lemma_valid_at_end(h, a, m, y);
    }
}

/// Once on a validated address, the connection ends on one.
proof fn lemma_stays_valid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, n: int)
    requires
        0 < k <= n <= a.len(),
        no_drop(a),
        forall|v: int| k <= v < a.len() ==> !((#[trigger] a[v]) is Opened) && !(a[v] is Path),
        validated(h, a, current_path(h, cfg, l, a.take(n))),
    ensures
        validated(h, a, current_path(h, cfg, l, a)),
    decreases a.len() - n,
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        lemma_one_step(h, cfg, l, a, n);
        lemma_stays_valid(h, cfg, l, a, k, n + 1);
    }
}

pub(crate) proof fn lemma_unproved_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int)
    requires
        0 < k <= a.len(),
        no_drop(a),
        !validated(h, a, current_path(h, cfg, l, a)),
        forall|v: int| k <= v < a.len() ==> !((#[trigger] a[v]) is Opened) && !(a[v] is Path),
    ensures
        stays(h, cfg, l, a, k),
{
    let x = current_path(h, cfg, l, a.take(k));
    assert forall|n: int| k <= n <= a.len() implies current_path(h, cfg, l, #[trigger] a.take(n)) == x by {
        lemma_same_upto(h, cfg, l, a, k, n);
    }
    assert forall|v: int| k <= v < a.len() implies #[trigger] a[v] != (Act::Dropped { to: x }) by {
        reveal(no_drop);
    }
    reveal(stays);
}

proof fn lemma_same_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, n: int)
    requires
        0 < k <= n <= a.len(),
        no_drop(a),
        !validated(h, a, current_path(h, cfg, l, a)),
        forall|v: int| k <= v < a.len() ==> !((#[trigger] a[v]) is Opened) && !(a[v] is Path),
    ensures
        current_path(h, cfg, l, a.take(n)) == current_path(h, cfg, l, a.take(k)),
    decreases n,
{
    if n > k {
        lemma_same_upto(h, cfg, l, a, k, n - 1);
        lemma_one_step(h, cfg, l, a, n - 1);
        if current_path(h, cfg, l, a.take(n)) != current_path(h, cfg, l, a.take(n - 1)) {
            lemma_stays_valid(h, cfg, l, a, k, n);
        }
    }
}

} // verus!
