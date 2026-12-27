//! **Numbers of 3, 5, 6 or 7 bytes cut into such as a machine writes** (docs/x86/calls.md §2.3): one byte laid over a word leaves seven, and a value with such a chunk is to be written at a
//! machine's place. The pieces lie at multiples of their size from the start of the value, so the machine's own words are found in them.
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::AB;
use vstd::prelude::*;

verus! {

/// `ds` are the bytes of `cs`.
pub open spec fn same_bytes(n0: Seq<Node>, cs: Seq<Ck>, n1: Seq<Node>, ds: Seq<Ck>) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, n0, q, cs, bs) ==> cks_ok(v, n1, q, ds, bs)
}

/// Where the first number of such a size begins, and how many bytes of it make the next piece. `b` as in `cut_up`.
fn first(cs: &Vec<Ck>, b: usize) -> (r: Option<(usize, usize)>)
    requires b < 8,
    ensures r matches Some((o, k)) ==> 0 < k <= 4,
{
    let (mut i, mut o): (usize, usize) = (0, 0);
    while i < cs.len()
        invariant b < 8, o <= usize::MAX - 8,
        decreases cs@.len() - i,
    {
        let c = cs[i];
        if c.n > usize::MAX - 8 - o { return None; }
        if matches!(c.k, CK::Int(_)) && (c.n == 3 || c.n == 5 || c.n == 6 || c.n == 7) {
            let e = b + o;
            return Some((o, if e % 2 == 1 { 1 } else if e % 4 == 2 || c.n == 3 { 2 } else { 4 }));
        }
        o += c.n;
        i += 1;
    }
    None
}

/// **The chunks with none of a size that no write has**, as far as `fuel` goes. `b`: the value's byte that they begin at, up to a multiple of 8.
fn cut_up(a: &mut Arena, cs: &Vec<Ck>, b: usize, fuel: usize) -> (r: Vec<Ck>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), b < 8,
    ensures final(a).wf(), ext(*old(a), *final(a)), cks_in(final(a).ns@, r@), same_bytes(old(a).ns@, cs@, final(a).ns@, r@),
    decreases fuel,
{
    hide(cks_ok);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if fuel == 0 { return crate::ef_rv::copied(cs); }
    let (o, n) = match first(cs, b) { Some(z) => z, None => return crate::ef_rv::copied(cs) };
    if o > usize::MAX - 8 { return crate::ef_rv::copied(cs); }
    let k = o + n;
    match split(a, cs, 0, k) {
        None => { proof { lemma_all_ext(a0, *a, cs@); } crate::ef_rv::copied(cs) },
        Some((mut x, y)) => {
            let ghost (a1, l) = (*a, x@);
            let mut z = cut_up(a, &y, (b + k % 8) % 8, fuel - 1);
            let ghost d = z@;
            x.append(&mut z);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_all_ext(a1, *a, l);
                assert(cs@.skip(0) =~= cs@ && x@ =~= l + d);
                assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) implies cks_ok(v, a.ns@, q, x@, bs) by {
                    assert(cks_ok(v, a.ns@, q, l, bs.take(k as int)) && cks_ok(v, a.ns@, q, d, bs.skip(k as int)));
                    lemma_cks_cat(v, a.ns@, q, l, d, bs, k as int);
                }
                assert forall|i: int| 0 <= i < x@.len() implies ck_in(a.ns@, #[trigger] x@[i]) by { if i < l.len() { assert(x@[i] == l[i]); } else { assert(x@[i] == d[i - l.len()]); } }
            }
            x
        },
    }
}

/// `cut_up` from the start of a value.
pub fn whole(a: &mut Arena, cs: &Vec<Ck>) -> (r: Vec<Ck>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), cks_in(final(a).ns@, r@), same_bytes(old(a).ns@, cs@, final(a).ns@, r@),
{
    cut_up(a, cs, 0, 64)
}

} // verus!
