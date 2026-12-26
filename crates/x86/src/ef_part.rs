//! **A number read from a part of a word** (docs/x86/bytes.md §2). A private object may hold a word that could be a pointer, `CK::Word`, and no part of such a word is a chunk. A read at a type
//! that holds no pointer needs none: it leaves a number of each byte that it reads, which is the machine's byte there. So MIR reads the bytes of an array that it was given eight at a time.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::ef_state::Ob;
#[cfg(verus_keep_ghost)]
use crate::ef_state::obs_ok;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, ptr_rep};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, EEnv, Pl, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, has_prov};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_kept::{read1, thm_get};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_noptr::{no_prov, noptr, thm_noptr};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use vstd::prelude::*;

verus! {

/// The byte `b` is `x`, or part of a pointer whose number there, if it has one, is.
pub open spec fn byte_is(b: AB, h: Option<u8>, x: u8) -> bool { match b { AB::Un => true, AB::By(v, None) => v == x, AB::By(_, Some(_)) => h matches Some(y) ==> y == x } }

/// Bytes `o .. o + n` of `bs` are those of the term `t`.
pub open spec fn bytes_are(ns: Seq<Node>, q: Rho, bs: Seq<AB>, g: Told, z: int, o: int, n: int, t: usize) -> bool {
    o + n <= bs.len() && forall|i: int| 0 <= i < n ==> byte_is(#[trigger] bs[o + i], (g.f)(z + o + i), byte_of(val(ns, q, t), i))
}

pub open spec fn part_of(n0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, o: int, n: int, t: usize) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>, g: Told, z: int| #![trigger cks_ok(v, n0, q, cs, bs), tells(n0, q, cs, g, z)] cks_ok(v, n0, q, cs, bs) && tells(n0, q, cs, g, z) ==> bytes_are(ns, q, bs, g, z, o, n, t)
}

proof fn lemma_first(v: Vw, n0: Seq<Node>, ns: Seq<Node>, q: Rho, c: Ck, w: usize, bs: Seq<AB>, g: Told, z: int, o: int, n: int, t: usize)
    requires c.k == CK::Word(w), bs.len() >= 8, ck_ok(v, n0, q, c, bs.take(8)), word_told(n0, q, c, g, z), 0 <= o, 0 < n, o + n <= 8, val(ns, q, t) == op_val(Op::Shr, val(n0, q, w), (8 * o) as u64),
    ensures bytes_are(ns, q, bs, g, z, o, n, t),
{
    hide(ptr_rep);
    hide(val);
    hide(op_val);
    let x = val(n0, q, w);
    let b = bs.take(8);
    let rd = |i: int| byte_of(x, i);
    assert forall|i: int| 0 <= i < n implies byte_is(#[trigger] bs[o + i], (g.f)(z + o + i), byte_of(val(ns, q, t), i)) by {
        assert(byte_rep(v.kn, v.mem, v.l, b, 0, o + i, rd));
        assert(b[o + i] == bs[o + i]);
        lemma_byte_down(x, o, i);
        assert((g.f)(z + (o + i)) matches Some(y) ==> y == byte_of(x, o + i));
        assert(i + o == o + i);
    }
}

/// The `n` bytes at `o` of the chunks from `from` on, if they lie in one word.
pub fn word_part(a: &mut Arena, cs: &Vec<Ck>, from: usize, o: usize, n: usize) -> (r: Option<usize>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), from <= cs@.len(), n > 0,
    ensures final(a).wf(), ext(*old(a), *final(a)), r is None ==> *final(a) == *old(a), r matches Some(t) ==> final(a).has(t) && n <= 8 && part_of(old(a).ns@, final(a).ns@, cs@.skip(from as int), o as int, n as int, t),
    decreases cs@.len() - from,
{
    let ghost a0 = *a;
    let ghost cf = cs@.skip(from as int);
    proof { lemma_ext(a0, a0); }
    if from >= cs.len() { return None; }
    let c = cs[from];
    proof { assert(cf[0] == c && cf.drop_first() =~= cs@.skip(from + 1)); assert(ck_in(a0.ns@, c)); }
    if c.n <= o {
        let t = word_part(a, cs, from + 1, o - c.n, n)?;
        proof {
            assert forall|v: Vw, q: Rho, bs: Seq<AB>, g: Told, z: int| #![trigger cks_ok(v, a0.ns@, q, cf, bs), tells(a0.ns@, q, cf, g, z)] cks_ok(v, a0.ns@, q, cf, bs) && tells(a0.ns@, q, cf, g, z)
                implies bytes_are(a.ns@, q, bs, g, z, o as int, n as int, t) by {
                let k = c.n as int;
                let d = bs.skip(k);
                assert(cks_ok(v, a0.ns@, q, cf.drop_first(), d) && tells(a0.ns@, q, cf.drop_first(), g, z + k));
                assert(bytes_are(a.ns@, q, d, g, z + k, o - k, n as int, t));
                assert forall|i: int| 0 <= i < n implies byte_is(#[trigger] bs[o + i], (g.f)(z + o + i), byte_of(val(a.ns@, q, t), i)) by {
                    assert(d[o - k + i] == bs[o + i]);
                    assert(z + k + (o - k) + i == z + o + i);
                }
            }
        }
        return Some(t);
    }
    let w = match c.k { CK::Word(w) => w, _ => return None };
    if c.n != 8 || n > 8 - o { return None; }
    let t = bin_c(a, Op::Shr, w, 8 * o as u64, 8);
    proof {
        lemma_ext(a0, *a);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>, g: Told, z: int| #![trigger cks_ok(v, a0.ns@, q, cf, bs), tells(a0.ns@, q, cf, g, z)] cks_ok(v, a0.ns@, q, cf, bs) && tells(a0.ns@, q, cf, g, z)
            implies bytes_are(a.ns@, q, bs, g, z, o as int, n as int, t) by { lemma_first(v, a0.ns@, a.ns@, q, c, w, bs, g, z, o as int, n as int, t); }
    }
    Some(t)
}

/// The same at `off` (a term that must be a constant) of private object `ob`.
pub fn part_own(a: &mut Arena, obs: &Vec<Ob>, ob: usize, off: usize, n: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(off), ob < obs@.len(), n > 0, forall|i: int| 0 <= i < obs@.len() ==> cks_in(old(a).ns@, (#[trigger] obs@[i]).cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), r is None ==> *final(a) == *old(a),
        r matches Some(t) ==> final(a).has(t) && n <= 8 && forall|q: Rho| part_of(old(a).ns@, final(a).ns@, obs@[ob as int].cs@, #[trigger] val(old(a).ns@, q, off) as int, n as int, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let c = as_const(a, off)?;
    let o = c as usize;
    if o as u64 != c { return None; }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, off) == c by { reveal_with_fuel(val, 1); } assert(obs@[ob as int].cs@.skip(0) =~= obs@[ob as int].cs@); }
    word_part(a, &obs[ob].cs, 0, o, n)
}

/// The read is of these bytes, and the type holds no pointer.
pub proof fn lemma_part_own(v: Vw, q: Rho, m: MirCrate, e: EEnv, p: Pl, n0: Seq<Node>, ns: Seq<Node>, obs: Seq<Ob>, ob: usize, off: usize, g: nat, n: usize, t: usize)
    requires
        pk_ok(v, n0, q, PK::Own { ob, off }, p.p), obs_ok(v, n0, q, obs), get(m, e, v.mem, p) is Ok, ob < obs.len(), obs[ob as int].live, noptr(m, p.ty, g), n <= 8,
        e.num matches Some(f) && crate::ef_own::shows_own(f, v.mem, p.p, n0, q, obs[ob as int].cs@, v.mem.objs[v.ob[ob as int] as int].bytes, val(n0, q, off) as nat),
        szal(m, p.ty) matches Some((z, _)) && z == n && n > 0, part_of(n0, ns, obs[ob as int].cs@, val(n0, q, off) as int, n as int, t),
    ensures cks_ok(v, ns, q, seq![Ck { n, k: CK::Int(t) }], get(m, e, v.mem, p)->Ok_0.bs),
{
    hide(tells);
    hide(noptr);
    hide(get);
    hide(szal);
    hide(val);
    let (_, al) = szal(m, p.ty)->Some_0;
    let bs = load(e.strict, v.mem, p.p, n as nat, al)->Ok_0;
    let (y, h, d) = (get(m, e, v.mem, p)->Ok_0.bs, (e.num->Some_0)(v.mem, p.p), val(n0, q, off) as int);
    thm_get(m, e, v.mem, p);
    thm_noptr(m, e, v.mem, p, g);
    let b = v.mem.objs[v.ob[ob as int] as int].bytes;
    let g0 = mask(b, h, d as nat, seq![]);
    assert(cks_ok(v, n0, q, obs[ob as int].cs@, b) && tells(n0, q, obs[ob as int].cs@, g0, 0));
    assert(bytes_are(ns, q, b, g0, 0, d, n as int, t));
    let w = val(ns, q, t);
    assert forall|i: int| 0 <= i < y.len() implies #[trigger] y[i] is Un || y[i] == AB::By(byte_of(w, i), None) by {
        assert(read1(bs[i], h[i], y[i]));
        assert(!has_prov(y[i]));
        assert(bs[i] == b[d + i]);
        assert(byte_is(b[d + i], (g0.f)(0 + d + i), byte_of(w, i)));
    }
    let r = seq![Ck { n, k: CK::Int(t) }];
    assert(y.take(n as int) =~= y);
    assert(r.drop_first() =~= seq![] && y.skip(n as int).len() == 0);
    assert(ck_ok(v, ns, q, r[0], y));
    assert(cks_ok(v, ns, q, r.drop_first(), y.skip(n as int)));
}

} // verus!
