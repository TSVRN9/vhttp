//! **An element of a table that MIR has to itself, at an index** (docs/x86/calls.md §4). MIR copies a constant array into a local and reads it at a counter; the machine reads the constant.
//! Where the chunks of the local are loads from consecutive addresses (`ef_tabled` writes them so), what lies `off` bytes into it is a load too, whatever `off` is.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::ef_state::Ob;
#[cfg(verus_keep_ghost)]
use crate::ef_state::obs_ok;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
use crate::tv_ret::x_off;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::n_ok;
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

/// Chunk `c` is what memory has `o` bytes after `b`.
pub open spec fn loaded_at(ns: Seq<Node>, c: Ck, b: usize, o: int) -> bool {
    c.k matches CK::Int(t) && t < ns.len() && (ns[t as int] matches Node::Load(n, x) && n == c.n && n_ok(n) && x < t && forall|q: Rho| #[trigger] val(ns, q, x) == wrap(val(ns, q, b) + o))
}

/// The chunks are memory from `o` bytes after `b` on.
pub open spec fn row(ns: Seq<Node>, cs: Seq<Ck>, b: usize, o: int) -> bool
    decreases cs.len(),
{
    cs.len() == 0 || loaded_at(ns, cs[0], b, o) && row(ns, cs.drop_first(), b, o + cs[0].n)
}

pub open spec fn byte_as(b: AB, x: u8) -> bool { b is Un || b == AB::By(x, None) }

proof fn lemma_row(ns: Seq<Node>, v: Vw, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, b: usize, o: int, j: int)
    requires row(ns, cs, b, o), cks_ok(v, ns, q, cs, bs), 0 <= j < bs.len(),
    ensures byte_as(bs[j], q.mem[wrap(val(ns, q, b) + o + j)]),
    decreases cs.len(),
{
    let c = cs[0];
    let n = c.n as int;
    let w = c.k->Int_0;
    let x = ns[w as int]->Load_1;
    if j < n {
        let y = val(ns, q, x);
        assert(bs.take(n)[j] == bs[j]);
        crate::tv_wrote::lemma_le_byte(q.mem, y, n as nat, j);
        assert(val(ns, q, w) == le_bytes(q.mem, y, n as nat) as u64);
        assert(wrap(y + j) == wrap(val(ns, q, b) + o + j)) by { vstd::arithmetic::div_mod::lemma_add_mod_noop_right(j, val(ns, q, b) + o, 0x1_0000_0000_0000_0000); }
    } else {
        assert(bs.skip(n)[j - n] == bs[j]);
        lemma_row(ns, v, q, cs.drop_first(), bs.skip(n), b, o + n, j - n);
    }
}

fn row_x(a: &Arena, cs: &Vec<Ck>, from: usize, b: usize, o: u64) -> (r: bool)
    requires a.wf(), a.has(b), cks_in(a.ns@, cs@), from <= cs@.len(),
    ensures r ==> row(a.ns@, cs@.skip(from as int), b, o as int),
    decreases cs@.len() - from,
{
    let ghost cf = cs@.skip(from as int);
    if from == cs.len() { return true; }
    let c = cs[from];
    proof { assert(cf[0] == c && cf.drop_first() =~= cs@.skip(from + 1)); assert(ck_in(a.ns@, c)); }
    let t = match c.k { CK::Int(t) => t, _ => return false };
    let (n, x) = match a.ns[t] { Node::Load(n, x) => (n, x), _ => return false };
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if n as usize != c.n || !(n == 1 || n == 2 || n == 4 || n == 8) || o > u64::MAX - 8 { return false; }
    match x_off(a, x, b) { Some(d) => if d != o { return false; }, None => return false }
    row_x(a, cs, from + 1, b, o + n as u64)
}

/// Of the `n` bytes that the term `off` says where they begin, those that the chunks have are those of the number `t`.
pub open spec fn looks(n0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, off: usize, n: int, t: usize) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>, i: int| #![trigger cks_ok(v, n0, q, cs, bs), byte_of(val(ns, q, t), i)] cks_ok(v, n0, q, cs, bs) && 0 <= i < n && val(n0, q, off) + i < bs.len()
        ==> byte_as(bs[val(n0, q, off) + i], byte_of(val(ns, q, t), i))
}

/// `n` bytes at the term `off` of private object `ob`.
pub fn look_own(a: &mut Arena, obs: &Vec<Ob>, ob: usize, off: usize, n: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(off), ob < obs@.len(), forall|i: int| 0 <= i < obs@.len() ==> cks_in(old(a).ns@, (#[trigger] obs@[i]).cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r is None ==> *final(a) == *old(a), r matches Some(t) ==> final(a).has(t) && n <= 8 && looks(old(a).ns@, final(a).ns@, obs@[ob as int].cs@, off, n as int, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let cs = &obs[ob].cs;
    if as_const(a, off).is_some() || cs.len() == 0 || !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    proof { assert(ck_in(a.ns@, cs@[0])); }
    let b = match cs[0].k { CK::Int(t) => match a.ns[t] { Node::Load(_, x) => { proof { assert(node_ok(a.ns@[t as int], t as int)); } x }, _ => return None }, _ => return None };
    if !row_x(a, cs, 0, b, 0) { return None; }
    let p = bin(a, Op::Add, b, off, 8);
    let ghost a1 = *a;
    let t = intern(a, Node::Load(n as u8, p));
    proof {
        lemma_ext(a0, a1);
        lemma_ext(a0, *a);
        assert(cs@.skip(0) =~= cs@);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>, i: int| #![trigger cks_ok(v, a0.ns@, q, cs@, bs), byte_of(val(a.ns@, q, t), i)] cks_ok(v, a0.ns@, q, cs@, bs) && 0 <= i < n && val(a0.ns@, q, off) + i < bs.len()
            implies byte_as(bs[val(a0.ns@, q, off) + i], byte_of(val(a.ns@, q, t), i)) by {
            let (x, d) = (val(a0.ns@, q, b), val(a0.ns@, q, off));
            lemma_row(a0.ns@, v, q, cs@, bs, b, 0, d + i);
            lemma_ext_val(a1, *a, q, p);
            let y = val(a.ns@, q, p);
            assert(y == wrap(x + d));
            crate::tv_wrote::lemma_le_byte(q.mem, y, n as nat, i);
            assert(val(a.ns@, q, t) == le_bytes(q.mem, y, n as nat) as u64);
            assert(wrap(y + i) == wrap(x + 0 + (d + i))) by { vstd::arithmetic::div_mod::lemma_add_mod_noop_right(i, x + d, 0x1_0000_0000_0000_0000); }
        }
    }
    Some(t)
}

/// The read is of these bytes, and the type holds no pointer.
pub proof fn lemma_look_own(v: Vw, q: Rho, m: MirCrate, e: EEnv, p: Pl, n0: Seq<Node>, ns: Seq<Node>, obs: Seq<Ob>, ob: usize, off: usize, g: nat, n: usize, t: usize)
    requires
        pk_ok(v, n0, q, PK::Own { ob, off }, p.p), obs_ok(v, n0, q, obs), get(m, e, v.mem, p) is Ok, ob < obs.len(), obs[ob as int].live, noptr(m, p.ty, g), n <= 8, e.num is Some,
        szal(m, p.ty) matches Some((z, _)) && z == n && n > 0, looks(n0, ns, obs[ob as int].cs@, off, n as int, t),
    ensures cks_ok(v, ns, q, seq![Ck { n, k: CK::Int(t) }], get(m, e, v.mem, p)->Ok_0.bs),
{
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
    assert(cks_ok(v, n0, q, obs[ob as int].cs@, b));
    let w = val(ns, q, t);
    assert forall|i: int| 0 <= i < y.len() implies #[trigger] y[i] is Un || y[i] == AB::By(byte_of(w, i), None) by {
        assert(read1(bs[i], h[i], y[i]));
        assert(!has_prov(y[i]));
        assert(bs[i] == b[d + i]);
        assert(byte_as(b[d + i], byte_of(w, i)));
    }
    let r = seq![Ck { n, k: CK::Int(t) }];
    assert(y.take(n as int) =~= y);
    assert(r.drop_first() =~= seq![] && y.skip(n as int).len() == 0);
    assert(ck_ok(v, ns, q, r[0], y));
    assert(cks_ok(v, ns, q, r.drop_first(), y.skip(n as int)));
}

} // verus!
