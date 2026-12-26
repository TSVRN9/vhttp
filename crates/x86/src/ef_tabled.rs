//! **A table of constants, as what the image has** (docs/x86/calls.md §4). MIR has its own copy of a constant array and is about to read it at an index that is no number. The machine reads the
//! constant in the file. So the chunks of the copy become the loads that give them, at the address the machine has: the file says that each load is the number the chunk was
//! (`ef_lookup` reads such a row). The same for an array whose words the facts name in memory, as one in the machine's frame.
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_go::goal;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_led::*;
use crate::ef_led::Wk;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap, MState};
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{lemma_rom, rom_at, rom_rg, segs_apart};
use crate::tv_rom::rom_x;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::mir::{BasicBlock, Operand, Place, ProjectionElem, Rvalue, StatementKind};
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{Mem, AB, PV};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
use vstd::prelude::*;

verus! {

/// Numbers are the same numbers.
pub open spec fn same_nums(n0: Seq<Node>, n1: Seq<Node>, q: Rho, cs: Seq<Ck>, ds: Seq<Ck>) -> bool {
    cs.len() == ds.len() && forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).k is Int && ds[i].k is Int && ds[i].n == cs[i].n && val(n0, q, cs[i].k->Int_0) == val(n1, q, ds[i].k->Int_0)
}

pub open spec fn as_file(img: Image, q: Rho) -> bool { q.vars.len() >= V_CUT && q.vars[0] == 0 && exists|s: MState| #[trigger] loaded(img, 0, s) && s.mem == q.mem }

/// What the image and the facts make the same numbers.
pub open spec fn renamed(img: Image, ns: Seq<Node>, fs: Seq<Fact>, cs: Seq<Ck>, ds: Seq<Ck>) -> bool { forall|q: Rho| #[trigger] as_file(img, q) && facts_ok(ns, q, fs) ==> same_nums(ns, ns, q, cs, ds) }

/// `st1` has other terms for the numbers in one private object, which the image and the facts make the same.
#[verifier::opaque]
pub open spec fn restated(img: Image, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, st1: SSt) -> bool {
    &&& st1.frs == st.frs && st1.log == st.log && st1.mark == st.mark && st1.obs@.len() == st.obs@.len()
    &&& forall|i: int| 0 <= i < st.obs@.len() ==> {
        let (o, u) = (#[trigger] st.obs@[i], st1.obs@[i]);
        u.live == o.live && u.al == o.al && u.pos == o.pos && (u.cs@ == o.cs@ || renamed(img, ns, fs, o.cs@, u.cs@))
    }
}

proof fn lemma_nums(v: Vw, n0: Seq<Node>, n1: Seq<Node>, q: Rho, cs: Seq<Ck>, ds: Seq<Ck>, bs: Seq<AB>)
    requires same_nums(n0, n1, q, cs, ds), cks_ok(v, n0, q, cs, bs),
    ensures cks_ok(v, n1, q, ds, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(cs[0].k is Int && ds[0].k is Int && ds[0].n == cs[0].n);
        assert forall|i: int| 0 <= i < cs.drop_first().len() implies (#[trigger] cs.drop_first()[i]).k is Int && ds.drop_first()[i].k is Int && ds.drop_first()[i].n == cs.drop_first()[i].n
            && val(n0, q, cs.drop_first()[i].k->Int_0) == val(n1, q, ds.drop_first()[i].k->Int_0) by { assert(cs[i + 1].k is Int); }
        lemma_nums(v, n0, n1, q, cs.drop_first(), ds.drop_first(), bs.skip(cs[0].n as int));
    }
}

/// Of a number nothing is asked where its bytes come from.
proof fn lemma_nums_tell(ns: Seq<Node>, q: Rho, ds: Seq<Ck>, g: Told, o: int)
    requires forall|i: int| 0 <= i < ds.len() ==> (#[trigger] ds[i]).k is Int,
    ensures tells(ns, q, ds, g, o),
    decreases ds.len(),
{
    if ds.len() > 0 {
        assert(ds[0].k is Int);
        assert forall|i: int| 0 <= i < ds.drop_first().len() implies (#[trigger] ds.drop_first()[i]).k is Int by { assert(ds[i + 1].k is Int); }
        lemma_nums_tell(ns, q, ds.drop_first(), g, o + ds[0].n);
    }
}

proof fn lemma_own_restated(img: Image, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, st1: SSt, v: Vw, nu: Map<(Mem, PV), Seq<u8>>, q: Rho)
    requires restated(img, ns, fs, st, st1), as_file(img, q), facts_ok(ns, q, fs), told_own(v, nu, ns, q, st.obs@),
    ensures told_own(v, nu, ns, q, st1.obs@),
{
    hide(as_file);
    reveal(restated);
    reveal(told_own);
    let (o0, o1) = (st.obs@, st1.obs@);
    assert(spots_of(q, o1) =~= spots_of(q, o0)) by { assert forall|i: int| 0 <= i < o0.len() implies (#[trigger] o1[i]).pos == o0[i].pos by { assert(o0[i].pos == o0[i].pos); } }
    assert forall|p: PV, i: int| #![trigger nu.contains_key((v.mem, p)), v.ob[i]] nu.contains_key((v.mem, p)) && 0 <= i < o1.len() && o1[i].live
        implies (ctmir::sem_eff::target(v.mem, p, 0) matches Some((id, d)) ==> (id == v.ob[i] ==> tells(ns, q, o1[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q, o1)), 0))) by {
        assert(o0[i].live == o1[i].live);
        if o1[i].cs@ != o0[i].cs@ {
            assert(same_nums(ns, ns, q, o0[i].cs@, o1[i].cs@));
            assert forall|j: int| 0 <= j < o1[i].cs@.len() implies (#[trigger] o1[i].cs@[j]).k is Int by { assert(o0[i].cs@[j].k is Int); }
            if let Some((id, d)) = ctmir::sem_eff::target(v.mem, p, 0) { lemma_nums_tell(ns, q, o1[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q, o1)), 0); }
        }
    }
}

proof fn lemma_st_restated(img: Image, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, st1: SSt, b: Bk, v: Vw, p: Pt)
    requires restated(img, ns, fs, st, st1), as_file(img, b.q), facts_ok(ns, b.q, fs), mir_ok(ns, st, b, v, p),
    ensures mir_ok(ns, st1, b, v, p),
{
    hide(as_file);
    lemma_own_restated(img, ns, fs, st, st1, v, p.ch.nu, b.q);
    reveal(restated);
    assert(st_ok(cx_of(b, v), ns, b.q, st1, p.c)) by {
        assert(obs_ok(v, ns, b.q, st1.obs@)) by {
            assert forall|i: int| 0 <= i < st1.obs@.len() implies private(v.mem, v.l, #[trigger] v.ob[i]) && (st1.obs@[i].live ==> v.mem.objs[v.ob[i] as int].live) && v.mem.objs[v.ob[i] as int].align == st1.obs@[i].al
                && (st1.obs@[i].live ==> cks_ok(v, ns, b.q, st1.obs@[i].cs@, v.mem.objs[v.ob[i] as int].bytes)) by {
                let (o, u) = (st.obs@[i], st1.obs@[i]);
                assert(u.live == o.live && u.al == o.al);
                if u.live && u.cs@ != o.cs@ { lemma_nums(v, ns, ns, b.q, o.cs@, u.cs@, v.mem.objs[v.ob[i] as int].bytes); }
            }
            assert forall|i: int| 0 <= i < st1.obs@.len() implies lies(sp0(b.q), v.mem.objs[#[trigger] v.ob[i] as int], st1.obs@[i].pos) by { assert(st1.obs@[i].pos == st.obs@[i].pos); }
        }
    }
}

/// **A node may be walked with them.**
pub proof fn thm_led_tabled(z: Wk, f: nat, a1: Arena, fs: Seq<Fact>, m: MS, st: SSt, st1: SSt, h: Went)
    requires led(z, f, a1.ns@, fs, m, st1, h), restated(*z.img, a1.ns@, fs, st, st1),
    ensures led(z, f, a1.ns@, fs, m, st, h),
{
    reveal(led);
    let ns = a1.ns@;
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, fs, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        assert(seg(w, inv, hy, g, ns, fs, m, st1, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, fs) && hy(b) implies goal(w, inv, p, h) by {
            assert(footing(tab(z.t), we, f, b)) by { reveal(begun); }
            assert(pin(b.q, b.lay, b.s0)) by { reveal(pinned); }
            assert(loaded(*z.img, 0, b.s0) && b.s0.mem == b.q.mem);
            assert(as_file(*z.img, b.q));
            lemma_st_restated(*z.img, ns, fs, st, st1, b, v, p);
        }
    }
}

/// The number at offset `c` of the file, as a load there, if it is `v`.
fn load_of(img: &Image, a: &mut Arena, c: u64, n: usize, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t), segs_apart(*img),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(x) ==> final(a).has(x) && forall|q: Rho| #[trigger] as_file(*img, q) ==> val(final(a).ns@, q, x) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    let v = as_const(a, t)?;
    let n = n as u8;
    let g = rom_x(img, c, n)?;
    let u = match g.len { RLen::Rom { v, .. } => v, _ => return None };
    if u != v || n < 8 && v >> (8 * n as u64) != 0 { return None; }
    let b = intern(a, Node::Var(V_BASE));
    let p = bin_c(a, Op::Add, b, c, 8);
    let ghost a1 = *a;
    let x = intern(a, Node::Load(n, p));
    proof {
        lemma_ext(a0, *a);
        let (v0, rel) = choose|v0: u64, rel: bool| g == #[trigger] rom_rg(*img, c, n, v0, rel) && rom_at(*img, c, n, v0, rel);
        assert(v0 == v);
        lemma_node_const(a0, t, v);
        assert forall|q: Rho| #[trigger] as_file(*img, q) implies val(a.ns@, q, x) == val(a0.ns@, q, t) by {
            let s = choose|s: MState| #[trigger] loaded(*img, 0, s) && s.mem == q.mem;
            let lay = crate::abi::Layout { base: 0, ..arbitrary() };
            lemma_rom(*img, c, n, v, rel, lay, s);
            assert(rom_ok(c, v, rel, n, lay, s));
            lemma_ext_val(a1, *a, q, p);
            assert(wrap(0 + c) == c && wrap(0 + v) == v) by { crate::tv_step_rg::lemma_wrap_id(c); crate::tv_step_rg::lemma_wrap_id(v); }
            assert(val(a1.ns@, q, p) == c);
            if n == 1 { assert(v >> 8u64 == 0 ==> v < 0x100) by (bit_vector); } else if n == 2 { assert(v >> 16u64 == 0 ==> v < 0x1_0000) by (bit_vector); } else if n == 4 { assert(v >> 32u64 == 0 ==> v < 0x1_0000_0000) by (bit_vector); }
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n));
            assert(val(a.ns@, q, x) == le_bytes(q.mem, c, n as nat));
        }
    }
    Some(x)
}

/// The chunks `cs`, all numbers, as loads from offset `c` of the file on.
fn row_at(img: &Image, a: &mut Arena, cs: &Vec<Ck>, c: u64) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), segs_apart(*img),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(ds) ==> cks_in(final(a).ns@, ds@) && forall|q: Rho| #[trigger] as_file(*img, q) ==> same_nums(final(a).ns@, final(a).ns@, q, cs@, ds@),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut ds: Vec<Ck> = Vec::new();
    let mut k: usize = 0;
    let mut o = c;
    while k < cs.len()
        invariant
            a0 == *old(a), a0.wf(), a.wf(), ext(a0, *a), cks_in(a0.ns@, cs@), segs_apart(*img), k <= cs@.len(), ds@.len() == k, cks_in(a.ns@, ds@),
            forall|q: Rho, i: int| #[trigger] as_file(*img, q) && 0 <= i < k ==> (#[trigger] cs@[i]).k is Int && ds@[i].k is Int && ds@[i].n == cs@[i].n && val(a0.ns@, q, cs@[i].k->Int_0) == val(a.ns@, q, ds@[i].k->Int_0),
        decreases cs@.len() - k,
    {
        let ghost a1 = *a;
        let e = cs[k];
        proof { assert(ck_in(a0.ns@, e)); }
        let t = match e.k { CK::Int(t) => t, _ => return None };
        let x = match load_of(img, a, o, e.n, t) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        if e.n as u64 > u64::MAX - o { proof { lemma_ext_trans(a0, a1, *a); } return None; }
        o = o + e.n as u64;
        let ghost d0 = ds@;
        ds.push(Ck { n: e.n, k: CK::Int(x) });
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|i: int| 0 <= i < ds@.len() implies ck_in(a.ns@, #[trigger] ds@[i]) by { if i < k { assert(ck_in(a1.ns@, d0[i])); } }
            assert forall|q: Rho, i: int| #[trigger] as_file(*img, q) && 0 <= i < k + 1 implies (#[trigger] cs@[i]).k is Int && ds@[i].k is Int && ds@[i].n == cs@[i].n && val(a0.ns@, q, cs@[i].k->Int_0) == val(a.ns@, q, ds@[i].k->Int_0) by {
                if i < k { assert(ds@[i] == d0[i] && ck_in(a1.ns@, d0[i])); lemma_ext_val(a1, *a, q, d0[i].k->Int_0); } else { lemma_ext_val(a0, a1, q, t); }
            }
        }
        k += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] as_file(*img, q) implies same_nums(a.ns@, a.ns@, q, cs@, ds@) by {
            assert forall|i: int| 0 <= i < cs@.len() implies (#[trigger] cs@[i]).k is Int && ds@[i].k is Int && ds@[i].n == cs@[i].n && val(a.ns@, q, cs@[i].k->Int_0) == val(a.ns@, q, ds@[i].k->Int_0) by {
                assert(ck_in(a0.ns@, cs@[i]));
                lemma_ext_val(a0, *a, q, cs@[i].k->Int_0);
            }
        }
    }
    Some(ds)
}

/// The index and the array of a place `x[i]`.
fn indexes(p: &Place) -> (r: Option<(usize, usize)>) {
    if p.projection.len() != 1 { return None; }
    match &p.projection[0] { ProjectionElem::Index(i) => Some((p.local, *i)), _ => None }
}

/// Where the block reads a local at an index.
fn asked(k: &BasicBlock) -> (r: Option<(usize, usize)>) {
    let mut i: usize = 0;
    while i < k.statements.len()
        decreases k.statements.len() - i,
    {
        if let StatementKind::Assign(_, Rvalue::Use(Operand::Copy(p), _)) = &k.statements[i].kind { let r = indexes(p); if r.is_some() { return r; } }
        i += 1;
    }
    None
}

/// Of a fact `load ^ t == 0`: where the load is, and how many bytes it has.
fn name_of(a: &Arena, f: &Fact, t: usize) -> (r: Option<(usize, u8, usize)>)
    requires a.wf(), a.has(f.t), a.has(t),
    ensures r matches Some((x, n, l)) ==> a.has(x) && a.has(l) && a.ns@[l as int] == Node::Load(n, x) && forall|q: Rho| #[trigger] val(a.ns@, q, f.t) == f.v ==> val(a.ns@, q, l) == val(a.ns@, q, t),
{
    if f.v != 0 { return None; }
    if let Node::Bin(Op::Xor, l, u) = a.ns[f.t] {
        proof { lemma_node_bin(*a, f.t, Op::Xor, l, u); }
        if u != t { return None; }
        if let Node::Load(n, x) = a.ns[l] {
            proof {
                assert(node_ok(a.ns@[l as int], l as int));
                assert forall|q: Rho| #[trigger] val(a.ns@, q, f.t) == f.v implies val(a.ns@, q, l) == val(a.ns@, q, t) by {
                    let (g, h) = (val(a.ns@, q, l), val(a.ns@, q, t));
                    assert(g ^ h == 0u64 ==> g == h) by (bit_vector);
                }
            }
            return Some((x, n, l));
        }
    }
    None
}

/// The chunks `cs`, all numbers, as the loads that the facts say they are, from `b` on.
fn row_named(a: &Arena, fs: &Vec<Fact>, cs: &Vec<Ck>, b: usize) -> (r: Option<Vec<Ck>>)
    requires a.wf(), cks_in(a.ns@, cs@), facts_in(a.ns@, fs@), a.has(b),
    ensures r matches Some(ds) ==> cks_in(a.ns@, ds@) && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> same_nums(a.ns@, a.ns@, q, cs@, ds@),
{
    let mut ds: Vec<Ck> = Vec::new();
    let mut k: usize = 0;
    let mut o: u64 = 0;
    while k < cs.len()
        invariant
            a.wf(), cks_in(a.ns@, cs@), facts_in(a.ns@, fs@), a.has(b), k <= cs@.len(), ds@.len() == k, cks_in(a.ns@, ds@),
            forall|q: Rho, i: int| #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= i < k ==> (#[trigger] cs@[i]).k is Int && ds@[i].k is Int && ds@[i].n == cs@[i].n && val(a.ns@, q, cs@[i].k->Int_0) == val(a.ns@, q, ds@[i].k->Int_0),
        decreases cs@.len() - k,
    {
        let e = cs[k];
        proof { assert(ck_in(a.ns@, e)); }
        let t = match e.k { CK::Int(t) => t, _ => return None };
        let mut j: usize = 0;
        let mut l: Option<usize> = None;
        while j < fs.len() && l.is_none()
            invariant a.wf(), a.has(t), a.has(b), facts_in(a.ns@, fs@), j <= fs@.len(), l matches Some(l) ==> a.has(l) && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, l) == val(a.ns@, q, t),
            decreases fs@.len() - j,
        {
            proof { assert(fs@[j as int].t < a.ns@.len()); }
            if let Some((x, n, u)) = name_of(a, &fs[j], t) {
                if n as usize == e.n { if let Some(d) = crate::tv_ret::x_off(a, x, b) { if d == o {
                    l = Some(u);
                    proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, u) == val(a.ns@, q, t) by { assert(val(a.ns@, q, fs@[j as int].t) == fs@[j as int].v); } }
                } } }
            }
            j += 1;
        }
        let l = match l { Some(l) => l, None => return None };
        if e.n as u64 > u64::MAX - o { return None; }
        o = o + e.n as u64;
        let ghost d0 = ds@;
        ds.push(Ck { n: e.n, k: CK::Int(l) });
        proof {
            assert forall|i: int| 0 <= i < ds@.len() implies ck_in(a.ns@, #[trigger] ds@[i]) by { if i < k { assert(ck_in(a.ns@, d0[i])); } }
            assert forall|q: Rho, i: int| #[trigger] facts_ok(a.ns@, q, fs@) && 0 <= i < k + 1 implies (#[trigger] cs@[i]).k is Int && ds@[i].k is Int && ds@[i].n == cs@[i].n && val(a.ns@, q, cs@[i].k->Int_0) == val(a.ns@, q, ds@[i].k->Int_0) by {
                if i < k { assert(ds@[i] == d0[i]); }
            }
        }
        k += 1;
    }
    Some(ds)
}

/// Whether each chunk is a number, two at least; and whether each number is known.
fn nums(a: &Arena, cs: &Vec<Ck>) -> (r: (bool, bool))
    requires a.wf(), cks_in(a.ns@, cs@),
{
    let mut k: usize = 0;
    let mut known = true;
    while k < cs.len()
        invariant a.wf(), cks_in(a.ns@, cs@),
        decreases cs.len() - k,
    {
        proof { assert(ck_in(a.ns@, cs@[k as int])); }
        match cs[k].k { CK::Int(t) => if as_const(a, t).is_none() { known = false; }, _ => return (false, false) }
        k += 1;
    }
    (cs.len() > 1, known)
}

/// The row that the chunks are, in the file at a place that the function's code reads (`gs`), or where the facts have them.
fn row_of(img: &Image, gs: &Vec<Rg>, a: &mut Arena, fs: &Vec<Fact>, cs: &Vec<Ck>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), facts_in(old(a).ns@, fs@), segs_apart(*img),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(ds) ==> cks_in(final(a).ns@, ds@) && renamed(*img, final(a).ns@, fs@, cs@, ds@),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (all, known) = nums(a, cs);
    if !all || cs.len() == 0 { return None; }
    if known {
        let mut k: usize = 0;
        while k < gs.len()
            invariant a0 == *old(a), a0.wf(), a.wf(), ext(a0, *a), cks_in(a0.ns@, cs@), segs_apart(*img),
            decreases gs.len() - k,
        {
            let ghost a1 = *a;
            proof { lemma_cks_in(a0, a1, cs@); }
            if let RLen::Rom { at, .. } = gs[k].len {
                let d = row_at(img, a, cs, at);
                proof { lemma_ext_trans(a0, a1, *a); }
                if d.is_some() { return d; }
            }
            k += 1;
        }
        return None;
    }
    let t = match cs[0].k { CK::Int(t) => t, _ => return None };
    proof { assert(ck_in(a.ns@, cs@[0])); }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a0 == *old(a), *a == a0, a.wf(), ext(a0, *a), cks_in(a.ns@, cs@), facts_in(a.ns@, fs@), a.has(t), k <= fs@.len(),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Some((x, _, _)) = name_of(a, &fs[k], t) { let d = row_named(a, fs, cs, x); if d.is_some() { return d; } }
        k += 1;
    }
    None
}

proof fn lemma_restated(img: Image, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, st1: SSt, ob: usize)
    requires
        ob < st.obs@.len(), st1.frs == st.frs, st1.log == st.log, st1.mark == st.mark, st1.obs@.len() == st.obs@.len(), renamed(img, ns, fs, st.obs@[ob as int].cs@, st1.obs@[ob as int].cs@),
        st1.obs@[ob as int].live == st.obs@[ob as int].live, st1.obs@[ob as int].al == st.obs@[ob as int].al, st1.obs@[ob as int].pos == st.obs@[ob as int].pos,
        forall|i: int| 0 <= i < st.obs@.len() && i != ob ==> st1.obs@[i] == #[trigger] st.obs@[i],
    ensures restated(img, ns, fs, st, st1),
{
    hide(renamed);
    reveal(restated);
}

/// A body that MIR is in reads an array at an index: the machine's table may be that array. If none does the table is the compiler's own, of a `match`, and says something for each index only.
pub fn has_rows(c: &Dump, st: &SSt) -> bool {
    let mut i: usize = 0;
    while i < st.frs.len()
        decreases st.frs.len() - i,
    {
        let f = st.frs[i].inst;
        if f < c.m.insts.len() {
            if let Some(b) = &c.m.insts[f].body {
                let mut j: usize = 0;
                while j < b.blocks.len()
                    decreases b.blocks.len() - j,
                {
                    if asked(&b.blocks[j]).is_some() { return true; }
                    j += 1;
                }
            }
        }
        i += 1;
    }
    false
}

/// The number that MIR's block reads an array at.
pub fn index_of(c: &Dump, st: &SSt, Ghost(ns): Ghost<Seq<Node>>) -> (r: Option<usize>)
    requires st_in(ns, *st),
    ensures r matches Some(t) ==> t < ns.len(),
{
    let (x, i) = match crate::ef_block::here_x(c, st) { Some((_, k)) => match asked(k) { Some(z) => z, None => return None }, None => return None };
    if st.frs.len() == 0 { return None; }
    let f = &st.frs[st.frs.len() - 1];
    if i >= f.locs.len() { return None; }
    if let LK::Priv(y) = f.locs[i] {
        if y < st.obs.len() && st.obs[y].cs.len() == 1 {
            proof { assert(cks_in(ns, st.obs@[y as int].cs@)); assert(ck_in(ns, st.obs@[y as int].cs@[0])); }
            if let CK::Int(t) = st.obs[y].cs[0].k { return Some(t); }
        }
    }
    None
}

/// The state with the array that MIR's block reads at an index as a row of loads.
pub fn tabled(img: &Image, gs: &Vec<Rg>, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: SSt) -> (r: SSt)
    requires old(a).wf(), st_in(old(a).ns@, st), facts_in(old(a).ns@, fs@), segs_apart(*img),
    ensures final(a).wf(), ext(*old(a), *final(a)), st_in(final(a).ns@, r), restated(*img, final(a).ns@, fs@, st, r),
{
    hide(renamed);
    let ghost (a0, s0) = (*a, st);
    proof { lemma_ext(a0, a0); reveal(restated); }
    let (x, i) = match crate::ef_block::here_x(c, &st) { Some((_, k)) => match asked(k) { Some(z) => z, None => return st }, None => return st };
    if st.frs.len() == 0 { return st; }
    let f = &st.frs[st.frs.len() - 1];
    if x >= f.locs.len() || i >= f.locs.len() { return st; }
    let ob = match f.locs[x] { LK::Priv(ob) => ob, _ => return st };
    // an index that is a number needs none of this; one that a comparison has left a single value was none when the machine read there
    if let LK::Priv(y) = f.locs[i] {
        if y < st.obs.len() && st.obs[y].cs.len() == 1 {
            proof { assert(cks_in(a.ns@, st.obs@[y as int].cs@)); assert(ck_in(a.ns@, st.obs@[y as int].cs@[0])); }
            if let CK::Int(t) = st.obs[y].cs[0].k { if known(a, fs, t).is_some() { return st; } }
        }
    }
    if ob >= st.obs.len() || !st.obs[ob].live { return st; }
    proof { assert(cks_in(a.ns@, st.obs@[ob as int].cs@)); }
    let d = row_of(img, gs, a, fs, &st.obs[ob].cs);
    proof { crate::ef_path::lemma_st_in(a0, *a, s0); }
    let ds = match d { Some(ds) => ds, None => return st };
    let mut st = st;
    let o = Ob { cs: ds, live: true, al: st.obs[ob].al, pos: st.obs[ob].pos };
    st.obs.set(ob, o);
    proof {
        assert forall|j: int| 0 <= j < st.obs@.len() implies cks_in(a.ns@, (#[trigger] st.obs@[j]).cs@) by { if j != ob { assert(cks_in(a.ns@, s0.obs@[j].cs@)); } }
        lemma_restated(*img, a.ns@, fs@, s0, st, ob);
    }
    st
}

proof fn lemma_cks_in(a: Arena, b: Arena, cs: Seq<Ck>)
    requires ext(a, b), cks_in(a.ns@, cs),
    ensures cks_in(b.ns@, cs),
{
    assert forall|i: int| 0 <= i < cs.len() implies ck_in(b.ns@, #[trigger] cs[i]) by { assert(ck_in(a.ns@, cs[i])); }
}

} // verus!
