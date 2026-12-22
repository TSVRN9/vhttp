//! What a callee may have written (docs/x86/design.md §8): the bytes of its exclusive regions become fresh variables, eight bytes each, and
//! the caller's state gets a store of them, piece by piece, into its slots or its log. A region of unknown size is refused before
//! (`tv_callee::regions`).
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::mem_run::lemma_le_max;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, wrap, writable};
use crate::tv_area::*;
use crate::tv_callee::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{lemma_mrel_ext, lemma_ms_ext};
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::lemma_rd_mem;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::lemma_view;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_mx::ms_clone;
use crate::tv_ret::x_sub;
#[cfg(verus_keep_ghost)]
use crate::tv_ret::lemma_part;
#[cfg(verus_keep_ghost)]
use crate::tv_same::rv;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::{inside, lemma_wrap_id};
#[cfg(verus_keep_ghost)]
use crate::tv_step_wr::{in_x, lemma_wr_rel};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, pow2};
use vstd::prelude::*;

verus! {

pub open spec fn nw(z: int) -> int { (z + 7) / 8 }

/// The variables from `v` on are the `z` bytes at `p` in `mem`.
pub open spec fn words_are(q: Rho, v: int, p: int, z: int, mem: Map<u64, u8>) -> bool {
    forall|i: int| 0 <= i < z ==> byte_of(rv(q, (v + i / 8) as usize), i % 8) == #[trigger] mem_rd(mem, p)(i)
}

/// The same for the `n` bytes at `j` of a reader.
pub open spec fn part_are(q: Rho, v: int, rd: spec_fn(int) -> u8, j: int, n: u8) -> bool {
    forall|i: int| j <= i < j + n ==> byte_of(rv(q, (v + i / 8) as usize), i % 8) == #[trigger] rd(i)
}

/// The `n` bytes at `j` of the variables from `v` on.
pub fn word_x(a: &mut Arena, v: usize, j: usize, n: u8) -> (t: usize)
    requires old(a).wf(), n_ok(n), j % 8 + n <= 8, v + j / 8 <= usize::MAX,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(t),
        forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] part_are(q, v as int, rd, j as int, n)
            ==> val(final(a).ns@, q, t) == rd_le(rd, j as int, n as nat),
{
    let ghost a0 = *a;
    let k = v + j / 8;
    let w = intern(a, Node::Var(k));
    let ghost a1 = *a;
    let t = x_sub(a, w, j % 8, n);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] part_are(q, v as int, rd, j as int, n)
            implies val(a.ns@, q, t) == rd_le(rd, j as int, n as nat) by {
            assert(val(a1.ns@, q, w) == rv(q, k));
            assert forall|i: int| 0 <= i < n implies #[trigger] rd(j + i) == byte_of(rv(q, k), (j % 8 + i) as int) by {
                assert((j + i) / 8 == j / 8 && (j + i) % 8 == j % 8 + i);
            }
            lemma_part(rd, rv(q, k), j as int, (j % 8) as nat, n);
        }
    }
    t
}

/// `m`, but from `p` on, for `j` bytes, `m2`.
pub open spec fn mix(m: Map<u64, u8>, m2: Map<u64, u8>, p: int, j: int) -> Map<u64, u8>
    decreases j,
{
    if j <= 0 { m } else { mix(m, m2, p, j - 1).insert((p + j - 1) as u64, m2[(p + j - 1) as u64]) }
}

proof fn lemma_mix_at(m: Map<u64, u8>, m2: Map<u64, u8>, p: int, j: int, b: u64)
    requires 0 <= p, 0 <= j, p + j <= 0x1_0000_0000_0000_0000,
    ensures mix(m, m2, p, j)[b] == if p <= b < p + j { m2[b] } else { m[b] },
    decreases j,
{
    broadcast use vstd::map::group_map_lemmas;
    if j > 0 { lemma_mix_at(m, m2, p, j - 1, b); }
}

/// One more store of what is in `m2`.
proof fn lemma_mix(m: Map<u64, u8>, m2: Map<u64, u8>, p: u64, j: int, n: nat)
    requires 0 <= j, p + j + n <= 0x1_0000_0000_0000_0000,
    ensures put_bytes(mix(m, m2, p as int, j), wrap(p + j), n, le_bytes(m2, wrap(p + j), n)) == mix(m, m2, p as int, j + n),
    decreases n,
{
    if n > 0 {
        let a = wrap(p + j);
        assert(a == p + j);
        let v = le_bytes(m2, a, n);
        let r = le_bytes(m2, wrap(a + 1), (n - 1) as nat);
        assert(v == m2[a] as nat + 0x100 * r);
        assert(v % 0x100 == m2[a] && v / 0x100 == r);
        lemma_mix(m, m2, p, j + 1, (n - 1) as nat);
        assert(wrap(a + 1) == wrap(p + (j + 1)));
    }
}

/// `s` with the `j` bytes at `p` from `m2`.
pub open spec fn st_mix(s: MState, m2: Map<u64, u8>, p: int, j: int) -> MState { MState { mem: mix(s.mem, m2, p, j), ..s } }

/// The first `j` bytes of region `g` have been stored: `m` describes the state `m0` does, with those of any memory `m2` in it that the
/// variables from `v` on know.
pub open spec fn stored(hs: Seq<Rg>, stk: u64, off: u64, g: Rg, x: Place, z: int, v: int, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m: MS, j: int) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState, m2: Map<u64, u8>| #![trigger rel(n0, q, lay, s0, m0, stk, s), words_are(q, v, s.gpr[g.p as int] as int, z, m2)]
        rel(n0, q, lay, s0, m0, stk, s) && q.gs == hs && lies(hs, stk, off, g, x, lay, s0, s) && span(g, s) == z && words_are(q, v, s.gpr[g.p as int] as int, z, m2)
            ==> rel(n1, q, lay, s0, m, stk, st_mix(s, m2, s.gpr[g.p as int] as int, j))
}

/// The store of `n` bytes at `j` of the region.
#[verifier::spinoff_prover]
proof fn lemma_piece(hs: Seq<Rg>, stk: u64, off: u64, g: Rg, x: Place, z: int, v: int, n0: Seq<Node>, m0: MS, n1: Arena, m: MS, n2: Arena, m1: MS, j: int, n: u8, at: usize, t: usize)
    requires
        stored(hs, stk, off, g, x, z, v, n0, m0, n1.ns@, m, j), x is In, g.x, g_ok(g), n_ok(n), 0 <= j, j + n <= z, ext(n1, n2), ms_in(n1.ns@, stk, m), m.g@ == m0.g@,
        m1.g == m.g, m1.fl == m.fl, m1.stk == m.stk, m1.x == m.x, m1.log@ == m.log@.push(Wr { at, n, t }), n2.has(at), n2.has(t),
        forall|q: Rho| #[trigger] val(n2.ns@, q, at) == wrap(val(n1.ns@, q, m.g@[g.p as int]) + j),
        forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] part_are(q, v as int, rd, j as int, n)
            ==> val(n2.ns@, q, t) == rd_le(rd, j, n as nat),
    ensures stored(hs, stk, off, g, x, z, v, n0, m0, n2.ns@, m1, j + n),
{
    hide(rgs_ok);
    hide(mrel);
    hide(le_bytes);
    lemma_ms_ext(n1, n2, stk, m);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState, m2: Map<u64, u8>| #![trigger rel(n0, q, lay, s0, m0, stk, s), words_are(q, v, s.gpr[g.p as int] as int, z, m2)]
        rel(n0, q, lay, s0, m0, stk, s) && q.gs == hs && lies(hs, stk, off, g, x, lay, s0, s) && span(g, s) == z && words_are(q, v, s.gpr[g.p as int] as int, z, m2)
            implies rel(n2.ns@, q, lay, s0, m1, stk, st_mix(s, m2, s.gpr[g.p as int] as int, j + n)) by {
        let p = s.gpr[g.p as int];
        let sj = st_mix(s, m2, p as int, j);
        assert(rel(n1.ns@, q, lay, s0, m, stk, sj));
        lemma_mrel_ext(n1, n2, stk, m, q, lay, s0, sj);
        assert(sj.gpr[g.p as int] == val(n1.ns@, q, m.g@[g.p as int])) by { reveal(mrel); }
        let ad = wrap(p + j);
        lemma_wrap_id((p + j) as u64);
        let h = x->In_h;
        assert(rel(n2.ns@, q, lay, s0, m, stk, sj));
        assert(within(g, s, ad) && within(g, s, (p + j + n - 1) as u64));
        assert(rg_has(hs[h as int], s0, ad) && rg_has(hs[h as int], s0, (p + j + n - 1) as u64));
        assert(inside(q, hs[h as int], s0, ad, n));
        assert(in_x(q, q.gs, s0, ad, n));
        let w = Wr { at, n, t };
        lemma_wr_rel(n2.ns@, q, lay, s0, m, m1, stk, sj, w);
        let rd = mem_rd(m2, p as int);
        assert(part_are(q, v, rd, j, n));
        assert(val(n2.ns@, q, t) == rd_le(rd, j, n as nat));
        lemma_rd_mem(m2, p as int, j, n as nat);
        lemma_mix(s.mem, m2, p, j, n as nat);
        assert(st_mix(s, m2, p as int, j + n) == MState { mem: put_bytes(sj.mem, ad, n as nat, val(n2.ns@, q, t) as nat), ..sj });
    }
}

/// The same on the caller's stack, by `sym_store`.
#[verifier::spinoff_prover]
proof fn lemma_piece_own(hs: Seq<Rg>, stk: u64, off: u64, g: Rg, d: u64, z: int, v: int, n0: Seq<Node>, m0: MS, n1: Arena, m: MS, n2: Arena, n3: Seq<Node>, m1: MS, j: int, n: u8, c: u64, t: usize)
    requires
        stored(hs, stk, off, g, Place::Own { d }, z, v, n0, m0, n1.ns@, m, j), g.x, g_ok(g), n_ok(n), 0 <= j, j + n <= z, ext(n1, n2), ms_in(n1.ns@, stk, m), j <= d, c == wrap(-(d - j)),
        forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] part_are(q, v, rd, j, n) ==> val(n2.ns@, q, t) == rd_le(rd, j, n as nat),
        forall|q: Rho, lay: Layout, s0: MState, s: MState, x: nat|
            #![trigger rel(n2.ns@, q, lay, s0, m, stk, s), put_bytes(s.mem, wrap(lay.rsp + c), n as nat, x)]
            rel(n2.ns@, q, lay, s0, m, stk, s) && x % bmod(n) == val(n2.ns@, q, t) as nat % bmod(n) ==> {
                let ad = wrap(lay.rsp + c);
                writable(s, ad, n as nat) && rel(n3, q, lay, s0, m1, stk, MState { mem: put_bytes(s.mem, ad, n as nat, x), ..s })
            },
    ensures stored(hs, stk, off, g, Place::Own { d }, z, v, n0, m0, n3, m1, j + n),
{
    hide(rgs_ok);
    hide(mrel);
    hide(le_bytes);
    let x = Place::Own { d };
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState, m2: Map<u64, u8>| #![trigger rel(n0, q, lay, s0, m0, stk, s), words_are(q, v, s.gpr[g.p as int] as int, z, m2)]
        rel(n0, q, lay, s0, m0, stk, s) && q.gs == hs && lies(hs, stk, off, g, x, lay, s0, s) && span(g, s) == z && words_are(q, v, s.gpr[g.p as int] as int, z, m2)
            implies rel(n3, q, lay, s0, m1, stk, st_mix(s, m2, s.gpr[g.p as int] as int, j + n)) by {
        let p = s.gpr[g.p as int];
        let sj = st_mix(s, m2, p as int, j);
        assert(rel(n1.ns@, q, lay, s0, m, stk, sj));
        lemma_mrel_ext(n1, n2, stk, m, q, lay, s0, sj);
        assert(rel(n2.ns@, q, lay, s0, m, stk, sj));
        let ad = wrap(p + j);
        assert(wrap(lay.rsp + c) == ad) by { lemma_neg(lay.rsp, c, (d - j) as u64); }
        let rd = mem_rd(m2, p as int);
        assert(part_are(q, v, rd, j, n));
        lemma_rd_mem(m2, p as int, j, n as nat);
        let w = le_bytes(m2, ad, n as nat);
        assert(val(n2.ns@, q, t) == w);
        let sn = MState { mem: put_bytes(sj.mem, ad, n as nat, w), ..sj };
        assert(writable(sj, ad, n as nat) && rel(n3, q, lay, s0, m1, stk, sn));
        lemma_mix(s.mem, m2, p, j, n as nat);
        assert(st_mix(s, m2, p as int, j + n) == sn);
    }
}

proof fn lemma_stored0(hs: Seq<Rg>, stk: u64, off: u64, g: Rg, x: Place, z: int, v: int, n0: Seq<Node>, m0: MS)
    ensures stored(hs, stk, off, g, x, z, v, n0, m0, n0, m0, 0),
{
}

/// Stores the region's bytes from the variables `v` on.
#[verifier::spinoff_prover]
fn put_rg(a: &mut Arena, Ghost(hs): Ghost<Seq<Rg>>, stk: u64, Ghost(off): Ghost<u64>, m: &mut MS, g: &Rg, x: Place, z: u64, v: usize) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), g_ok(*g), g.x, z <= AREA, v <= usize::MAX - 0x1000,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, *final(m)), final(m).g == old(m).g, final(m).pc == old(m).pc,
        r ==> stored(hs, stk, off, *g, x, z as int, v as int, old(a).ns@, *old(m), final(a).ns@, *final(m), z as int),
{
    hide(stored);
    let ghost (a0, m0) = (*a, *m);
    proof { lemma_ext_refl(a0); lemma_stored0(hs, stk, off, *g, x, z as int, v as int, a0.ns@, m0); }
    let mut j: u64 = 0;
    while j < z
        invariant
            j <= z <= AREA, j % 8 == 0 || (z - j) + j % 8 <= 8, v <= usize::MAX - 0x1000, g_ok(*g), g.x,
            a0 == *old(a), m0 == *old(m), a.wf(), ext(a0, *a), ms_in(a.ns@, stk, *m), m.g == m0.g, m.pc == m0.pc,
            stored(hs, stk, off, *g, x, z as int, v as int, a0.ns@, m0, a.ns@, *m, j as int),
        decreases z - j,
    {
        let far = match x { Place::Own { d } => j > d, Place::In { .. } => false, Place::Ro => true };
        if far { return false; }
        let n: u8 = if z - j >= 8 { 8 } else if z - j >= 4 { 4 } else if z - j >= 2 { 2 } else { 1 };
        let ghost (a1, m1) = (*a, *m);
        let t = word_x(a, v, j as usize, n);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); lemma_ms_ext(a1, a2, stk, *m); }
        match x {
            Place::Own { d } => {
                let c = neg_x(d - j);
                let o = sym_store(a, stk, m, c, n, t);
                proof { lemma_ext_trans(a0, a2, *a); }
                if !o { return false; }
                proof { lemma_piece_own(hs, stk, off, *g, d, z as int, v as int, a0.ns@, m0, a1, m1, a2, a.ns@, *m, j as int, n, c, t); }
            },
            Place::In { .. } => {
                proof { assert(m.g@[g.p as int] < a.ns@.len()); }
                let at = bin_c(a, Op::Add, m.g[g.p], j, FUEL);
                proof { lemma_ext(a2, *a); lemma_ext_trans(a0, a2, *a); lemma_ext_trans(a1, a2, *a); lemma_ms_ext(a2, *a, stk, *m); assert(m.g@[g.p as int] < a1.ns@.len()); }
                let w = Wr { at, n, t };
                m.log.push(w);
                proof {
                    assert(ms_in(a.ns@, stk, *m)) by { assert(log_in(a.ns@, m1.log@)); }
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, at) == wrap(val(a1.ns@, q, m1.g@[g.p as int]) + j) by { lemma_ext_val(a1, a2, q, m1.g@[g.p as int]); }
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] part_are(q, v as int, rd, j as int, n) implies val(a.ns@, q, t) == rd_le(rd, j as int, n as nat) by { lemma_ext_val(a2, *a, q, t); }
                    lemma_piece(hs, stk, off, *g, x, z as int, v as int, a0.ns@, m0, a1, m1, *a, *m, j as int, n, at, t);
                }
            },
            Place::Ro => return false,
        }
        j += n as u64;
    }
    true
}

// ---- every region ----

pub open spec fn pz(x: Pl) -> int { if let Some(z) = x.z { z as int } else { 0 } }

/// The first variable of region `k`.
pub open spec fn vbase(gs: Seq<Rg>, ps: Seq<Pl>, v: int, k: int) -> int
    decreases k,
{
    if k <= 0 { v } else { vbase(gs, ps, v, k - 1) + if gs[k - 1].x { nw(pz(ps[k - 1])) } else { 0 } }
}

/// The variables know what `m2` holds in the first `n` regions.
pub open spec fn all_words(gs: Seq<Rg>, ps: Seq<Pl>, v: int, q: Rho, s: MState, m2: Map<u64, u8>, n: int) -> bool {
    forall|k: int| 0 <= k < n && (#[trigger] gs[k]).x ==> words_are(q, vbase(gs, ps, v, k), s.gpr[gs[k].p as int] as int, pz(ps[k]), m2)
}

/// `s` with the first `k` regions as in `m2`.
pub open spec fn st_all(gs: Seq<Rg>, ps: Seq<Pl>, s: MState, m2: Map<u64, u8>, k: int) -> MState
    decreases k,
{
    if k <= 0 { s } else {
        let t = st_all(gs, ps, s, m2, k - 1);
        if gs[k - 1].x { st_mix(t, m2, s.gpr[gs[k - 1].p as int] as int, pz(ps[k - 1])) } else { t }
    }
}

/// `m` describes the state `m0` does with the first `n` regions written.
#[verifier::opaque]
pub open spec fn wrote(hs: Seq<Rg>, stk: u64, gs: Seq<Rg>, ps: Seq<Pl>, v: int, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m: MS, n: int) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState, m2: Map<u64, u8>| #![trigger rel(n0, q, lay, s0, m0, stk, s), all_words(gs, ps, v, q, s, m2, n)]
        rel(n0, q, lay, s0, m0, stk, s) && q.gs == hs && all_words(gs, ps, v, q, s, m2, n) ==> rel(n1, q, lay, s0, m, stk, st_all(gs, ps, s, m2, n))
}

pub proof fn lemma_st_all(gs: Seq<Rg>, ps: Seq<Pl>, s: MState, m2: Map<u64, u8>, k: int)
    ensures st_all(gs, ps, s, m2, k) == (MState { mem: st_all(gs, ps, s, m2, k).mem, ..s }),
    decreases k,
{
    if k > 0 { lemma_st_all(gs, ps, s, m2, k - 1); }
}

#[verifier::spinoff_prover]
proof fn lemma_next_rg(hs: Seq<Rg>, stk: u64, off: u64, gs: Seq<Rg>, ps: Seq<Pl>, v: int, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, n2: Seq<Node>, m2: MS, k: int)
    requires
        all_placed(hs, stk, off, n0, m0, gs, ps), 0 <= k < gs.len(), wrote(hs, stk, gs, ps, v, n0, m0, n1, m1, k),
        if gs[k].x { stored(hs, stk, off, gs[k], ps[k].x, pz(ps[k]), vbase(gs, ps, v, k), n1, m1, n2, m2, pz(ps[k])) } else { n2 == n1 && m2 == m1 },
    ensures wrote(hs, stk, gs, ps, v, n0, m0, n2, m2, k + 1),
{
    hide(mrel);
    hide(words_are);
    hide(st_mix);
    reveal(wrote);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState, mm: Map<u64, u8>| #![trigger rel(n0, q, lay, s0, m0, stk, s), all_words(gs, ps, v, q, s, mm, k + 1)]
        rel(n0, q, lay, s0, m0, stk, s) && q.gs == hs && all_words(gs, ps, v, q, s, mm, k + 1) implies rel(n2, q, lay, s0, m2, stk, st_all(gs, ps, s, mm, k + 1)) by {
        assert(all_words(gs, ps, v, q, s, mm, k));
        let t = st_all(gs, ps, s, mm, k);
        lemma_st_all(gs, ps, s, mm, k);
        assert(rel(n1, q, lay, s0, m1, stk, t));
        let g = gs[k];
        assert(at_place(hs, stk, off, n0, m0, gs[k], ps[k]));
        if g.x {
            assert(lies(hs, stk, off, g, ps[k].x, lay, s0, s) && span(g, s) == pz(ps[k]));
            assert(span(g, t) == span(g, s));
            assert(forall|a: u64| #[trigger] within(g, t, a) == within(g, s, a));
            assert(lies(hs, stk, off, g, ps[k].x, lay, s0, t));
            assert(words_are(q, vbase(gs, ps, v, k), t.gpr[g.p as int] as int, pz(ps[k]), mm));
        }
    }
}

/// The state `m` with what the callee may have written, from the variables `v` on. `n0`: the arena when the regions were placed.
#[verifier::spinoff_prover]
pub fn put_all(a: &mut Arena, hs: &Vec<Rg>, stk: u64, Ghost(off): Ghost<u64>, m0: &MS, gs: &Vec<Rg>, ps: &Vec<Pl>, v: usize, Ghost(n0): Ghost<Arena>) -> (r: Option<MS>)
    requires old(a).wf(), ms_in(n0.ns@, stk, *m0), ext(n0, *old(a)), all_placed(hs@, stk, off, n0.ns@, *m0, gs@, ps@),
    ensures
        r matches Some(m) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && ms_in(final(a).ns@, stk, m) && m.g@ == m0.g@ && m.pc == m0.pc
            &&& vbase(gs@, ps@, v as int, gs@.len() as int) <= usize::MAX && wrote(hs@, stk, gs@, ps@, v as int, n0.ns@, *m0, final(a).ns@, m, gs@.len() as int)
        },
{
    hide(at_place);
    hide(stored);
    let ghost a0 = *a;
    let mut m = ms_clone(m0, m0.pc);
    proof {
        lemma_ext_refl(a0);
        lemma_ms_ext(n0, a0, stk, *m0);
        lemma_view(a0.ns@, stk, *m0, m);
        assert(wrote(hs@, stk, gs@, ps@, v as int, n0.ns@, *m0, a0.ns@, m, 0)) by {
            reveal(wrote);
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0.ns@, q, lay, s0, *m0, stk, s) implies rel(a0.ns@, q, lay, s0, m, stk, s) by {
                lemma_mrel_ext(n0, a0, stk, *m0, q, lay, s0, s);
                assert(mrel(a0.ns@, q, lay, s0, m, s) == mrel(a0.ns@, q, lay, s0, *m0, s));
            }
        }
    }
    let mut u = v;
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), a0 == *old(a), a0.wf(), a.wf(), ext(a0, *a), ms_in(a.ns@, stk, m), m.g@ == m0.g@, m.pc == m0.pc,
            all_placed(hs@, stk, off, n0.ns@, *m0, gs@, ps@), u == vbase(gs@, ps@, v as int, k as int),
            wrote(hs@, stk, gs@, ps@, v as int, n0.ns@, *m0, a.ns@, m, k as int),
        decreases gs@.len() - k,
    {
        let ghost (a1, m1) = (*a, m);
        proof { assert(at_place(hs@, stk, off, n0.ns@, *m0, gs@[k as int], ps@[k as int])); reveal(at_place); }
        if gs[k].x {
            let z = match ps[k].z { Some(z) => z, None => return None };
            if u > usize::MAX - 0x1000 { return None; }
            let o = put_rg(a, Ghost(hs@), stk, Ghost(off), &mut m, &gs[k], ps[k].x, z, u);
            proof { lemma_ext_trans(a0, a1, *a); }
            if !o { return None; }
            u = u + (z as usize + 7) / 8;
        }
        proof { lemma_next_rg(hs@, stk, off, gs@, ps@, v as int, n0.ns@, *m0, a1.ns@, m1, a.ns@, m, k as int); }
        k += 1;
    }
    Some(m)
}

// ---- the words ----

proof fn lemma_le_byte(m: Map<u64, u8>, a: u64, n: nat, j: int)
    requires 0 <= j < n <= 8,
    ensures le_bytes(m, a, n) < pow2(8 * n), byte_of(le_bytes(m, a, n) as u64, j) == m[wrap(a + j)],
    decreases n,
{
    lemma2_to64();
    lemma_pow2_adds(8, 8 * (n - 1) as nat);
    if n > 1 { lemma_le_byte(m, wrap(a + 1), (n - 1) as nat, if j > 0 { j - 1 } else { 0 }); }
    let r = le_bytes(m, wrap(a + 1), (n - 1) as nat);
    let v = le_bytes(m, a, n);
    assert(v == m[a] as nat + 0x100 * r);
    if n > 1 { assert(r < pow2(8 * (n - 1) as nat)); } else { assert(r == 0); }
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(0, 1);
    if n < 8 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(8 * n, 64); }
    assert(v < 0x1_0000_0000_0000_0000);
    assert(v as u64 % 256 == m[a] && v as u64 / 256 == r);
    assert(wrap(a + 0) == a);
    if j > 0 { assert(wrap(wrap(a + 1) + (j - 1)) == wrap(a + j)); }
}

pub open spec fn rg_words(m2: Map<u64, u8>, p: int, z: int) -> Seq<u64> { Seq::new(nw(z) as nat, |i: int| le_bytes(m2, wrap(p + 8 * i), 8) as u64) }

/// The words of the first `n` regions.
pub open spec fn ws(gs: Seq<Rg>, ps: Seq<Pl>, s: MState, m2: Map<u64, u8>, n: int) -> Seq<u64>
    decreases n,
{
    if n <= 0 { Seq::empty() } else { ws(gs, ps, s, m2, n - 1) + if gs[n - 1].x { rg_words(m2, s.gpr[gs[n - 1].p as int] as int, pz(ps[n - 1])) } else { Seq::empty() } }
}

pub proof fn lemma_ws_len(gs: Seq<Rg>, ps: Seq<Pl>, s: MState, m2: Map<u64, u8>, v: int, n: int)
    ensures vbase(gs, ps, v, n) == v + ws(gs, ps, s, m2, n).len(),
    decreases n,
{
    if n > 0 { lemma_ws_len(gs, ps, s, m2, v, n - 1); }
}

/// A valuation with those words from `v` on.
pub open spec fn has_ws(q: Rho, v: int, w: Seq<u64>) -> bool { v + w.len() <= usize::MAX && forall|i: int| 0 <= i < w.len() ==> rv(q, (v + i) as usize) == #[trigger] w[i] }

/// Byte `i` of the region is byte `i % 8` of word `i / 8`.
#[verifier::spinoff_prover]
proof fn lemma_rg_byte(q: Rho, v: int, m2: Map<u64, u8>, p: int, z: int, i: int)
    requires has_ws(q, v, rg_words(m2, p, z)), 0 <= v, 0 <= p, 0 <= i < z,
    ensures byte_of(rv(q, (v + i / 8) as usize), i % 8) == m2[wrap(p + i)],
{
    hide(byte_of);
    hide(le_bytes);
    hide(rv);
    let (k, j) = (i / 8, i % 8);
    let w = rg_words(m2, p, z);
    assert(0 <= k < nw(z) && i == 8 * k + j && 0 <= j < 8);
    assert(w[k] == le_bytes(m2, wrap(p + 8 * k), 8) as u64);
    assert(rv(q, (v + k) as usize) == w[k]);
    lemma_le_byte(m2, wrap(p + 8 * k), 8, j);
    crate::tv_step_opnd::lemma_add_wrap_l(p + 8 * k, j);
}

#[verifier::spinoff_prover]
proof fn lemma_rg_words(q: Rho, v: int, m2: Map<u64, u8>, p: int, z: int)
    requires has_ws(q, v, rg_words(m2, p, z)), 0 <= v, 0 <= p, 0 <= z,
    ensures words_are(q, v, p, z, m2),
{
    hide(byte_of);
    hide(rg_words);
    hide(has_ws);
    hide(rv);
    assert forall|i: int| 0 <= i < z implies byte_of(rv(q, (v + i / 8) as usize), i % 8) == #[trigger] mem_rd(m2, p)(i) by { lemma_rg_byte(q, v, m2, p, z, i); }
}

pub proof fn lemma_all_words(gs: Seq<Rg>, ps: Seq<Pl>, v: int, q: Rho, s: MState, m2: Map<u64, u8>, n: int)
    requires has_ws(q, v, ws(gs, ps, s, m2, n)), 0 <= v, n <= ps.len(),
    ensures all_words(gs, ps, v, q, s, m2, n),
    decreases n,
{
    hide(words_are);
    if n > 0 {
        let (w0, w) = (ws(gs, ps, s, m2, n - 1), ws(gs, ps, s, m2, n));
        assert(has_ws(q, v, w0)) by { assert forall|i: int| 0 <= i < w0.len() implies rv(q, (v + i) as usize) == #[trigger] w0[i] by { assert(w[i] == w0[i]); } }
        lemma_all_words(gs, ps, v, q, s, m2, n - 1);
        if gs[n - 1].x {
            let (p, z) = (s.gpr[gs[n - 1].p as int] as int, pz(ps[n - 1]));
            let r = rg_words(m2, p, z);
            lemma_ws_len(gs, ps, s, m2, v, n - 1);
            assert(has_ws(q, v + w0.len(), r)) by { assert forall|i: int| 0 <= i < r.len() implies rv(q, (v + w0.len() + i) as usize) == #[trigger] r[i] by { assert(w[w0.len() + i] == r[i]); } }
            lemma_rg_words(q, v + w0.len(), m2, p, z);
        }
    }
}

/// Where `m2` is `s`'s memory or one of the regions, the state with the regions written has `m2`.
pub proof fn lemma_st_mem(hs: Seq<Rg>, stk: u64, off: u64, gs: Seq<Rg>, ps: Seq<Pl>, lay: Layout, s0: MState, s: MState, m2: Map<u64, u8>, n: int, b: u64)
    requires
        0 <= n <= gs.len(), forall|k: int| 0 <= k < n && (#[trigger] gs[k]).x ==> lies(hs, stk, off, gs[k], ps[k].x, lay, s0, s) && span(gs[k], s) == pz(ps[k]) && stk <= lay.stk <= lay.rsp,
        m2[b] == s.mem[b] || exists|k: int| 0 <= k < n && (#[trigger] gs[k]).x && within(gs[k], s, b),
    ensures st_all(gs, ps, s, m2, n).mem[b] == m2[b],
    decreases n,
{
    hide(lies);
    if n > 0 {
        let g = gs[n - 1];
        let p = s.gpr[g.p as int] as int;
        if g.x {
            assert(p + span(g, s) <= 0x1_0000_0000_0000_0000 && 0 <= span(g, s)) by { reveal(lies); assert(0 <= rg_len(g, s) * g.w) by (nonlinear_arith); }
            lemma_mix_at(st_all(gs, ps, s, m2, n - 1).mem, m2, p, pz(ps[n - 1]), b);
        }
        if !(g.x && within(g, s, b)) { lemma_st_mem(hs, stk, off, gs, ps, lay, s0, s, m2, n - 1, b); }
    }
}

} // verus!
