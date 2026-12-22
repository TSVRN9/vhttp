//! A check that some call of a row meets `refine::entry` and returns (`tv_entry_sig`'s signatures): the MIR is run on a
//! few argument lists, every pointee being zeros above the witness stack.
#[cfg(verus_keep_ghost)]
use crate::abi::{arg_rep, entry_rel, owned_ok, ret_area, shared_ok, stack_ok, World};
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::seg_hit;
use crate::mem_img::img_ok_x;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{hit, lemma_state0, state0};
#[cfg(verus_keep_ghost)]
use crate::refine::{entry, entry_sat, mir_out};
use crate::refine::Row;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, Env};
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::*;
use crate::tv_entry_sig::{x_sig, AtK, Par, WIT_BYTES};
#[cfg(verus_keep_ghost)]
use crate::tv_entry::{lemma_agg_rep, par_ok};
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
use crate::tv_mode::RM;
use crate::tv_par::{x_read, x_reg_read, Src};
#[cfg(verus_keep_ghost)]
use crate::tv_par::{par_rd, reads};
#[cfg(verus_keep_ghost)]
use crate::tv_mode::mode_of;
#[cfg(verus_keep_ghost)]
use crate::tv_ret::RK;
#[cfg(verus_keep_ghost)]
use crate::tv_term::bmod;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use ctmir::eval::x_wt_args;
use ctmir::eval_run::{mir_eval, Ev};
use ctmir::eval_const::e_ul_val;
use ctmir::eval_tab::{t_inst_body, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::{CLoc, CRoot, CVal};
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, lemma_cv};
use ctmir::lower_fn::lower;
#[cfg(verus_keep_ghost)]
use ctmir::lower_fn::theorem_lowers_in_subset;
use ctmir::lower_term::Keys;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::rel::lowers;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- a call that completes ----

/// The registers at the witness entry: `rsp`, the arguments `vs` in the argument registers, 0 elsewhere.
pub open spec fn gprs(rsp: u64, vs: Seq<u64>) -> Seq<u64> {
    Seq::new(16, |g: int| if g == 4 { rsp }
        else if g == 7 && vs.len() > 0 { vs[0] } else if g == 6 && vs.len() > 1 { vs[1] } else if g == 2 && vs.len() > 2 { vs[2] }
        else if g == 1 && vs.len() > 3 { vs[3] } else if g == 8 && vs.len() > 4 { vs[4] } else if g == 9 && vs.len() > 5 { vs[5] }
        else { 0 })
}

/// Where the segments end: every one is below `hi`.
pub open spec fn below(img: Image, hi: u64) -> bool {
    forall|k: int| 0 <= k < img.segs@.len() ==> (#[trigger] img.segs@[k]).vaddr + img.segs@[k].memsz <= hi
}

fn x_top(img: &Image) -> (r: Option<u64>)
    ensures r matches Some(hi) ==> below(*img, hi),
{
    let mut hi: u64 = 0;
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant k <= img.segs@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] img.segs@[j]).vaddr + img.segs@[j].memsz <= hi,
        decreases img.segs.len() - k,
    {
        let g = &img.segs[k];
        let end = match g.vaddr.checked_add(g.memsz) { Some(e) => e, None => return None };
        if end > hi { hi = end; }
        k += 1;
    }
    Some(hi)
}

/// An `rsp` with `stk` bytes below it above every segment, `rsp % 16 == 8`.
fn x_rsp(img: &Image, stk: u64) -> (r: Option<u64>)
    ensures r matches Some(rsp) ==> stk <= rsp && rsp + 8 <= u64::MAX && rsp % 16 == 8 && below(*img, (rsp - stk) as u64),
{
    let hi = match x_top(img) { Some(h) => h, None => return None };
    let lo = match hi.checked_add(stk) { Some(x) => x, None => return None };
    if lo > u64::MAX - 64 { return None; }
    let rsp = lo - lo % 16 + 24;
    Some(rsp)
}

/// Where the witness has its result area, above the pointees.
pub open spec fn area_at(rsp: u64) -> u64 { (rsp + 8 + WIT_BYTES) as u64 }

/// Where the witness has the caller's copy whose address is in the `r`th register, above the result area.
pub open spec fn own_at(rsp: u64, r: nat) -> u64 { (rsp + 8 + (2 + r) * WIT_BYTES) as u64 }

/// The regions the callee may write are where the witness puts them.
#[verifier::opaque]
pub open spec fn wit_lay(lay: Layout, ps: Seq<Par>, rk: RK, rsp: u64) -> bool {
    &&& rk.at is Area ==> lay.ptrs[ps.len() as int][0] == area_at(rsp)
    &&& forall|j: int| 0 <= j < ps.len() && is_own(#[trigger] ps[j]) ==> lay.ptrs[j][0] == own_at(rsp, regs(hid(rk), ps, j as nat))
}

/// A reference to `n` zeros.
pub open spec fn zeros(n: nat) -> Val { Val::Shr(Box::new(Val::Arr(Seq::new(n, |i: int| Val::Int(0))))) }

/// The words that hold one byte hold nothing above it, so `abi_pass::extended` whatever the byte is.
pub open spec fn byte_words(at: RM, w0: u64, w1: u64) -> bool {
    match at { RM::One(n) => n == 1 ==> w0 < 0x100, RM::Two(n0, _, n1) => (n0 == 1 ==> w0 < 0x100) && (n1 == 1 ==> w1 < 0x100), _ => true }
}

proof fn lemma_byte_words(m: MirCrate, t: Ty, at: RM, w0: u64, w1: u64)
    requires byte_words(at, w0, w1), at is One || at is Two, pass_mode(m, t) == Some(mode_of(at)), strip_pat(m, t) == t, is_agg(m, t),
    ensures extended(m, t, w0, if at is Two { w1 } else { 0 }),
{
    let l = layout(m, t)->Some_0;
    if ext_words(m, t).0 || ext_words(m, t).1 {
        if let Some(s) = jget(l.abi, b"Scalar"@) { assert(prim_size(s) == Some(1nat)); } else {
            let v = jget(l.abi, b"ScalarPair"@)->Some_0->Arr_0;
            assert(flag_scalar(v@[0]) ==> prim_size(v@[0]) == Some(1nat));
            assert(flag_scalar(v@[1]) ==> prim_size(v@[1]) == Some(1nat));
        }
    }
}

/// `v`, a parameter `x` from the `r`th register on, or its slot if it is a `&mut`, is what the registers `vs` hold: an int within its width, or zeros at `rsp + 8`.
pub open spec fn wit_at(v: Val, slot: Val, vs: Seq<u64>, x: Par, r: nat, rsp: u64) -> bool {
    match x {
        Par::Int(w) => v == Val::Int(vs[r as int] as u128) && vs[r as int] < pow2(w as nat),
        Par::Slice(z) => vs[r as int] == rsp + 8 && v == zeros(vs[r as int + 1] as nat) && vs[r as int + 1] * z <= WIT_BYTES,
        Par::Array(z, n) => vs[r as int] == rsp + 8 && v == zeros(n as nat) && n * z <= WIT_BYTES,
        Par::Zst => true,
        Par::Val { at, sh } => holds(sh, v, par_rd(at, vs[r as int], vs[r as int + 1]), 0) && byte_words(at, vs[r as int], vs[r as int + 1]),
        Par::At { sh, k, .. } => match k {
            AtK::Own => vs[r as int] == own_at(rsp, r) && reads(sh, v, Src::Zero, 0),
            AtK::Shr => vs[r as int] == rsp + 8 && (v matches Val::Shr(u) && reads(sh, *u, Src::Zero, 0)),
            AtK::Mut => vs[r as int] == own_at(rsp, r) && reads(sh, slot, Src::Zero, 0),
        },
    }
}

#[verifier::opaque]
pub open spec fn vals_are(h: nat, args: Seq<Val>, sl: Seq<Val>, vs: Seq<u64>, ps: Seq<Par>, rsp: u64) -> bool {
    &&& vs.len() == regs(h, ps, ps.len()) && args.len() == ps.len() && sl.len() == ps.len() && (h == 1 ==> vs[0] == area_at(rsp))
    &&& forall|j: int| 0 <= j < ps.len() ==> wit_at(#[trigger] args[j], sl[j], vs, ps[j], regs(h, ps, j as nat), rsp)
}

#[verifier::opaque]
pub open spec fn par_is_all(m: MirCrate, b: Body, ps: Seq<Par>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> par_is(m, b, j, #[trigger] ps[j])
}

/// The address and length words of the witness.
pub open spec fn wit_ptrs(h: nat, ps: Seq<Par>, vs: Seq<u64>) -> Seq<Seq<u64>> {
    Seq::new((ps.len() + 1) as nat, |k: int| if 0 <= k < ps.len() {
        let r = regs(h, ps, k as nat) as int;
        match ps[k] {
            Par::Int(_) | Par::Zst | Par::Val { .. } => Seq::<u64>::empty(),
            Par::Slice(_) => seq![vs[r], vs[r + 1]],
            Par::Array(_, _) | Par::At { .. } => seq![vs[r]],
        }
    } else if h == 1 { seq![vs[0]] } else { Seq::<u64>::empty() })
}

/// Every address from `lo` on reads zero.
pub open spec fn zero_from(mem: Map<u64, u8>, lo: int) -> bool {
    forall|a: u64| a >= lo ==> #[trigger] mem[a] == 0
}

pub proof fn lemma_zero(mem: Map<u64, u8>, lo: int, a: u64, n: nat)
    requires zero_from(mem, lo), lo <= a, a + n <= u64::MAX,
    ensures le_bytes(mem, a, n) == 0,
    decreases n,
{
    if n > 0 {
        assert(mem[a] == 0);
        lemma_zero(mem, lo, wrap(a + 1), (n - 1) as nat);
    }
}

/// The machine side of the witness: an entry at base 0.
proof fn lemma_witness(w: World, r: Row, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, args: Seq<Val>, sl: Seq<Val>) -> (x: (Env, Layout, MState))
    requires
        sig_is(w.m, r.inst as nat, ps, rk), crate::mem_img::img_ok(w.img), wt_args(w.m, r.inst as nat, args, sl),
        vals_are(hid(rk), args, sl, vs, ps, rsp), sl.len() == ps.len(),
        r.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8, below(w.img, (rsp - r.stk) as u64),
    ensures entry(w, r, x.0, x.1, args, sl, x.2),
{
    let i = r.inst as nat;
    let b = inst_body(w.m, i)->Some_0;
    crate::sys::lemma_env_sat();
    let e = choose|e: Env| env_ok(e);
    lemma_state0(w.img, r.sym);
    let s0 = state0(w.img, r.sym);
    let s = MState { gpr: gprs(rsp, vs), ..s0 };
    crate::xops::lemma_le_bound(s.mem, rsp, 8);
    lemma_widths();
    let lay = Layout { base: 0, fs: 0, ret: le_bytes(s.mem, rsp, 8) as u64, rsp, stk: r.stk, ptrs: wit_ptrs(hid(rk), ps, vs) };
    assert(loaded(w.img, 0, s));
    lemma_witness_stack(w.img, r.sym, lay, s);
    lemma_witness_zero(w.img, r.sym, s.mem, rsp - r.stk);
    assert(zero_from(s.mem, rsp + 8));
    assert(par_is_all(w.m, b, ps)) by { reveal(par_is_all); }
    lemma_witness_wr(w.img, r.sym, s, (rsp - r.stk) as u64);
    lemma_witness_rel(w, r.sym, i, lay, s, b, ps, rk, vs, rsp, args, sl);
    (e, lay, s)
}

proof fn lemma_witness_wr(img: Image, sym: u64, s: MState, hi: u64)
    requires crate::mem_img::img_ok(img), s.wr == state0(img, sym).wr, below(img, hi),
    ensures forall|a: u64| a >= hi ==> #[trigger] s.wr.contains(a),
{
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    lemma_state0(img, sym);
    assert forall|a: u64| a >= hi implies #[trigger] s.wr.contains(a) by { assert(!hit(img, a)); }
}

proof fn lemma_witness_zero(img: Image, sym: u64, mem: Map<u64, u8>, hi: int)
    requires crate::mem_img::img_ok(img), mem == state0(img, sym).mem, 0 <= hi <= u64::MAX, below(img, hi as u64),
    ensures zero_from(mem, hi),
{
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    lemma_state0(img, sym);
    assert forall|a: u64| a >= hi implies #[trigger] mem[a] == 0 by {
        assert(state0(img, sym).mem.dom().contains(a));
        assert(!hit(img, a));
    }
}

/// The regions that are the callee's to write: the result area, the caller's copies and what a `&mut` refers to.
pub proof fn lemma_witness_excl(w: World, b: Body, lay: Layout, ps: Seq<Par>, rk: RK, k: int)
    requires ret_is(w.m, b, rk), 0 <= k <= ps.len(), b.arg_count == ps.len(), par_is_all(w.m, b, ps),
    ensures excl(w.m, b, lay.ptrs, k) == if k == ps.len() { if rk.at is Area { Some((lay.ptrs[k][0] as int, rk.z as int)) } else { None } }
        else if is_own(ps[k]) { Some((lay.ptrs[k][0] as int, ps[k]->At_z as int)) } else { None },
{
    reveal(par_is_all);
    if k < b.arg_count {
        assert(par_is(w.m, b, k, ps[k]));
        lemma_par_any(w.m, b, k, ps[k]);
        if ps[k] is At {
            crate::tv_entry_at::lemma_at_is(w.m, b.locals@[k + 1].ty, ps[k]->At_z, ps[k]->At_sh, ps[k]->At_k);
            crate::tv_entry_at::lemma_at_excl(w.m, b, lay.ptrs, k, ps[k]->At_z, ps[k]->At_sh, ps[k]->At_k);
        }
    }
}

/// The page of copy `k`.
proof fn lemma_slot(h: nat, ps: Seq<Par>, k: int, rsp: u64)
    requires 0 <= k < ps.len(), is_own(ps[k]), regs(h, ps, ps.len()) <= 6, rsp + 8 + 8 * WIT_BYTES <= u64::MAX,
    ensures regs(h, ps, (k + 1) as nat) == regs(h, ps, k as nat) + 1, regs(h, ps, k as nat) < 6, own_at(rsp, regs(h, ps, k as nat)) == rsp + 8 + (2 + regs(h, ps, k as nat)) * WIT_BYTES,
{
    lemma_regs_mono(h, ps, (k + 1) as nat, ps.len());
    assert(regs(h, ps, (k + 1) as nat) == regs(h, ps, k as nat) + 1);
}

/// `[a, a + n)`, in the pages of the witness, meets no region the callee may write but `skip`.
#[verifier::spinoff_prover]
pub proof fn lemma_witness_clear(w: World, b: Body, lay: Layout, ps: Seq<Par>, rk: RK, rsp: u64, a: int, n: int, skip: int)
    requires
        ret_is(w.m, b, rk), ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps), wit_lay(lay, ps, rk, rsp),
        rsp + 8 + 8 * WIT_BYTES <= u64::MAX, 0 <= n <= WIT_BYTES,
        skip == -1 && a == rsp + 8 || skip == ps.len() && a == area_at(rsp)
            || 0 <= skip < ps.len() && is_own(ps[skip]) && a == own_at(rsp, regs(hid(rk), ps, skip as nat)),
    ensures clear(w.m, b, lay.ptrs, a, n, skip),
{
    hide(excl);
    hide(ret_is);
    hide(par_is);
    hide(regs);
    hide(own_at);
    reveal(wit_lay);
    assert forall|k: int| 0 <= k <= b.arg_count && k != skip && (#[trigger] excl(w.m, b, lay.ptrs, k)) is Some
        implies disjoint(a, n, excl(w.m, b, lay.ptrs, k)->Some_0.0, excl(w.m, b, lay.ptrs, k)->Some_0.1) by {
        lemma_witness_excl(w, b, lay, ps, rk, k);
        assert(rk.at is Area ==> rk.z <= WIT_BYTES) by { reveal(ret_is); }
        if 0 <= skip < ps.len() { lemma_slot(hid(rk), ps, skip, rsp); }
        if k < ps.len() {
            assert(is_own(ps[k]));
            assert(par_is(w.m, b, k, ps[k])) by { reveal(par_is_all); }
            assert(ps[k]->At_z <= WIT_BYTES) by {
                reveal(par_is);
                crate::tv_entry_at::lemma_at_is(w.m, b.locals@[k + 1].ty, ps[k]->At_z, ps[k]->At_sh, ps[k]->At_k);
            }
            lemma_slot(hid(rk), ps, k, rsp);
            if 0 <= skip < k { lemma_regs_mono(hid(rk), ps, (skip + 1) as nat, k as nat); }
            if k < skip < ps.len() { lemma_regs_mono(hid(rk), ps, (k + 1) as nat, skip as nat); }
        }
    }
}

/// `n` zeros of `z` bytes at `rsp + 8` are what a shared slice or array may point to.
#[verifier::spinoff_prover]
proof fn lemma_witness_pointee(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, e: Ty, z: u8, n: nat)
    requires
        ret_is(w.m, b, rk), ps.len() <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps), elem_is(w.m, e, z),
        lay.rsp + 8 + 8 * WIT_BYTES <= u64::MAX, lay.rsp % 16 == 8, lay.stk <= lay.rsp, zero_from(s.mem, lay.rsp + 8),
        forall|a: u64| #[trigger] s.mem.dom().contains(a), n * z <= WIT_BYTES, wit_lay(lay, ps, rk, lay.rsp), regs(hid(rk), ps, ps.len()) <= 6,
    ensures
        pointee_ok(s.mem, shared_ok(w, b, lay, 0), lay.rsp + 8, n * z, z as int),
        forall|k: int| 0 <= k < n ==> #[trigger] repr(w.m, e, Val::Int(0), mem_rd(s.mem, lay.rsp + 8), k * z, s.mem, shared_ok(w, b, lay, 0)),
{
    hide(ret_is);
    let a = lay.rsp + 8;
    lemma_elem(w.m, e, z);
    lemma_widths();
    assert(a % 16 == 0);
    if z == 1 {} else if z == 2 { assert(a % 2 == 0); } else if z == 4 { assert(a % 4 == 0); } else { assert(z == 8); assert(a % 8 == 0); }
    assert(a % (z as int) == 0);
    lemma_witness_clear(w, b, lay, ps, rk, lay.rsp, a, (n * z) as int, -1);
    assert((shared_ok(w, b, lay, 0))(a, (n * z) as int));
    assert forall|k: int| 0 <= k < n implies #[trigger] repr(w.m, e, Val::Int(0), mem_rd(s.mem, a), k * z, s.mem, shared_ok(w, b, lay, 0)) by {
        assert(0 <= k * z && k * z + z <= n * z) by (nonlinear_arith) requires 0 <= k < n, z > 0;
        lemma_rd_mem(s.mem, a, k * z, z as nat);
        lemma_zero(s.mem, a, wrap(a + k * z), z as nat);
        let it = int_ty(w.m, e)->Some_0;
        assert(0 < pow2(ctcore::sem::bits(it))) by { vstd::arithmetic::power2::lemma_pow2_pos(ctcore::sem::bits(it)); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_witness_arg(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        wit_at(v, slot, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs), lay.ptrs == wit_ptrs(hid(rk), ps, vs), hid(rk) == 1 ==> vs[0] == area_at(rsp),
        lay.rsp == rsp, lay.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8, zero_from(s.mem, rsp + 8),
        forall|a: u64| #[trigger] s.mem.dom().contains(a), cursor(w.m, b, b.arg_count as nat).1 == 0, wit_lay(lay, ps, rk, rsp),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    hide(reads);
    hide(holds);
    hide(own_at);
    hide(gprs);
    hide(arg_rep);
    hide(regs);
    hide(wit_ptrs);
    hide(wit_at);
    hide(ret_is);
    hide(cursor);
    if ps[j] is Int {
        lemma_witness_int(w, b, lay, s, ps, rk, vs, rsp, v, slot, j);
    } else if ps[j] is Zst {
        lemma_witness_zst(w, b, lay, s, ps, rk, vs, v, slot, j);
    } else if ps[j] is Val {
        lemma_witness_agg(w, b, lay, s, ps, rk, vs, rsp, v, slot, j);
    } else if ps[j] is At {
        crate::tv_entry_at::lemma_witness_at(w, b, lay, s, ps, rk, vs, rsp, v, slot, j);
    } else {
        lemma_witness_ref(w, b, lay, s, ps, rk, vs, rsp, v, slot, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_witness_agg(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        ps[j] is Val, wit_at(v, slot, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs),
        lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    hide(arg_rep);
    hide(ret_is);
    hide(cursor);
    hide(arg_places);
    let at = ps[j]->Val_at;
    assert(par_is(w.m, b, j, ps[j])) by { reveal(par_is_all); }
    assert forall|k: int| 0 <= k < ps.len() implies par_is(w.m, b, k, #[trigger] ps[k]) by { reveal(par_is_all); }
    lemma_val_is(w.m, b.locals@[j + 1].ty, at, ps[j]->Val_sh);
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    lemma_regs_mono(hid(rk), ps, (j + 1) as nat, ps.len());
    assert(regs(hid(rk), ps, (j + 1) as nat) == r + nregs(ps[j]));
    assert(s.gpr[arg_reg(r)] == vs[r as int]);
    assert(at is Two ==> s.gpr[arg_reg(r + 1)] == vs[r + 1int]);
    assert(lay.ptrs[j] =~= Seq::<u64>::empty());
    lemma_byte_words(w.m, strip_pat(w.m, b.locals@[j + 1].ty), at, vs[r as int], vs[r as int + 1]);
    lemma_agg_rep(w, b, lay, v, slot, j as nat, s, at, ps[j]->Val_sh, r);
}

#[verifier::spinoff_prover]
proof fn lemma_witness_zst(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, v: Val, slot: Val, j: int)
    requires 0 <= j < ps.len(), par_is_all(w.m, b, ps), ps[j] is Zst, lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    hide(repr);
    hide(shared_ok);
    reveal(par_is_all);
    assert(par_is(w.m, b, j, ps[j]));
    lemma_par_any(w.m, b, j, ps[j]);
    assert(lay.ptrs[j] =~= Seq::<u64>::empty());
}

/// `arg_rep` of an integer parameter, from its word.
proof fn lemma_arg_rep_int(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState, wj: u8, w0: u64)
    requires
        par_is(w.m, b, j as int, Par::Int(wj)), arg_places(w.m, b, j).len() == 1, word(s, arg_places(w.m, b, j)[0]) == w0,
        v == Val::Int(w0 as u128), w0 < pow2(wj as nat), lay.ptrs[j as int] == Seq::<u64>::empty(),
    ensures arg_rep(w, b, lay, v, slot, j, s),
{
    lemma_par(w.m, b, j as int, wj);
    lemma_widths();
    let n = nbytes(wj) as u8;
    lemma_reg_le(w0, n, n as nat, 0);
    assert(w0 < bmod(n));
    vstd::arithmetic::div_mod::lemma_small_mod(w0 as nat, bmod(n));
}

proof fn lemma_witness_int(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        ps[j] is Int, wit_at(v, slot, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs),
        lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    hide(arg_rep);
    hide(par_is);
    hide(ret_is);
    hide(arg_places);
    let wj = ps[j]->Int_0;
    assert(par_is(w.m, b, j, Par::Int(wj))) by { reveal(par_is_all); }
    assert forall|k: int| 0 <= k < ps.len() implies par_is(w.m, b, k, #[trigger] ps[k]) by { reveal(par_is_all); }
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    lemma_regs_mono(hid(rk), ps, (j + 1) as nat, ps.len());
    assert(regs(hid(rk), ps, (j + 1) as nat) == r + 1);
    let w0 = s.gpr[arg_reg(r)];
    assert(w0 == vs[r as int]);
    assert(lay.ptrs[j] =~= Seq::<u64>::empty());
    lemma_arg_rep_int(w, b, lay, v, slot, j as nat, s, wj, w0);
}

proof fn lemma_wit_ptrs(h: nat, ps: Seq<Par>, vs: Seq<u64>, j: int)
    requires 0 <= j < ps.len(), is_ref(ps[j]),
    ensures wit_ptrs(h, ps, vs)[j] == if ps[j] is Slice { seq![vs[regs(h, ps, j as nat) as int], vs[regs(h, ps, j as nat) + 1int]] }
        else { seq![vs[regs(h, ps, j as nat) as int]] },
{
}

proof fn lemma_ref_words(x: Par, w0: u64, w1: u64)
    requires is_ref(x), x is Array ==> w1 == 0,
    ensures ({
        let rd = value_rd(if x is Slice { Mode::Two(8, 8, 8) } else { Mode::One(8) }, w0, w1);
        rd_le(rd, 0, 8) == w0 && (x is Slice ==> rd_le(rd, 8, 8) == w1)
    }),
{
    if x is Slice {
        lemma_pair_le(w0, w1);
    } else {
        lemma_reg_le(w0, 8, 8, 0);
        vstd::arithmetic::div_mod::lemma_small_mod(w0 as nat, bmod(8));
    }
}

/// The two words of a parameter in the witness: its address, and a slice's length.
pub open spec fn wit_words(s: MState, x: Par, r: nat) -> (u64, u64) {
    (s.gpr[arg_reg(r)], if x is Slice { s.gpr[arg_reg(r + 1)] } else { 0 })
}

pub open spec fn ref_mode(x: Par) -> Mode { if x is Slice { Mode::Two(8, 8, 8) } else { Mode::One(8) } }

/// Where a shared reference of the witness is, and its words.
#[verifier::spinoff_prover]
proof fn lemma_witness_words(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        is_ref(ps[j]), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs), lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures
        ({
            let x = ps[j];
            let r = regs(hid(rk), ps, j as nat);
            let (w0, w1) = wit_words(s, x, r);
            let t = b.locals@[j + 1].ty;
            let at = arg_places(w.m, b, j as nat);
            &&& r + nregs(x) <= vs.len() && w0 == vs[r as int] && (x is Slice ==> w1 == vs[r + 1int])
            &&& strip_pat(w.m, t) == t && !is_mut_ref(w.m, t) && (rigid(w.m, t) matches Some(RigidTy::Ref(_, _, _)))
            &&& pass_mode(w.m, t) == Some(ref_mode(x))
            &&& x is Slice ==> at.len() == 2 && word(s, at[0]) == w0 && word(s, at[1]) == w1 && lay.ptrs[j] == seq![w0, w1]
            &&& !(x is Slice) ==> at.len() == 1 && word(s, at[0]) == w0 && lay.ptrs[j] == seq![w0]
        }),
{
    hide(ret_is);
    hide(par_is);
    hide(arg_places);
    hide(cursor);
    hide(wit_ptrs);
    let x = ps[j];
    assert(par_is(w.m, b, j, x)) by { reveal(par_is_all); }
    assert forall|k: int| 0 <= k < ps.len() implies par_is(w.m, b, k, #[trigger] ps[k]) by { reveal(par_is_all); }
    lemma_par_ref(w.m, b, j, x);
    lemma_at(w.m, b, ps, rk, j as nat);
    let r = regs(hid(rk), ps, j as nat);
    lemma_regs_mono(hid(rk), ps, (j + 1) as nat, ps.len());
    assert(regs(hid(rk), ps, (j + 1) as nat) == r + nregs(x));
    lemma_wit_ptrs(hid(rk), ps, vs, j);
    let (w0, w1) = wit_words(s, x, r);
    assert(w0 == vs[r as int]);
    if x is Slice {
        assert(w1 == vs[r + 1int]);
        assert(lay.ptrs[j] =~= seq![w0, w1]);
    } else {
        assert(lay.ptrs[j] =~= seq![w0]);
    }
}

/// The value of a shared reference of the witness is represented by its words.
#[verifier::spinoff_prover]
proof fn lemma_witness_repr(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int,
    w0: u64, w1: u64)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        is_ref(ps[j]), wit_at(v, slot, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), w0 == rsp + 8, ps[j] is Array ==> w1 == 0,
        ps[j] is Slice ==> w1 == vs[regs(hid(rk), ps, j as nat) + 1int], wit_lay(lay, ps, rk, rsp),
        lay.rsp == rsp, lay.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8,
        zero_from(s.mem, rsp + 8), forall|a: u64| #[trigger] s.mem.dom().contains(a),
    ensures repr(w.m, b.locals@[j + 1].ty, v, value_rd(ref_mode(ps[j]), w0, w1), 0, s.mem, shared_ok(w, b, lay, 0)),
{
    hide(reads);
    hide(holds);
    hide(clear);
    hide(own_at);
    hide(ret_is);
    hide(repr);
    hide(rd_le);
    hide(shared_ok);
    hide(value_rd);
    let x = ps[j];
    assert(par_is(w.m, b, j, x)) by { reveal(par_is_all); }
    lemma_par_ref(w.m, b, j, x);
    let t = b.locals@[j + 1].ty;
    let p = shared_to(w.m, t)->Some_0;
    let z = elem_bytes(x);
    let n: nat = if x is Slice { w1 as nat } else { x->Array_1 as nat };
    let rd = value_rd(ref_mode(x), w0, w1);
    lemma_ref_words(x, w0, w1);
    let e = elem_ty(w.m, p, x);
    assert(elem_is(w.m, e, z));
    assert(n * z <= WIT_BYTES);
    assert(v == zeros(n));
    lemma_witness_pointee(w, b, lay, s, ps, rk, e, z, n);
    lemma_ref_repr(w.m, t, p, x, rd, s.mem, shared_ok(w, b, lay, 0), w0 as int, rd_le(rd, 8, 8), n);
}

#[verifier::spinoff_prover]
proof fn lemma_witness_ref(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk), 0 <= j < ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6, b.arg_count == ps.len(), par_is_all(w.m, b, ps),
        is_ref(ps[j]), wit_at(v, slot, vs, ps[j], regs(hid(rk), ps, j as nat), rsp), vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs),
        lay.ptrs == wit_ptrs(hid(rk), ps, vs), hid(rk) == 1 ==> vs[0] == area_at(rsp), lay.rsp == rsp, lay.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8,
        zero_from(s.mem, rsp + 8), forall|a: u64| #[trigger] s.mem.dom().contains(a), cursor(w.m, b, b.arg_count as nat).1 == 0, wit_lay(lay, ps, rk, rsp),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    hide(reads);
    hide(holds);
    hide(arg_places);
    hide(cursor);
    hide(own_at);
    hide(repr);
    hide(shared_ok);
    hide(value_rd);
    hide(arg_rep);
    hide(ret_is);
    hide(pass_mode);
    let x = ps[j];
    let r = regs(hid(rk), ps, j as nat);
    let (w0, w1) = wit_words(s, x, r);
    lemma_witness_words(w, b, lay, s, ps, rk, vs, rsp, j);
    assert(w0 == rsp + 8);
    lemma_witness_repr(w, b, lay, s, ps, rk, vs, rsp, v, slot, j, w0, w1);
    lemma_arg_rep_ref(w, b, lay, v, slot, j as nat, s, ref_mode(x), w0, w1);
}

/// `arg_rep` of a shared reference parameter, from its words.
#[verifier::spinoff_prover]
proof fn lemma_arg_rep_ref(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState, md: Mode, w0: u64, w1: u64)
    requires
        ({
            let t = b.locals@[j + 1int].ty;
            let at = arg_places(w.m, b, j);
            &&& strip_pat(w.m, t) == t && !is_mut_ref(w.m, t) && (rigid(w.m, t) matches Some(RigidTy::Ref(_, _, _)))
            &&& pass_mode(w.m, t) == Some(md)
            &&& md == Mode::Two(8, 8, 8) && at.len() == 2 && word(s, at[0]) == w0 && word(s, at[1]) == w1 && lay.ptrs[j as int] == seq![w0, w1]
                || md == Mode::One(8) && at.len() == 1 && word(s, at[0]) == w0 && w1 == 0 && lay.ptrs[j as int] == seq![w0]
        }),
        cursor(w.m, b, b.arg_count as nat).1 == 0,
        repr(w.m, b.locals@[j + 1int].ty, v, value_rd(md, w0, w1), 0, s.mem, shared_ok(w, b, lay, 0)),
    ensures arg_rep(w, b, lay, v, slot, j, s),
{
    hide(cursor);
    hide(arg_places);
    hide(repr);
    hide(shared_ok);
    hide(value_rd);
}

/// `repr` of a reference to zeros, from what the region and the elements satisfy.
proof fn lemma_ref_repr(m: MirCrate, t: Ty, p: Ty, x: Par, rd: spec_fn(int) -> u8, mem: Map<u64, u8>, ok: spec_fn(int, int) -> bool,
    a: int, len: nat, n: nat)
    requires
        is_ref(x), shared_to(m, t) == Some(p), strip_pat(m, t) == t, strip_pat(m, p) == p,
        size_of(m, t, tfuel(m)) == Some(if x is Slice { 16nat } else { 8nat }),
        x matches Par::Slice(z) ==> rigid(m, p) matches Some(RigidTy::Slice(e)) && elem_is(m, e, z) && len == n,
        x matches Par::Array(z, c) ==> n == c && c > 0 && (rigid(m, p) matches Some(RigidTy::Array(e, k)) && elem_is(m, e, z) && const_usize(m, k.id) == Some(c)),
        a == rd_le(rd, 0, 8), len == rd_le(rd, 8, 8), n <= u64::MAX,
        pointee_ok(mem, ok, a, n * elem_bytes(x), elem_bytes(x) as int),
        forall|k: int| 0 <= k < n ==> #[trigger] repr(m, elem_ty(m, p, x),
            Val::Int(0), mem_rd(mem, a), k * elem_bytes(x), mem, ok),
    ensures repr(m, t, zeros(n), rd, 0, mem, ok),
{
    let z = elem_bytes(x);
    let e = elem_ty(m, p, x);
    lemma_elem(m, e, z);
    let zs = zeros(n)->Shr_0->Arr_0;
    assert(zs.len() == n && forall|k: int| 0 <= k < n ==> #[trigger] zs[k] == Val::Int(0));
    let inner = Val::Arr(zs);
    assert(zeros(n) == Val::Shr(Box::new(inner)));
    assert forall|k: int| 0 <= k < zs.len() implies repr(m, e, #[trigger] zs[k], mem_rd(mem, a), k * z, mem, ok) by {
        assert(zs[k] == Val::Int(0));
    }
    if x is Array {
        let c = x->Array_1;
        assert(z * c > 0) by (nonlinear_arith) requires z > 0, c > 0;
        lemma_array_size(m, p, z, c);
        assert(fat(m, p) == Some(false));
        assert forall|k: int| 0 <= k < zs.len() implies repr(m, e, #[trigger] zs[k], mem_rd(mem, a), 0 + k * z, mem, ok) by {
            assert(zs[k] == Val::Int(0));
        }
        assert(repr(m, p, inner, mem_rd(mem, a), 0, mem, ok));
    }
    if x is Slice {
        assert(n * z == zs.len() * (z as int));
        assert(pointee_ok(mem, ok, a, zs.len() * (z as int), z as int));
        assert(rigid(m, p) == Some(RigidTy::Slice(e)));
        assert(size_of(m, e, tfuel(m)) == Some(z as nat));
        assert(align_of(m, e, tfuel(m)) == Some(z as nat));
    } else {
        let c = x->Array_1;
        assert(n * z == (z as nat * c as nat) as int) by (nonlinear_arith) requires n == c, z >= 0, c >= 0;
    }
    assert(pointee_repr(m, p, inner, a, len, mem, ok, ok));
}

#[verifier::spinoff_prover]
proof fn lemma_witness_rel(w: World, sym: u64, i: nat, lay: Layout, s: MState, b: Body, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64,
    args: Seq<Val>, sl: Seq<Val>)
    requires
        inst_body(w.m, i) == Some(b), b.spread_arg is None, b.arg_count == ps.len(), ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6,
        ps.len() < b.locals@.len(), ret_is(w.m, b, rk), par_is_all(w.m, b, ps), vals_are(hid(rk), args, sl, vs, ps, rsp), sl.len() == ps.len(),
        state_ok(s), loaded(w.img, lay.base, s), s.rip == wrap(lay.base + sym), lay.rsp == s.gpr[4], !s.df, s.gpr == gprs(rsp, vs),
        lay.rsp == rsp, lay.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8, zero_from(s.mem, rsp + 8),
        forall|a: u64| #[trigger] s.mem.dom().contains(a), forall|a: u64| a >= rsp ==> #[trigger] s.wr.contains(a), below(w.img, (rsp - lay.stk) as u64), lay.base == 0,
        lay.ret == le_bytes(s.mem, s.gpr[4], 8), stack_ok(w.img, lay, 0, s), lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures entry_rel(w, i, sym, lay, args, sl, s),
{
    hide(ret_is);
    hide(arg_rep);
    hide(cursor);
    hide(regs);
    hide(wit_ptrs);
    hide(wit_at);
    hide(shared_ok);
    hide(owned_ok);
    hide(ret_area);
    reveal(vals_are);
    assert(lay.ptrs.len() == ps.len() + 1) by { reveal(wit_ptrs); }
    lemma_witness_ret(w, b, lay, s, ps, rk, vs, rsp);
    lemma_wit_lay(lay, ps, rk, vs, rsp, args, sl);
    assert forall|j: int| 0 <= j < b.arg_count implies pass_mode(w.m, (#[trigger] b.locals@[j + 1]).ty) is Some by {
        reveal(par_is_all);
        assert(par_is(w.m, b, j, ps[j]));
        lemma_par_any(w.m, b, j, ps[j]);
    }
    assert forall|j: int| 0 <= j < b.arg_count implies arg_rep(w, b, lay, #[trigger] args[j], sl[j], j as nat, s) by {
        lemma_witness_arg(w, b, lay, s, ps, rk, vs, rsp, args[j], sl[j], j);
    }
    assert forall|k: int| 0 <= k <= b.arg_count implies #[trigger] owned_ok(w, b, lay, 0, s, k) by {
        lemma_witness_excl(w, b, lay, ps, rk, k);
        if k == ps.len() && rk.at is Area || k < ps.len() && is_own(ps[k]) { lemma_witness_owned(w, b, lay, s, ps, rk, rsp, k); } else { reveal(owned_ok); }
    }
}

proof fn lemma_wit_lay(lay: Layout, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64, args: Seq<Val>, sl: Seq<Val>)
    requires vals_are(hid(rk), args, sl, vs, ps, rsp), lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures wit_lay(lay, ps, rk, rsp),
{
    reveal(vals_are);
    reveal(wit_lay);
    assert forall|j: int| 0 <= j < ps.len() && is_own(#[trigger] ps[j]) implies lay.ptrs[j][0] == own_at(rsp, regs(hid(rk), ps, j as nat)) by {
        assert(wit_at(args[j], sl[j], vs, ps[j], regs(hid(rk), ps, j as nat), rsp));
    }
}

/// The witness's result area and copies are the callee's.
proof fn lemma_witness_owned(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, rsp: u64, k: int)
    requires
        ret_is(w.m, b, rk), k == ps.len() && rk.at is Area || 0 <= k < ps.len() && is_own(ps[k]), b.arg_count == ps.len(), ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6,
        par_is_all(w.m, b, ps), wit_lay(lay, ps, rk, rsp),
        lay.rsp == rsp, lay.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, forall|a: u64| a >= rsp ==> #[trigger] s.wr.contains(a),
        below(w.img, (rsp - lay.stk) as u64), lay.base == 0,
    ensures owned_ok(w, b, lay, 0, s, k),
{
    lemma_witness_excl(w, b, lay, ps, rk, k);
    reveal(wit_lay);
    let a = lay.ptrs[k][0] as int;
    let z = if k == ps.len() { rk.z as int } else { ps[k]->At_z as int };
    if k < ps.len() {
        reveal(par_is_all);
        assert(par_is(w.m, b, k, ps[k]));
        crate::tv_entry_at::lemma_at_is(w.m, b.locals@[k + 1].ty, ps[k]->At_z, ps[k]->At_sh, ps[k]->At_k);
        lemma_regs_mono(hid(rk), ps, (k + 1) as nat, ps.len());
        assert(regs(hid(rk), ps, (k + 1) as nat) == regs(hid(rk), ps, k as nat) + 1);
    }
    assert(rsp + 8 + WIT_BYTES <= a && a + z <= u64::MAX);
    assert forall|i: int| 0 <= i < z implies s.wr.contains(#[trigger] wrap(a + i)) by { assert(wrap(a + i) == a + i); }
    lemma_witness_clear(w, b, lay, ps, rk, rsp, a, z, k);
}

proof fn lemma_witness_ret(w: World, b: Body, lay: Layout, s: MState, ps: Seq<Par>, rk: RK, vs: Seq<u64>, rsp: u64)
    requires
        vs.len() == regs(hid(rk), ps, ps.len()), s.gpr == gprs(rsp, vs), hid(rk) == 1 ==> vs[0] == area_at(rsp), rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8,
        forall|a: u64| #[trigger] s.mem.dom().contains(a),
        ret_is(w.m, b, rk), par_is_all(w.m, b, ps), ps.len() <= 6, regs(hid(rk), ps, ps.len()) <= 6,
        b.arg_count == ps.len(), lay.ptrs == wit_ptrs(hid(rk), ps, vs),
    ensures
        ret_mode(w.m, b.locals@[0].ty) is Some, ret_area(w, b, lay, s), cursor(w.m, b, b.arg_count as nat).1 == 0,
{
    hide(cursor);
    assert forall|k: int| 0 <= k < ps.len() implies par_is(w.m, b, k, #[trigger] ps[k]) by { reveal(par_is_all); }
    lemma_cursor(w.m, b, ps, rk, ps.len());
    if rk.at is Area {
        lemma_regs_mono(1, ps, 0, ps.len());
        assert(regs(1, ps, 0) == 1);
        let a = area_at(rsp);
        assert(s.gpr[7] == a);
        assert(lay.ptrs[ps.len() as int] =~= seq![s.gpr[7]]);
        lemma_area_align(rsp, align_of(w.m, b.locals@[0].ty, tfuel(w.m))->Some_0 as int);
    } else {
        assert(lay.ptrs[ps.len() as int] =~= Seq::<u64>::empty());
    }
}

proof fn lemma_area_align(rsp: u64, al: int)
    requires rsp % 16 == 8, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, al == 1 || al == 2 || al == 4 || al == 8 || al == 16,
    ensures area_at(rsp) as int % al == 0,
{
    let a = area_at(rsp) as int;
    assert(a % 16 == 0);
    if al == 1 {} else if al == 2 { assert(a % 2 == 0); } else if al == 4 { assert(a % 4 == 0); } else if al == 8 { assert(a % 8 == 0); }
}

proof fn lemma_witness_stack(img: Image, sym: u64, lay: Layout, s: MState)
    requires
        crate::mem_img::img_ok(img), s.mem == state0(img, sym).mem, s.wr == state0(img, sym).wr, lay.base == 0,
        lay.stk <= lay.rsp, lay.rsp + 8 <= u64::MAX, lay.rsp % 16 == 8, below(img, (lay.rsp - lay.stk) as u64),
    ensures stack_ok(img, lay, 0, s),
{
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    lemma_state0(img, sym);
    let lo = (lay.rsp - lay.stk) as u64;
    assert forall|k: int| 0 <= k < lay.stk implies s.wr.contains(#[trigger] wrap(lo + k)) by {
        let a = wrap(lo + k);
        assert(a == lo + k);
        assert(!hit(img, a));
    }
    assert forall|k: int| 0 <= k < lay.stk + 8 implies s.mem.dom().contains(#[trigger] wrap(lo + k)) by {
        assert(state0(img, sym).mem.dom().contains(wrap(lo + k)));
    }
}

/// `n` zeros, as the run takes them.
fn x_zeros(n: u64) -> (v: CVal)
    ensures cv(v) == Val::Arr(Seq::new(n as nat, |i: int| Val::Int(0))),
{
    let mut xs: Vec<CVal> = Vec::new();
    let mut k: u64 = 0;
    while k < n
        invariant k <= n, xs@.len() == k, forall|i: int| 0 <= i < k ==> cv(#[trigger] xs@[i]) == Val::Int(0),
        decreases n - k,
    {
        let z = CVal::Int(0);
        proof { lemma_cv(z); }
        xs.push(z);
        k += 1;
    }
    let v = CVal::Arr(xs);
    proof {
        lemma_cv(v);
        assert(cvs(xs@) =~= Seq::new(n as nat, |i: int| Val::Int(0)));
    }
    v
}

fn x_ref(n: u64) -> (v: CVal)
    ensures cv(v) == zeros(n as nat),
{
    let v = CVal::Shr(Box::new(x_zeros(n)));
    proof { lemma_cv(v); }
    v
}

/// One parameter: the ints cut from `c`, a slice of `len` zeros, its pointee at `rsp + 8`.
fn x_val(m: &MirCrate, tb: &Tabs, t: Ty, x: &Par, c: u64, len: u64, rsp: u64) -> (o: Option<(CVal, CVal, u64, u64)>)
    requires
        tabs_ok(*m, *tb), par_ok(*x),
        *x matches Par::Int(w) ==> w == 1 || w == 8 || w == 16 || w == 32 || w == 64,
        *x matches Par::Slice(z) ==> z <= 8, *x matches Par::Array(z, _) ==> z <= 8,
        len <= 512, rsp + 8 <= u64::MAX,
    ensures
        o matches Some((v, u, a, b)) ==> forall|vs: Seq<u64>, r: nat| vs.len() >= r + nregs(*x) && (nregs(*x) > 0 ==> vs[r as int] == if is_own(*x) { own_at(rsp, r) } else { a }) && (nregs(*x) == 2 ==> vs[r as int + 1] == b)
            ==> #[trigger] wit_at(cv(v), cv(u), vs, *x, r, rsp),
{
    proof { lemma_widths(); }
    match x {
        Par::Int(w) => {
            let w = *w;
            let n: u64 = if w == 1 { c % 2 } else if w == 8 { c % 0x100 } else if w == 16 { c % 0x1_0000 } else if w == 32 { c % 0x1_0000_0000 } else { c };
            let v = CVal::Int(n as u128);
            proof { lemma_cv(v); }
            Some((v, CVal::Unit, n, 0))
        },
        Par::Slice(z) => {
            let z = *z;
            assert(len * z <= 4096) by (nonlinear_arith) requires len <= 512, z <= 8;
            Some((x_ref(len), CVal::Unit, rsp + 8, len))
        },
        Par::Zst => match e_ul_val(m, tb, t) { Ok(v) => Some((v, CVal::Unit, 0, 0)), Err(_) => None },
        Par::Val { at, sh } => {
            let (b0, b1) = match at { RM::One(n) => (*n == 1, false), RM::Two(n0, _, n1) => (*n0 == 1, *n1 == 1), _ => (false, false) };
            let (c0, c1) = (if b0 { c % 0x100 } else { c }, if b1 { c % 0x100 } else { c });
            match x_reg_read(*at, sh, c0, c1) { Some(v) => Some((v, CVal::Unit, c0, c1)), None => None }
        },
        Par::At { sh, k, .. } => match x_read(sh, Src::Zero, 0) {
            Some(v) => match k {
                AtK::Own => Some((v, CVal::Unit, 0, 0)),
                AtK::Mut => Some((CVal::Mut(CLoc { root: CRoot::Slot(0), path: Vec::new() }), v, 0, 0)),
                AtK::Shr => {
                    let ghost u = cv(v);
                    let v = CVal::Shr(Box::new(v));
                    proof { lemma_cv(v); assert(cv(v) == Val::Shr(Box::new(u))); }
                    Some((v, CVal::Unit, rsp + 8, 0))
                },
            },
            None => None,
        },
        Par::Array(z, n) => {
            let (z, n) = (*z, *n);
            if n > 512 { return None; }
            assert(n * z <= 4096) by (nonlinear_arith) requires n <= 512, z <= 8;
            Some((x_ref(n), CVal::Unit, rsp + 8, 0))
        },
    }
}

pub open spec fn pars_ok(ps: Seq<Par>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> match #[trigger] ps[j] {
        Par::Int(w) => w == 1 || w == 8 || w == 16 || w == 32 || w == 64,
        Par::Slice(z) => z <= 8,
        Par::Array(z, _) => z <= 8,
        Par::Zst => true,
        Par::Val { .. } => par_ok(ps[j]),
        Par::At { .. } => true,
    }
}

/// The arguments, the slots and the registers of one try.
fn x_vals(m: &MirCrate, tb: &Tabs, b: &Body, ps: &Vec<Par>, c: u64, len: u64, rsp: u64, Ghost(h): Ghost<nat>) -> (o: Option<(Vec<CVal>, Vec<CVal>, Ghost<Seq<u64>>)>)
    requires h <= 1, tabs_ok(*m, *tb), ps@.len() < b.locals@.len(), pars_ok(ps@), len <= 512, rsp + 8 <= u64::MAX, ps@.len() <= 6,
    ensures
        o matches Some((args, slots, vs)) ==> {
            &&& args@.len() == ps@.len() && slots@.len() == ps@.len() && vals_are(h, cvs(args@), cvs(slots@), vs@, ps@, rsp)
        },
{
    let mut args: Vec<CVal> = Vec::new();
    let mut slots: Vec<CVal> = Vec::new();
    let ghost mut vs: Seq<u64> = if h == 1 { seq![area_at(rsp)] } else { Seq::empty() };
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            tabs_ok(*m, *tb), ps@.len() < b.locals@.len(), pars_ok(ps@), len <= 512, rsp + 8 <= u64::MAX, j <= ps@.len(), args@.len() == j, slots@.len() == j,
            vs.len() == regs(h, ps@, j as nat), h <= 1, h == 1 ==> vs.len() > 0 && vs[0] == area_at(rsp),
            forall|k: int| 0 <= k < j ==> wit_at(cv(#[trigger] args@[k]), cv(slots@[k]), vs, ps@[k], regs(h, ps@, k as nat), rsp),
        decreases ps.len() - j,
    {
        let x = &ps[j];
        let (v, u, a, d) = match x_val(m, tb, b.locals[j + 1].ty, x, c, len, rsp) { Some(o) => o, None => return None };
        proof {
            let old_vs = vs;
            vs = if nregs(*x) == 2 { vs.push(a).push(d) } else if nregs(*x) == 0 { vs } else if is_own(*x) { vs.push(own_at(rsp, vs.len())) } else { vs.push(a) };
            assert(regs(h, ps@, (j + 1) as nat) == regs(h, ps@, j as nat) + nregs(*x));
            assert(wit_at(cv(v), cv(u), vs, *x, regs(h, ps@, j as nat), rsp));
            assert forall|k: int| 0 <= k < j implies wit_at(cv(#[trigger] args@[k]), cv(slots@[k]), vs, ps@[k], regs(h, ps@, k as nat), rsp) by {
                lemma_regs_mono(h, ps@, (k + 1) as nat, j as nat);
                assert(regs(h, ps@, (k + 1) as nat) == regs(h, ps@, k as nat) + nregs(ps@[k]));
                lemma_wit_push(cv(args@[k]), cv(slots@[k]), old_vs, vs, ps@[k], regs(h, ps@, k as nat), rsp);
            }
        }
        args.push(v);
        slots.push(u);
        j += 1;
    }
    proof {
        reveal(vals_are);
        assert forall|k: int| 0 <= k < ps@.len() implies wit_at(#[trigger] cvs(args@)[k], cvs(slots@)[k], vs, ps@[k], regs(h, ps@, k as nat), rsp) by {
            assert(wit_at(cv(args@[k]), cv(slots@[k]), vs, ps@[k], regs(h, ps@, k as nat), rsp));
        }
    }
    Some((args, slots, Ghost(vs)))
}

proof fn lemma_wit_push(v: Val, slot: Val, a: Seq<u64>, b: Seq<u64>, x: Par, r: nat, rsp: u64)
    requires wit_at(v, slot, a, x, r, rsp), r + nregs(x) <= a.len() <= b.len(), forall|k: int| 0 <= k < a.len() ==> a[k] == #[trigger] b[k],
    ensures wit_at(v, slot, b, x, r, rsp),
{
    if nregs(x) > 0 { assert(a[r as int] == b[r as int]); }
    if nregs(x) == 2 { assert(a[r as int + 1] == b[r as int + 1]); }
}

/// `insts[i]` is in the subset: `lower` accepts it as a root.
fn x_in_subset(m: &MirCrate, pol: &Policy, i: usize) -> (r: bool)
    ensures r ==> in_subset(*m, cpol(*pol), i as nat),
{
    if i >= m.insts.len() { return false; }
    let mut keys: Keys = Vec::new();
    let (p, infos) = match lower(m, pol, m.insts[i].key.as_slice(), &mut keys) { Ok(x) => x, Err(_) => return false };
    let mut g: usize = 0;
    while g < infos.len()
        invariant g <= infos@.len(), lowers(*m, *pol, m.insts@[i as int].key@, p, infos@), i < m.insts@.len(),
        decreases infos.len() - g,
    {
        if infos[g].inst == i {
            proof { theorem_lowers_in_subset(*m, *pol, m.insts@[i as int].key@, p, infos@, g as int); }
            return true;
        }
        g += 1;
    }
    false
}

/// The `k`th value tried for every int.
fn x_try(k: usize) -> u64 {
    if k == 0 { 0 } else if k == 1 { 1 } else if k == 2 { 2 } else if k == 3 { 63 } else if k == 4 { 64 } else if k == 5 { 8 }
    else if k == 6 { 16 } else if k == 7 { 255 } else if k == 8 { 1024 } else { 0x1_0000 }
}

/// The `k`th length tried for every slice.
fn x_len(k: usize) -> (n: u64)
    ensures n <= 512,
{
    if k == 0 { 64 } else if k == 1 { 0 } else if k == 2 { 8 } else if k == 3 { 1 } else { 512 }
}

/// `insts[r.inst]` is in the subset, and some call of `r` completes: found by running the MIR on a few argument lists.
pub fn sat_row(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Row) -> (ok: bool)
    requires tabs_ok(*m, *tb),
    ensures ok ==> in_subset(*m, cpol(*pol), r.inst as nat) && forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) ==> #[trigger] entry_sat(w, *r),
{
    if !img_ok_x(img) { return false; }
    let (ps, rk) = match x_sig(m, tb, r.inst) { Some(x) => x, None => return false };
    let rsp = match x_rsp(img, r.stk) { Some(x) => x, None => return false };
    if rsp > u64::MAX - 8 - 8 * WIT_BYTES { return false; }
    if !x_in_subset(m, pol, r.inst) { return false; }
    let b = match t_inst_body(m, tb, r.inst) { Some(b) => b, None => return false };
    proof {
        assert forall|j: int| 0 <= j < ps@.len() implies match #[trigger] ps@[j] {
            Par::Int(w) => w == 1 || w == 8 || w == 16 || w == 32 || w == 64,
            Par::Slice(z) => z <= 8,
            Par::Array(z, _) => z <= 8,
            Par::Zst => true,
            Par::Val { .. } => par_ok(ps@[j]),
            Par::At { .. } => true,
        } by {
            assert(par_is(*m, *b, j, ps@[j]));
        }
    }
    let mut k: usize = 0;
    while k < 50
        invariant
            tabs_ok(*m, *tb), crate::mem_img::img_ok(*img), sig_is(*m, r.inst as nat, ps@, rk), in_subset(*m, cpol(*pol), r.inst as nat),
            r.stk <= rsp, rsp + 8 + 8 * WIT_BYTES <= u64::MAX, rsp % 16 == 8, below(*img, (rsp - r.stk) as u64), k <= 50, pars_ok(ps@), ps@.len() < b.locals@.len(),
        decreases 50 - k,
    {
        if let Some((args, slots, gvs)) = x_vals(m, tb, b, &ps, x_try(k % 10), x_len(k / 10), rsp, Ghost(hid(rk))) {
            let ghost vs = gvs@;
            if x_wt_args(m, tb, r.inst, &args, &slots) {
                match mir_eval(m, tb, pol, r.inst, &args, &slots, 100_000) {
                    Ev::Done(_, _) => {
                        proof {
                            let (a, sl) = (cvs(args@), cvs(slots@));
                            assert forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) implies #[trigger] entry_sat(w, *r) by {
                                let x = lemma_witness(w, *r, ps@, rk, vs, rsp, a, sl);
                                assert(entry(w, *r, x.0, x.1, a, sl, x.2));
                                assert(mir_out(w, *r, a, sl, 100_000) is Done);
                            }
                        }
                        return true;
                    },
                    _ => {},
                }
            }
        }
        k += 1;
    }
    false
}

} // verus!
