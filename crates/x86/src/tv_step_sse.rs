//! The SSE instructions of `tv_step_ext`, a register as a pair of terms (`tv_xmm`). MOVAPS, MOVDQA, MOVUPS, MOVDQU: between registers, from
//! the stack frame, a region or the image's constants, to the stack frame; the aligned two only at `rsp + c` for a `c` that is a multiple of
//! 16 less 8 at entry, or at a multiple of 16 in an image at fixed addresses.
//! PXOR, XORPS, PAND, POR of two registers; `x ^ x` is 0 whatever `x` holds. MOVD and MOVQ into a register from a general one, from
//! the stack frame or a region, and out to a general one or the stack frame. Lanes narrower than eight bytes are refused: the shipped
//! verified crates have none once LLVM's vectorisers are off (docs/x86/design.md §8).
use crate::abi::Layout;
use crate::grp_sse::*;
#[cfg(verus_keep_ghost)]
use crate::grp_sse_val::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
#[cfg(verus_keep_ghost)]
use crate::tv_step::rebased;
use crate::tv_step::Go;
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_cc::lemma_on;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_wide::*;
use crate::tv_xmm::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The event of one 16-byte access, a read or a write.
fn ev16(wr: bool, ad: Option<usize>, Ghost(ns): Ghost<Seq<Node>>) -> (r: Vec<SL>)
    requires ad matches Some(a) ==> a < ns.len(),
    ensures
        sls_in(ns, r@),
        forall|q: Rho| #[trigger] sl_vals(ns, q, r@) == (match ad {
            Some(a) => seq![if wr { Leak::Wr(val(ns, q, a), 16) } else { Leak::Rd(val(ns, q, a), 16) }],
            None => Seq::<Leak>::empty(),
        }),
{
    let mut v: Vec<SL> = Vec::new();
    if let Some(a) = ad {
        v.push(if wr { SL::Wr(a, 16) } else { SL::Rd(a, 16) });
    }
    proof {
        assert forall|q: Rho| #[trigger] sl_vals(ns, q, v@) == (match ad {
            Some(a) => seq![if wr { Leak::Wr(val(ns, q, a), 16) } else { Leak::Rd(val(ns, q, a), 16) }],
            None => Seq::<Leak>::empty(),
        }) by {
            assert(sl_vals(ns, q, v@) =~= (match ad {
                Some(a) => seq![if wr { Leak::Wr(val(ns, q, a), 16) } else { Leak::Rd(val(ns, q, a), 16) }],
                None => Seq::<Leak>::empty(),
            }));
        }
    }
    v
}

/// What a move or a logic operation puts in its register: `d` its old value, `v` the source's.
pub open spec fn x_res(op: Sse, d: u128, v: u128) -> u128 {
    match op { Sse::Pxor | Sse::Xorps => d ^ v, Sse::Pand => d & v, Sse::Por => d | v, _ => v }
}

/// The logic operations.
pub open spec fn x_logic(op: Sse) -> bool { op is Pxor || op is Xorps || op is Pand || op is Por }

pub open spec fn x_move(op: Sse) -> bool { op is Movaps || op is Movdqa || op is Movups || op is Movdqu }

/// The forms that fault on an address that is no multiple of 16.
pub open spec fn x_al(op: Sse) -> bool { !(op is Movups || op is Movdqu) }

/// The new value of a register: the source `p`, or the operation on the old value and `p`.
fn x_val(a: &mut Arena, op: Sse, d: Xm, p: (usize, usize)) -> (r: Option<(usize, usize)>)
    requires
        old(a).wf(), x_move(op) || x_logic(op), old(a).has(p.0), old(a).has(p.1), d matches Some((l, h)) ==> old(a).has(l) && old(a).has(h),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> final(a).has(z.0) && final(a).has(z.1) && (x_logic(op) ==> d is Some)
            && forall|q: Rho| #[trigger] wval(final(a).ns@, q, z) == x_res(op, if d is Some { wval(old(a).ns@, q, d->Some_0) } else { 0 }, wval(old(a).ns@, q, p)),
{
    let ghost a0 = *a;
    let (o, d) = match op {
        Sse::Pxor | Sse::Xorps => (Op::Xor, d?),
        Sse::Pand => (Op::And, d?),
        Sse::Por => (Op::Or, d?),
        _ => { proof { lemma_ext(a0, a0); } return Some(p); },
    };
    let z = w_bits(a, o, d, p);
    proof {
        assert forall|q: Rho| #[trigger] wval(a.ns@, q, z) == x_res(op, wval(a0.ns@, q, d), wval(a0.ns@, q, p)) by {
            lemma_wbits(val(a0.ns@, q, d.0), val(a0.ns@, q, d.1), val(a0.ns@, q, p.0), val(a0.ns@, q, p.1));
        }
    }
    Some(z)
}

/// `exec_sse` of a move into a register.
#[verifier::spinoff_prover]
proof fn lemma_exec_mv(fs: u64, op: Sse, ps: PsKind, x: u8, src: Opnd, imm: u8, s: MState, v: u128, lk: Seq<Leak>)
    requires x_move(op), !x_logic(op), x < 16, sse_src128(s, src, x_al(op)) == Some((v, lk)),
    ensures exec_instr(fs, Instr::Sse { op, ps, dst: Opnd::Xmm(x), src, imm }, s) == Some((set_xmm(s, x, x_res(op, s.xmm[x as int], v)), lk)),
{
    hide(sse_src128);
    reveal(exec_instr);
}

/// `exec_sse` of a logic operation into a register.
#[verifier::spinoff_prover]
proof fn lemma_exec_lg(fs: u64, op: Sse, ps: PsKind, x: u8, src: Opnd, imm: u8, s: MState, v: u128, lk: Seq<Leak>)
    requires x_logic(op), x < 16, sse_src128(s, src, x_al(op)) == Some((v, lk)),
    ensures exec_instr(fs, Instr::Sse { op, ps, dst: Opnd::Xmm(x), src, imm }, s) == Some((set_xmm(s, x, x_res(op, s.xmm[x as int], v)), lk)),
{
    hide(sse_src128);
    reveal(exec_instr);
}

/// `exec_sse` of either.
proof fn lemma_exec_x(fs: u64, op: Sse, ps: PsKind, x: u8, src: Opnd, imm: u8, s: MState, v: u128, lk: Seq<Leak>)
    requires x_move(op) || x_logic(op), x < 16, sse_src128(s, src, x_al(op)) == Some((v, lk)),
    ensures exec_instr(fs, Instr::Sse { op, ps, dst: Opnd::Xmm(x), src, imm }, s) == Some((set_xmm(s, x, x_res(op, s.xmm[x as int], v)), lk)),
{
    if x_logic(op) { lemma_exec_lg(fs, op, ps, x, src, imm, s, v, lk); } else { lemma_exec_mv(fs, op, ps, x, src, imm, s, v, lk); }
}

/// The address the next instruction's operands count from.
proof fn lemma_next_rip(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState, l: u64)
    requires pre(ns, q, lay, s0, m, stk, s), m.pc + l <= u64::MAX,
    ensures wrap(s.rip + l) == wrap(lay.base + (m.pc + l) as u64),
{
    reveal(mrel);
    lemma_add_wrap_l(lay.base + m.pc, l as int);
}

/// A move or logic operation into register `x`.
#[verifier::spinoff_prover]
fn sym_into(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Sse, ps: PsKind, x: u8, src: Opnd, imm: u8, l: u64)
    -> (r: Option<Vec<SL>>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some(ev) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Sse { op, ps, dst: Opnd::Xmm(x), src, imm },
            l as nat, None, ev@),
{
    let logic = matches!(op, Sse::Pxor | Sse::Xorps | Sse::Pand | Sse::Por);
    if !logic && !matches!(op, Sse::Movaps | Sse::Movdqa | Sse::Movups | Sse::Movdqu) || x >= 16 { return None; }
    let al = !matches!(op, Sse::Movups | Sse::Movdqu);
    let ghost i = Instr::Sse { op, ps, dst: Opnd::Xmm(x), src, imm };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let same = match src { Opnd::Xmm(y) => y == x, _ => false };
    let zero = same && matches!(op, Sse::Pxor | Sse::Xorps);
    let (p, ad) = if zero {
        let z = konst(a, 0);
        ((z, z), None)
    } else {
        match src {
            Opnd::Xmm(y) => { proof { lemma_ext(a0, a0); } (x_get(m, y, Ghost(a0.ns@), Ghost(stk))?, None) },
            Opnd::Mem(mm) => { let (p, ad) = if mm.rip { x_load_ro(a, stk, gs, fs, m, mm, m.pc + l, al)? } else { x_load(a, stk, gs, fs, m, mm, al)? }; (p, Some(ad)) },
            _ => return None,
        }
    };
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let z = if zero { p } else { let d = if logic { x_get(m, x, Ghost(a1.ns@), Ghost(stk)) } else { None }; x_val(a, op, d, p)? };
    let ghost a2 = *a;
    proof {
        if zero { lemma_ext(a1, a1); }
        lemma_ext(a1, a2);
        lemma_ext_trans(a0, a1, a2);
        lemma_rel_ext(a0, a2, stk, m0);
    }
    x_set(m, x, z, Ghost(a2.ns@), Ghost(stk));
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let ev = ev16(false, ad, Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1) && rel(a2.ns@, q, lay, s0, m0, stk, s1));
            lemma_next_rip(a0.ns@, q, lay, s0, m0, stk, s, l);
            let d = s1.xmm[x as int];
            let lk = match ad { Some(t) => seq![Leak::Rd(val(a.ns@, q, t), 16)], None => Seq::<Leak>::empty() };
            let v = if zero { d } else { wval(a1.ns@, q, p) };
            assert(sse_src128(s1, src, al) == Some((v, lk))) by {
                if let Some(t) = ad { assert(a1.has(t)); lemma_ext_val(a1, *a, q, t); }
            }
            lemma_exec_x(lay.fs, op, ps, x, src, imm, s1, v, lk);
            let w = x_res(op, d, v);
            assert(w == wval(a2.ns@, q, z)) by {
                if zero { assert(d ^ d == 0u128) by (bit_vector); assert(wide(0, 0) == 0); }
            }
            let s3 = set_xmm(s1, x, w);
            assert(rel(a.ns@, q, lay, s0, m1, stk, s3));
            assert(sl_vals(a.ns@, q, ev@) == lk);
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some(ev)
}

/// A move of register `y` to memory: the stack frame, or where the run may write.
#[verifier::spinoff_prover]
fn sym_out(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Sse, ps: PsKind, mm: Mem, y: u8,
    imm: u8, l: u64) -> (r: Option<Vec<SL>>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX, facts_in(old(a).ns@, fs@),
    ensures
        r matches Some(ev) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Sse { op, ps, dst: Opnd::Mem(mm), src: Opnd::Xmm(y), imm },
            l as nat, None, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(write_mem);
    hide(ea);
    hide(sl_vals);
    if !matches!(op, Sse::Movaps | Sse::Movdqa | Sse::Movups | Sse::Movdqu) { return None; }
    let al = !matches!(op, Sse::Movups | Sse::Movdqu);
    let ghost i = Instr::Sse { op, ps, dst: Opnd::Mem(mm), src: Opnd::Xmm(y), imm };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let p = x_get(m, y, Ghost(a0.ns@), Ghost(stk))?;
    let ad = x_store(a, stk, gs, fs, m, mm, al, p)?;
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let ev = ev16(true, Some(ad), Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            let at = ea(s1, mm, s1.rip);
            let s3 = write_mem(s1, at, 16, wval(a0.ns@, q, p) as nat)->Some_0;
            assert(rel(a.ns@, q, lay, s0, m1, stk, s3));
            assert(exec_instr(lay.fs, i, s1) == Some((s3, seq![Leak::Wr(at, 16)])));
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some(ev)
}

/// MOVD or MOVQ into an XMM register, from what its source reads.
#[verifier::spinoff_prover]
proof fn lemma_gin(fs: u64, q8: bool, ps: PsKind, x: u8, src: Opnd, imm: u8, s: MState, v: u64, lk: Seq<Leak>)
    requires x < 16, src is Reg || src is Mem, read_opnd(s, src, if q8 { Width::W8 } else { Width::W4 }, s.rip) == Some((v, lk)),
    ensures exec_instr(fs, Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst: Opnd::Xmm(x), src, imm }, s) == Some((set_xmm(s, x, v as u128), lk)),
{
    vstd::arithmetic::power2::lemma2_to64();
    if let Opnd::Mem(mm) = src {
        crate::xops::lemma_le_bound(s.mem, ea(s, mm, s.rip), width_bytes(if q8 { Width::W8 } else { Width::W4 }));
        lemma_pows();
    }
}

/// MOVD and MOVQ from a general operand: register `x` is its value.
#[verifier::spinoff_prover]
fn sym_gin(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, q8: bool, ps: PsKind, x: u8, src: Opnd, imm: u8, l: u64)
    -> (r: Option<Vec<SL>>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some(ev) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk,
            Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst: Opnd::Xmm(x), src, imm }, l as nat, None, ev@),
{
    if x >= 16 || !matches!(src, Opnd::Reg(_) | Opnd::Mem(_)) { return None; }
    let w = if q8 { Width::W8 } else { Width::W4 };
    let ghost i = Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst: Opnd::Xmm(x), src, imm };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (t, rd) = sym_src(a, stk, gs, fs, m, src, w)?;
    let ghost a1 = *a;
    let h = konst(a, 0);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a1, a2); lemma_rel_ext(a0, a2, stk, m0); lemma_rel_ext(a0, a1, stk, m0); }
    x_set(m, x, (t, h), Ghost(a2.ns@), Ghost(stk));
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let ev = evs(rd, None, wn_x(w), Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a2.ns@, q, lay, s0, m0, stk, s1));
            let v = val(a1.ns@, q, t);
            assert(read_opnd(s1, src, w, s1.rip) == Some((v, rd_ev(a1.ns@, q, rd, wn(w)))));
            assert(val(a.ns@, q, t) == v && wide(v, 0) == v);
            let s3 = set_xmm(s1, x, v as u128);
            assert(rel(a.ns@, q, lay, s0, m1, stk, s3));
            assert(rd_ev(a.ns@, q, rd, wn(w)) == rd_ev(a1.ns@, q, rd, wn(w))) by {
                if let Some(ad) = rd { assert(a1.has(ad)); lemma_ext_val(a1, *a, q, ad); }
            }
            assert(sl_vals(a.ns@, q, ev@) =~= rd_ev(a1.ns@, q, rd, wn(w)));
            lemma_gin(lay.fs, q8, ps, x, src, imm, s1, v, rd_ev(a1.ns@, q, rd, wn(w)));
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some(ev)
}

/// The low 8 or 4 bytes of a register are its low half's.
proof fn lemma_xlow(s: MState, y: u8, lo: u64, hi: u64, q8: bool)
    requires s.xmm[y as int] == wide(lo, hi),
    ensures xlow(s, y, if q8 { 8 } else { 4 }) == lo as nat % bmod(if q8 { 8 } else { 4 }),
{
    lemma_wide(lo, hi);
    vstd::arithmetic::power2::lemma2_to64();
    if q8 {
        assert(pow2(8 * 8) == b64());
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(hi as int, lo as int, b64() as int);
    } else {
        assert(pow2(8 * 4) == 0x1_0000_0000);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(hi * 0x1_0000_0000, lo as int, 0x1_0000_0000);
        assert(hi * b64() == 0x1_0000_0000 * (hi * 0x1_0000_0000)) by (nonlinear_arith) requires b64() == 0x1_0000_0000 * 0x1_0000_0000;
    }
}

proof fn lemma_exec_gout(fs: u64, q8: bool, ps: PsKind, dst: Opnd, y: u8, imm: u8, s: MState)
    requires y < 16, dst is Reg || dst is Mem,
    ensures
        exec_instr(fs, Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst, src: Opnd::Xmm(y), imm }, s)
            == write_opnd(s, dst, if q8 { Width::W8 } else { Width::W4 }, xlow(s, y, if q8 { 8 } else { 4 }) as u64, s.rip),
        doit(Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst, src: Opnd::Xmm(y), imm }),
{
    hide(write_opnd);
    hide(xlow);
}

/// MOVD and MOVQ to a general operand: the low bytes of register `y`.
#[verifier::spinoff_prover]
fn sym_gout(a: &mut Arena, stk: u64, Ghost(gs): Ghost<Seq<Rg>>, Ghost(fs): Ghost<Seq<Fact>>, m: &mut MS, q8: bool, ps: PsKind, dst: Opnd, y: u8,
    imm: u8, l: u64) -> (r: Option<Vec<SL>>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some(ev) ==> done_x(gs, fs, *old(a), *old(m), *final(a), *final(m), stk,
            Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst, src: Opnd::Xmm(y), imm }, l as nat, None, ev@),
{
    hide(exec_instr);
    hide(doit);
    hide(xlow);
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(write_opnd);
    hide(sl_vals);
    if !matches!(dst, Opnd::Reg(_) | Opnd::Mem(_)) { return None; }
    let w = if q8 { Width::W8 } else { Width::W4 };
    let ghost i = Instr::Sse { op: if q8 { Sse::Movq } else { Sse::Movd }, ps, dst, src: Opnd::Xmm(y), imm };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let p = x_get(m, y, Ghost(a0.ns@), Ghost(stk))?;
    let v = low(a, wn_x(w), p.0);
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let wr = sym_write(a, stk, m, dst, w, v)?;
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let ev = evs(None, wr, wn_x(w), Ghost(a.ns@));
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(a0.ns@, q, fs)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1) && rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let (lo, hi) = (val(a0.ns@, q, p.0), val(a0.ns@, q, p.1));
            lemma_wide(lo, hi);
            let z = val(a1.ns@, q, v);
            assert(z == lo as nat % bmod(wn(w)));
            lemma_xlow(s1, y, lo, hi, q8);
            lemma_exec_gout(lay.fs, q8, ps, dst, y, imm, s1);
            let out = write_opnd(s1, dst, w, z, s1.rip);
            assert(out is Some);
            let (s3, wl) = out->Some_0;
            assert(exec_instr(lay.fs, i, s1) == Some((s3, wl)));
            assert(sl_vals(a.ns@, q, ev@) =~= wl);
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s3);
        }
    }
    Some(ev)
}

pub fn sym_sse(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Sse, ps: PsKind, dst: Opnd, src: Opnd, imm: u8, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Sse { op, ps, dst, src, imm }, l as nat, vt, ev@),
{
    hide(done_x);
    let q8 = matches!(op, Sse::Movq);
    let g = q8 || matches!(op, Sse::Movd);
    let ev = match (dst, src) {
        (Opnd::Xmm(x), _) => if g { sym_gin(a, stk, gs, fs, m, q8, ps, x, src, imm, l)? } else { sym_into(a, stk, gs, fs, m, op, ps, x, src, imm, l)? },
        (_, Opnd::Xmm(y)) => if g { sym_gout(a, stk, Ghost(gs@), Ghost(fs@), m, q8, ps, dst, y, imm, l)? } else {
            match dst { Opnd::Mem(mm) => sym_out(a, stk, gs, fs, m, op, ps, mm, y, imm, l)?, _ => return None }
        },
        _ => return None,
    };
    Some((None, ev))
}

} // verus!
