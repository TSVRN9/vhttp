//! **The system calls as leaves of a piece** (docs/x86/calls.md E7): `rt_sys6` from its entry to its return, with MIR's `Leaf::Syscall`, and `rt_exit`, which ends
//! both runs with the same exchange. The environment MIR runs in answers as the kernel did: that is what `ef_sim::follows` asks of it.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, sysv_ret};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_out::*;
use crate::ef_piece::Mid;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::*;
#[cfg(verus_keep_ghost)]
use crate::ef_piece_heap::*;
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::clear;
#[cfg(verus_keep_ghost)]
use crate::ef_run::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, How, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_stir::{lemma_stirred_regs, stirred};
#[cfg(verus_keep_ghost)]
use crate::ef_sys::*;
#[cfg(verus_keep_ghost)]
use crate::eff::{call_in, io_in, io_of};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds};
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::{exit_code, sys6_code};
#[cfg(verus_keep_ghost)]
use crate::rt_more::*;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
#[cfg(verus_keep_ghost)]
use crate::sys::*;
#[cfg(verus_keep_ghost)]
use crate::whole::mem_apart;
#[cfg(verus_keep_ghost)]
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{enc, room};
use ctmir::sem_eff::{EEnv, EFr, EOut, Er, Mem, Pl, St, Uk, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{leaf, num_arg, LRes};
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::*;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys as es;
use vstd::prelude::*;

verus! {

/// The machine is at the first instruction of the wrapper `bs`, which the image has at `sym`, with a return address.
pub open spec fn at_asm(img: Image, w: Side, lay: Layout, sym: u64, bs: Seq<u8>, s: MState) -> bool {
    &&& holds(img, sym, bs) && loaded(img, lay.base, s) && state_ok(s) && !s.df && s.rip == wrap(lay.base + sym) && w.z.ctx == ctx_of(img, lay) && env_ok(w.z.e)
    &&& s.gpr[4] <= w.z.rsp0 && w.z.rsp0 + 8 <= u64::MAX && s.gpr[4] + 16 <= u64::MAX && mapped(s, s.gpr[4], 16)
}

/// The return address.
pub open spec fn ra(s: MState) -> spec_fn(int) -> bool { |x: int| s.gpr[4] <= x < s.gpr[4] + 8 }

pub open spec fn fix_asm(w: Side, lay: Layout, sym: u64, bs: Seq<u8>, s: MState) -> Fix { Fix { at: wrap(lay.base + sym), bs, sp: s.gpr[4], ..w.z } }

proof fn lemma_inside(img: Image, w: Side, lay: Layout, sym: u64, bs: Seq<u8>, s: MState)
    requires at_asm(img, w, lay, sym, bs, s),
    ensures inside(fix_asm(w, lay, sym, bs, s), s),
{
    lemma_holds(img, sym, fix_asm(w, lay, sym, bs, s), lay.base, s);
}

/// A run of the routine's own `Fix` is one of the whole.
proof fn lemma_leads_as(z: Fix, y: Fix, s: MState, k: nat, t: MState, tr: Seq<Leak>, cs: Seq<(MState, MState)>, n: nat)
    requires leads(y, s, k, t, tr, cs, n), same_run(z, y),
    ensures leads(z, s, k, t, tr, cs, n),
{
    hide(run);
    reveal(leads);
    assert forall|m: nat| #[trigger] run(z.ctx, z.e, s, z.ret, z.rsp0, k, m + n) == {
        let r = run(z.ctx, z.e, t, z.ret, z.rsp0, k + cs.len(), m);
        crate::step::RunOut { trace: tr + r.trace, calls: cs + r.calls, end: r.end }
    } by { assert(run(y.ctx, y.e, s, y.ret, y.rsp0, k, m + n) == run(z.ctx, z.e, s, z.ret, z.rsp0, k, m + n)); }
}

/// The kernel does not write over the return address: its buffers are objects, which the frame is none of.
#[verifier::spinoff_prover]
proof fn lemma_ra_kept(kn: Known, mem: Mem, l: Lie, nr: nat, s: MState, c: MState, sc: es::SCall)
    requires mem_rep(kn, mem, l, c), sent_ok(kn, mem, l, nr, c, sc), clear(kn, mem, l, s, ra(s)), mem_apart(mem), s.gpr[4] + 8 <= u64::MAX,
    ensures forall|k: int| 0 <= k < 8 ==> !in_outputs(c, #[trigger] wrap(s.gpr[4] + k)),
{
    hide(in_outputs);
    hide(sys_pre);
    hide(crate::alloc_rep::own);
    hide(loose);
    assert forall|k: int| 0 <= k < 8 implies !in_outputs(c, #[trigger] wrap(s.gpr[4] + k)) by {
        let x = wrap(s.gpr[4] + k);
        assert(x == s.gpr[4] + k);
        if in_outputs(c, x) {
            let ms = outs_at(nr, c);
            let i = choose|i: int| 0 <= i < sc.outs.len() && ms[i] <= x < ms[i] + (#[trigger] sc.outs[i]).1;
            let j = lemma_out_seen(kn, mem, l, c, sc.outs, ms, i, x);
            assert(ra(s)(x as int));
            assert(false);
        }
    }
}

/// Pointers keep their meaning when only bytes change.
#[verifier::spinoff_prover]
proof fn lemma_reshaped_ptrs(kn: Known, mem: Mem, l: Lie, mem2: Mem)
    requires reshaped(mem, mem2),
    ensures ptrs_stay(kn, mem, l, mem2, l), mem_apart(mem) ==> mem_apart(mem2),
{
    assert forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) implies ptr_rep(kn, mem2, l, p, y) by {
        if let Some(ctmir::sem_eff::Prov::Obj { id, .. }) = p.prov { assert(mem2.objs[id as int].addr == mem.objs[id as int].addr); assert(frozen(mem2, id) == frozen(mem, id)); }
    }
    if mem_apart(mem) {
        let off = |m: Mem, k: int| Mem { objs: m.objs.update(k, ctmir::sem_eff::Obj { live: false, ..m.objs[k] }), ..m };
        assert forall|k: int| 0 <= k < mem2.objs.len() && (#[trigger] mem2.objs[k]).live implies room(off(mem2, k), mem2.objs[k].addr, mem2.objs[k].size, mem2.objs[k].align) by {
            let o = mem2.objs[k];
            assert(mem.objs[k].live);
            assert(room(off(mem, k), o.addr, o.size, o.align));
            assert forall|j: int| 0 <= j < off(mem2, k).objs.len() implies {
                let (x, y) = (#[trigger] off(mem2, k).objs[j], off(mem, k).objs[j]);
                x.live == y.live && x.addr == y.addr && x.size == y.size
            } by { assert(mem2.objs[j].addr == mem.objs[j].addr); }
        }
    }
}

/// The placement with the answer to one more `mmap`.
pub open spec fn ch_mp(ch: Ch, x: nat) -> Ch { Ch { mp: ch.mp.push(x), ..ch } }

/// What a system call leaves: the relation, the caller's registers, the kernel's answer as the result.
pub open spec fn answered_at(kn: Known, l: Lie, top: int, a: Mid, b: Mid, bs: Seq<AB>) -> bool {
    tied(kn, l, top, b) && ptrs_stay(kn, a.mem, l, b.mem, l) && mem_apart(b.mem) && sysv_ret(a.s, b.s) && bs == enc(b.s.gpr[0] as nat, 8, None)
}

/// What the wrapper is entered with: the memories related, the arguments MIR's, the return address no part of an object.
pub open spec fn enters_sys(img: Image, w: Side, lay: Layout, sym: u64, a: Mid, kn: Known, l: Lie, top: int, nr: nat, v: Seq<nat>, t: Tgt) -> bool {
    &&& at_asm(img, w, lay, sym, sys6_code(), a.s) && tied(kn, l, top, a) && mem_apart(a.mem) && clear(kn, a.mem, l, a.s, ra(a.s))
    &&& args_ok(kn, a.mem, l, nr, v, sys6_call(a.s)) && asked(t.vs, nr, v)
}

/// MIR leaves the call undefined.
pub open spec fn undefined_sys(w: Side, a: Mid, t: Tgt, rt: Ty) -> bool {
    forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, Leaf::Syscall, t.g, t.vs, rt) == LRes::Err(Er::Ub(Uk::Sys))
}

#[verifier::spinoff_prover]
proof fn lemma_is_sys(m: ctmir::mir::MirCrate, e: EEnv, mem: Mem, io: ctmir::sem_eff::Io, g: Option<ctmir::mir::GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires vs.len() == 7,
    ensures leaf(m, e, mem, io, Leaf::Syscall, g, vs, rt) == es::sys_leaf(e, mem, io, vs),
{
    hide(es::sys_leaf);
}

/// The memories at the SYSCALL are related as at the entry, and after the return as after the answer: only registers differ.
#[verifier::spinoff_prover]
proof fn lemma_same_mem(kn: Known, mem: Mem, l: Lie, s: MState, t: MState)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), t.mem == s.mem, t.wr == s.wr,
    ensures mem_rep(kn, mem, l, t),
{
    hide(mem_rep);
    hide(whole_objs);
    lemma_more(kn, mem, l, s, t);
}

/// `rt_sys6` runs: the call `c`, the answer `d`, the return.
#[verifier::spinoff_prover]
proof fn lemma_sys6_in(img: Image, w: Side, lay: Layout, sym: u64, s: MState, k: nat) -> (r: (MState, MState, How))
    requires at_asm(img, w, lay, sym, sys6_code(), s), sys6_pre(s),
    ensures ({
        let (d, g, h) = r;
        let c = sys6_call(s);
        &&& leads(w.z, s, k, g, h.tr, h.cs, h.b) && h.cs == seq![(c, d)] && h.b == 9
        &&& sys_post(c, d) && state_ok(d) && g == after_ret(d) && sysv_ret(s, g)
    }),
{
    hide(sys_pre);
    hide(sys_post);
    hide(inside);
    let z = fix_asm(w, lay, sym, sys6_code(), s);
    lemma_inside(img, w, lay, sym, sys6_code(), s);
    let g = lemma_sys6(z, s, k);
    let c = sys6_call(s);
    let d = (z.e.ans)(k, c);
    let (tr, cs) = (sys6_leak(z.at, s.gpr[4], sys_args(c)), seq![(c, d)]);
    lemma_leads_as(w.z, z, s, k, g, tr, cs, 9);
    (d, g, How { a: 0, b: 9, tr, cs })
}

#[verifier::spinoff_prover]
proof fn lemma_io_one(c: MState, d: MState)
    ensures io_of(seq![(c, d)]) == (match io_abs(c, d) { Some(x) => seq![x], None => seq![] }),
{
    hide(io_abs);
    let cs = seq![(c, d)];
    assert(cs.drop_last() =~= seq![]);
    assert(cs.last() == (c, d));
    assert(io_of(cs.drop_last()) =~= seq![]);
    if let Some(x) = io_abs(c, d) { assert(Seq::empty().push(x) =~= seq![x]); }
}

/// The exchanges with one more.
proof fn lemma_io_more(io: ctmir::sem_eff::Io, q: ctmir::sem_eff::IoCall, r: ctmir::sem_eff::IoRet)
    ensures io_in(io.push((q, r))) == io_in(io) + seq![(call_in(q), IoRet { ret: r.ret, got: r.got })], crate::refine::prefix(io, io.push((q, r))),
{
    assert(io_in(io.push((q, r))) =~= io_in(io) + seq![(call_in(q), IoRet { ret: r.ret, got: r.got })]);
    lemma_prefix_push(io, (q, r));
}

/// An environment that follows an exchange gave its answer.
proof fn lemma_asked_so(w: Side, e: EEnv, ch: Ch, io: ctmir::sem_eff::Io, q: ctmir::sem_eff::IoCall, r: ctmir::sem_eff::IoRet)
    requires follows(w.fx, e, ch, io.push((q, r))),
    ensures (e.io)(io, q) == r,
{
    let j = io.len() as int;
    assert(io.push((q, r))[j] == (q, r));
    assert(io.push((q, r)).take(j) =~= io);
}

#[verifier::spinoff_prover]
proof fn lemma_sys_moves(w: Side, a: Mid, b: Mid, h: How, c: MState, d: MState, q: ctmir::sem_eff::IoCall, x: ctmir::sem_eff::IoRet)
    requires
        leads(w.z, a.s, a.k, b.s, h.tr, h.cs, h.b), h.cs == seq![(c, d)], io_abs(c, d) == Some((call_in(q), IoRet { ret: x.ret, got: x.got })),
        b.ch == a.ch, b.io == a.io.push((q, x)), b.k == a.k + 1,
    ensures moves(w, a, b, h),
{
    hide(io_abs);
    lemma_io_one(c, d);
    lemma_io_more(a.io, q, x);
    lemma_prefix_refl(a.ch.ob);
    lemma_prefix_refl(a.ch.mp);
}

/// The machine's part: the call may be made, and the wrapper runs it and returns.
#[verifier::spinoff_prover]
proof fn lemma_sys_goes(img: Image, w: Side, lay: Layout, sym: u64, a: Mid, kn: Known, l: Lie, top: int, nr: nat, v: Seq<nat>, t: Tgt) -> (r: (MState, MState, How))
    requires enters_sys(img, w, lay, sym, a, kn, l, top, nr, v, t), nr != es::nr_mmap(), nr != es::nr_exit(), es::scall(a.mem, nr, v) is Some,
    ensures ({
        let (d, g, h) = r;
        let c = sys6_call(a.s);
        &&& leads(w.z, a.s, a.k, g, h.tr, h.cs, h.b) && h.cs == seq![(c, d)] && h.b == 9
        &&& sys_post(c, d) && state_ok(d) && g == after_ret(d) && sysv_ret(a.s, g) && mem_rep(kn, a.mem, l, c) && sys_pre(c)
    }),
{
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(mem_apart);
    hide(args_ok);
    hide(at_asm);
    hide(clear);
    hide(es::scall);
    hide(num_arg);
    hide(sent_ok);
    hide(sys_pre);
    hide(sys_post);
    hide(in_outputs);
    let (s, c) = (a.s, sys6_call(a.s));
    lemma_same_mem(kn, a.mem, l, s, c);
    let sc = es::scall(a.mem, nr, v)->Some_0;
    thm_sys_pre(kn, a.mem, l, nr, v, c);
    assert(sys_pre(c)) by { reveal(sent_ok); }
    assert(s.gpr[4] + 16 <= u64::MAX && state_ok(s) && !s.df && mapped(s, s.gpr[4], 16)) by { reveal(at_asm); }
    lemma_ra_kept(kn, a.mem, l, nr, s, c, sc);
    assert(sys6_pre(s));
    lemma_sys6_in(img, w, lay, sym, s, a.k)
}

/// MIR's part, for every environment that answers as the kernel did.
#[verifier::spinoff_prover]
proof fn lemma_sys_served(w: Side, a: Mid, b: Mid, h: How, t: Tgt, rt: Ty, nr: nat, v: Seq<nat>, bs: Seq<AB>, e1: EEnv, x: ctmir::sem_eff::IoRet)
    requires
        asked(t.vs, nr, v), nr != es::nr_mmap(), moves(w, a, b, h), b.io == a.io.push((call_of(a.mem, nr, v), x)), (e1.io)(a.io, call_of(a.mem, nr, v)) == x,
        es::sys_leaf(e1, a.mem, a.io, t.vs) == LRes::Val(b.mem, b.io, bs),
    ensures served(w, a, t, Leaf::Syscall, rt, b, bs, h),
{
    hide(leaf);
    hide(num_arg);
    hide(follows);
    hide(moves);
    hide(es::sys_leaf);
    hide(call_of);
    reveal(served);
    assert(t.vs.len() == 7);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) implies leaf(w.m, e, a.mem, a.io, Leaf::Syscall, t.g, t.vs, rt) == LRes::Val(b.mem, b.io, bs) by {
        lemma_asked_so(w, e, b.ch, a.io, call_of(a.mem, nr, v), x);
        lemma_is_sys(w.m, e, a.mem, a.io, t.g, t.vs, rt);
        lemma_sys_by(e1, e, a.mem, a.io, t.vs, nr, v);
    }
}

/// The memories after the answer.
#[verifier::spinoff_prover]
proof fn lemma_sys_after(kn: Known, l: Lie, top: int, a: Mid, nr: nat, v: Seq<nat>, vs: Seq<EV>, c: MState, d: MState, g: MState, e: EEnv) -> (b: Mid)
    requires
        tied(kn, l, top, a), mem_apart(a.mem), args_ok(kn, a.mem, l, nr, v, c), asked(vs, nr, v), es::scall(a.mem, nr, v) is Some, nr != es::nr_mmap(), nr != es::nr_exit(),
        es::named(a.mem, nr, v, vs), sys_post(c, d), (e.io)(a.io, call_of(a.mem, nr, v)) == ret_of(c, d), mem_rep(kn, a.mem, l, c), g == after_ret(d), sysv_ret(a.s, g), state_ok(g),
        c.mem == a.s.mem, c.wr == a.s.wr,
    ensures
        b.ch == a.ch, b.io == a.io.push((call_of(a.mem, nr, v), ret_of(c, d))), b.k == a.k + 1, b.s == g, answered_at(kn, l, top, a, b, enc(d.gpr[0] as nat, 8, None)),
        es::sys_leaf(e, a.mem, a.io, vs) == LRes::Val(b.mem, b.io, enc(d.gpr[0] as nat, 8, None)),
        io_abs(c, d) == Some((call_in(call_of(a.mem, nr, v)), IoRet { ret: ret_of(c, d).ret, got: ret_of(c, d).got })), stirred(kn, l, a.mem, b.mem, a.s, b.s),
{
    hide(stirred);
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(mem_apart);
    hide(args_ok);
    hide(ptrs_stay);
    hide(es::scall);
    hide(es::named);
    hide(num_arg);
    hide(sys_post);
    hide(io_abs);
    hide(es::sys_leaf);
    hide(call_of);
    let mem2 = thm_sys(kn, e, a.mem, a.io, l, vs, nr, v, c, d);
    lemma_same_mem(kn, mem2, l, d, g);
    lemma_stirred_regs(kn, l, a.mem, mem2, a.s, c, d, g);
    lemma_reshaped_ptrs(kn, a.mem, l, mem2);
    let b = Mid { ch: a.ch, mem: mem2, io: a.io.push((call_of(a.mem, nr, v), ret_of(c, d))), s: g, k: a.k + 1 };
    assert(tally(b.ch, b.mem));
    b
}

/// The defined case.
#[verifier::spinoff_prover]
proof fn lemma_piece_sys(img: Image, w: Side, lay: Layout, sym: u64, a: Mid, kn: Known, l: Lie, top: int, nr: nat, v: Seq<nat>, t: Tgt, rt: Ty) -> (r: (Mid, Seq<AB>, How))
    requires enters_sys(img, w, lay, sym, a, kn, l, top, nr, v, t), nr != es::nr_mmap(), nr != es::nr_exit(), es::scall(a.mem, nr, v) is Some, es::named(a.mem, nr, v, t.vs),
    ensures
        served(w, a, t, Leaf::Syscall, rt, r.0, r.1, r.2) && answered_at(kn, l, top, a, r.0, r.1) && r.0.ch == a.ch && stirred(kn, l, a.mem, r.0.mem, a.s, r.0.s),
{
    hide(stirred);
    hide(mem_apart);
    hide(args_ok);
    hide(at_asm);
    hide(clear);
    hide(tied);
    hide(es::scall);
    hide(es::named);
    hide(num_arg);
    hide(sys_pre);
    hide(sys_post);
    hide(io_abs);
    hide(moves);
    hide(es::sys_leaf);
    hide(answered_at);
    hide(call_of);
    let c = sys6_call(a.s);
    let (d, g, h) = lemma_sys_goes(img, w, lay, sym, a, kn, l, top, nr, v, t);
    let (q, x) = (call_of(a.mem, nr, v), ret_of(c, d));
    let e1 = EEnv { io: |i: ctmir::sem_eff::Io, u: ctmir::sem_eff::IoCall| x, ..arbitrary() };
    let b = lemma_sys_after(kn, l, top, a, nr, v, t.vs, c, d, g, e1);
    lemma_sys_moves(w, a, b, h, c, d, q, x);
    let bs = enc(d.gpr[0] as nat, 8, None);
    lemma_sys_served(w, a, b, h, t, rt, nr, v, bs, e1, x);
    (b, bs, h)
}

/// **A system call that returns**, other than `mmap`: undefined, or both sides make the same exchange and get the same answer.
#[verifier::spinoff_prover]
pub proof fn thm_piece_sys(img: Image, w: Side, lay: Layout, sym: u64, a: Mid, kn: Known, l: Lie, top: int, nr: nat, v: Seq<nat>, t: Tgt, rt: Ty) -> (r: Option<(Mid, Seq<AB>, How)>)
    requires enters_sys(img, w, lay, sym, a, kn, l, top, nr, v, t), nr != es::nr_mmap(), nr != es::nr_exit(),
    ensures
        match r {
            None => undefined_sys(w, a, t, rt),
            Some((b, bs, h)) => served(w, a, t, Leaf::Syscall, rt, b, bs, h) && answered_at(kn, l, top, a, b, bs) && b.ch == a.ch && stirred(kn, l, a.mem, b.mem, a.s, b.s),
        },
{
    hide(stirred);
    hide(mem_apart);
    hide(args_ok);
    hide(at_asm);
    hide(clear);
    hide(tied);
    hide(answered_at);
    hide(undefined_sys);
    hide(es::scall);
    hide(es::named);
    hide(num_arg);
    if es::scall(a.mem, nr, v) is None || !es::named(a.mem, nr, v, t.vs) {
        lemma_undefined(w, a, t, rt, nr, v);
        None
    } else { Some(lemma_piece_sys(img, w, lay, sym, a, kn, l, top, nr, v, t, rt)) }
}

/// `sys_leaf` looks at nothing of the environment but its answer.
#[verifier::spinoff_prover]
proof fn lemma_sys_by(e: EEnv, f: EEnv, mem: Mem, io: ctmir::sem_eff::Io, vs: Seq<EV>, nr: nat, v: Seq<nat>)
    requires asked(vs, nr, v), nr != es::nr_mmap(), (e.io)(io, call_of(mem, nr, v)) == (f.io)(io, call_of(mem, nr, v)),
    ensures es::sys_leaf(e, mem, io, vs) == es::sys_leaf(f, mem, io, vs),
{
    hide(num_arg);
    hide(es::scall);
    hide(es::named);
    hide(es::write_outs);
    hide(es::delivered);
    lemma_asked(vs, nr, v);
}

#[verifier::spinoff_prover]
proof fn lemma_undefined(w: Side, a: Mid, t: Tgt, rt: Ty, nr: nat, v: Seq<nat>)
    requires asked(t.vs, nr, v), nr != es::nr_mmap(), es::scall(a.mem, nr, v) is None || !es::named(a.mem, nr, v, t.vs),
    ensures undefined_sys(w, a, t, rt),
{
    hide(num_arg);
    hide(es::scall);
    hide(es::named);
    hide(leaf);
    lemma_asked(t.vs, nr, v);
    assert forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, Leaf::Syscall, t.g, t.vs, rt) == LRes::Err(Er::Ub(Uk::Sys)) by { lemma_is_sys(w.m, e, a.mem, a.io, t.g, t.vs, rt); }
}

#[verifier::spinoff_prover]
proof fn lemma_map_moves(w: Side, a: Mid, b: Mid, h: How, c: MState, d: MState, x: nat)
    requires leads(w.z, a.s, a.k, b.s, h.tr, h.cs, h.b), h.cs == seq![(c, d)], io_abs(c, d) is None, b.ch == ch_mp(a.ch, x), b.io == a.io, b.k == a.k + 1,
    ensures moves(w, a, b, h),
{
    hide(io_abs);
    lemma_io_one(c, d);
    lemma_prefix_refl(a.ch.ob);
    lemma_prefix_push(a.ch.mp, x);
    lemma_prefix_refl(a.io);
    assert(io_in(a.io) + io_of(h.cs) =~= io_in(a.io));
}

#[verifier::spinoff_prover]
proof fn lemma_map_served(w: Side, a: Mid, b: Mid, h: How, t: Tgt, rt: Ty, v: Seq<nat>, bs: Seq<AB>, e1: EEnv, x: nat)
    requires
        asked(t.vs, es::nr_mmap(), v), moves(w, a, b, h), a.ch.mp.len() == a.mem.maps.len(), b.ch == ch_mp(a.ch, x), b.mem == with_map(a.mem, v[1], x),
        (e1.map)(a.mem.maps, v[1]) == x, es::sys_leaf(e1, a.mem, a.io, t.vs) == LRes::Val(b.mem, b.io, bs),
    ensures served(w, a, t, Leaf::Syscall, rt, b, bs, h),
{
    hide(leaf);
    hide(num_arg);
    hide(moves);
    hide(es::sys_leaf);
    reveal(served);
    assert(t.vs.len() == 7);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) implies leaf(w.m, e, a.mem, a.io, Leaf::Syscall, t.g, t.vs, rt) == LRes::Val(b.mem, b.io, bs) by {
        assert((e.map)(a.mem.maps, v[1]) == x) by { reveal(follows); assert(b.ch.mp[a.ch.mp.len() as int] == x); }
        lemma_is_sys(w.m, e, a.mem, a.io, t.g, t.vs, rt);
        lemma_map_by(e1, e, a.mem, a.io, t.vs, v);
    }
}

/// Not an anonymous private mapping for reading and writing: MIR gives the call no meaning.
pub open spec fn bad_map(v: Seq<nat>) -> bool { v[0] != 0 || v[2] != 3 || v[3] != 0x22 || es::low32(v[4]) != 0xffff_ffff || v[5] != 0 }

/// The defined case.
#[verifier::spinoff_prover]
proof fn lemma_piece_mmap(img: Image, w: Side, lay: Layout, sym: u64, a: Mid, kn: Known, l: Lie, top: int, v: Seq<nat>, t: Tgt, rt: Ty) -> (r: (Mid, Seq<AB>, How))
    requires enters_sys(img, w, lay, sym, a, kn, l, top, es::nr_mmap(), v, t), maps_low(a.mem), !bad_map(v),
    ensures
        served(w, a, t, Leaf::Syscall, rt, r.0, r.1, r.2), answered_at(kn, l, top, a, r.0, r.1), maps_low(r.0.mem), r.0.io == a.io, r.0.ch == ch_mp(a.ch, r.0.s.gpr[0] as nat), stirred(kn, l, a.mem, r.0.mem, a.s, r.0.s),
{
    hide(stirred);
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(mem_apart);
    hide(args_ok);
    hide(at_asm);
    hide(ptrs_stay);
    hide(num_arg);
    hide(sys_pre);
    hide(sys_post);
    hide(io_abs);
    let (s, c, nr) = (a.s, sys6_call(a.s), es::nr_mmap());
    lemma_same_mem(kn, a.mem, l, s, c);
    lemma_map_pre(kn, a.mem, l, v, c);
    assert(s.gpr[4] + 16 <= u64::MAX && state_ok(s) && !s.df && mapped(s, s.gpr[4], 16)) by { reveal(at_asm); }
    assert(sys6_pre(s));
    let (d, g, h) = lemma_sys6_in(img, w, lay, sym, s, a.k);
    let x = d.gpr[0] as nat;
    let e1 = EEnv { map: |sh: Seq<(nat, nat)>, n: nat| x, ..arbitrary() };
    thm_mmap(kn, e1, a.mem, a.io, l, t.vs, v, c, d);
    let mem2 = with_map(a.mem, v[1], x);
    lemma_mapped_ptrs(kn, a.mem, l, v[1], x, top);
    lemma_same_mem(kn, mem2, l, d, g);
    lemma_stirred_regs(kn, l, a.mem, mem2, s, c, d, g);
    let b = Mid { ch: ch_mp(a.ch, x), mem: mem2, io: a.io, s: g, k: a.k + 1 };
    lemma_map_moves(w, a, b, h, c, d, x);
    let bs = enc(x, 8, None);
    lemma_map_served(w, a, b, h, t, rt, v, bs, e1, x);
    assert(tally(b.ch, b.mem));
    (b, bs, h)
}

/// **`mmap`**: undefined, or both sides have the mapping where the kernel put it, and no exchange is made.
#[verifier::spinoff_prover]
pub proof fn thm_piece_mmap(img: Image, w: Side, lay: Layout, sym: u64, a: Mid, kn: Known, l: Lie, top: int, v: Seq<nat>, t: Tgt, rt: Ty) -> (r: Option<(Mid, Seq<AB>, How)>)
    requires enters_sys(img, w, lay, sym, a, kn, l, top, es::nr_mmap(), v, t), maps_low(a.mem),
    ensures
        match r {
            None => undefined_sys(w, a, t, rt),
            Some((b, bs, h)) => served(w, a, t, Leaf::Syscall, rt, b, bs, h) && answered_at(kn, l, top, a, b, bs) && maps_low(b.mem) && b.io == a.io && b.ch == ch_mp(a.ch, b.s.gpr[0] as nat)
                && stirred(kn, l, a.mem, b.mem, a.s, b.s),
        },
{
    hide(stirred);
    hide(mem_apart);
    hide(args_ok);
    hide(at_asm);
    hide(clear);
    hide(tied);
    hide(answered_at);
    hide(undefined_sys);
    hide(num_arg);
    hide(maps_low);
    if bad_map(v) {
        lemma_map_undefined(w, a, t, rt, v);
        None
    } else { Some(lemma_piece_mmap(img, w, lay, sym, a, kn, l, top, v, t, rt)) }
}

#[verifier::spinoff_prover]
proof fn lemma_map_by(e: EEnv, f: EEnv, mem: Mem, io: ctmir::sem_eff::Io, vs: Seq<EV>, v: Seq<nat>)
    requires asked(vs, es::nr_mmap(), v), (e.map)(mem.maps, v[1]) == (f.map)(mem.maps, v[1]),
    ensures es::sys_leaf(e, mem, io, vs) == es::sys_leaf(f, mem, io, vs),
{
    hide(num_arg);
    hide(es::scall);
    hide(es::named);
    hide(es::write_outs);
    hide(es::delivered);
    hide(es::map_ok);
    lemma_asked(vs, es::nr_mmap(), v);
}

#[verifier::spinoff_prover]
proof fn lemma_map_undefined(w: Side, a: Mid, t: Tgt, rt: Ty, v: Seq<nat>)
    requires asked(t.vs, es::nr_mmap(), v), bad_map(v),
    ensures undefined_sys(w, a, t, rt),
{
    hide(num_arg);
    hide(es::scall);
    hide(es::named);
    hide(leaf);
    lemma_asked(t.vs, es::nr_mmap(), v);
    assert forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, Leaf::Syscall, t.g, t.vs, rt) == LRes::Err(Er::Ub(Uk::Sys)) by { lemma_is_sys(w.m, e, a.mem, a.io, t.g, t.vs, rt); }
}

/// The call may be made, and hands the kernel nothing to write.
#[verifier::spinoff_prover]
proof fn lemma_map_pre(kn: Known, mem: Mem, l: Lie, v: Seq<nat>, c: MState)
    requires args_ok(kn, mem, l, es::nr_mmap(), v, c), v[0] == 0, v[2] == 3, v[3] == 0x22, es::low32(v[4]) == 0xffff_ffff, v[5] == 0,
    ensures sys_pre(c), forall|x: u64| !#[trigger] in_outputs(c, x),
{
    let nr = es::nr_mmap();
    assert(arg_ok(kn, mem, l, nr, v, c, 0) && arg_ok(kn, mem, l, nr, v, c, 1) && arg_ok(kn, mem, l, nr, v, c, 2));
    assert(arg_ok(kn, mem, l, nr, v, c, 3) && arg_ok(kn, mem, l, nr, v, c, 4) && arg_ok(kn, mem, l, nr, v, c, 5));
    assert(outputs(c).len() == 0);
}

/// One more mapping changes no object.
#[verifier::spinoff_prover]
proof fn lemma_mapped_ptrs(kn: Known, mem: Mem, l: Lie, n: nat, r: nat, top: int)
    ensures
        ptrs_stay(kn, mem, l, with_map(mem, n, r), l), mem_apart(mem) ==> mem_apart(with_map(mem, n, r)), whole_objs(mem) ==> whole_objs(with_map(mem, n, r)),
        low(mem, l, top) ==> low(with_map(mem, n, r), l, top),
{
    let mem2 = with_map(mem, n, r);
    assert(mem2.objs == mem.objs);
    assert forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) implies ptr_rep(kn, mem2, l, p, y) by {
        if let Some(ctmir::sem_eff::Prov::Obj { id, .. }) = p.prov { assert(frozen(mem2, id) == frozen(mem, id)); }
    }
    assert forall|k: nat| #[trigger] is_block(mem2, l, k) == is_block(mem, l, k) by {}
}

// ---- the end ----

/// The code: an `i32`, of which the machine's register holds nothing above.
pub open spec fn same32(n: nat, r: u64) -> bool { n % 0x1_0000_0000 == r as nat % 0x1_0000_0000 }

/// MIR's exchange for the exit with the code `n`.
pub open spec fn exit_q(n: nat) -> ctmir::sem_eff::IoCall { ctmir::sem_eff::IoCall { nr: es::nr_exit() as u64, args: seq![es::u(es::low32(n))], sent: seq![] } }

proof fn lemma_exit_io(s: MState, a: MState, n: nat)
    requires same32(n, s.gpr[7]), s.gpr.len() == 16,
    ensures io_abs(exit_call(s), a) == Some((call_in(exit_q(n)), IoRet { ret: a.gpr[0], got: seq![] })),
{
    let c = exit_call(s);
    assert(c.gpr[0] == SYS_EXIT_GROUP && c.gpr[7] == s.gpr[7]);
    assert(io_args(c) =~= seq![es::u(es::low32(n))]);
    assert(io_sent(c) =~= seq![]);
    assert(io_got(c, a) =~= seq![]);
}

#[verifier::spinoff_prover]
proof fn lemma_call_exit(m: ctmir::mir::MirCrate, e: EEnv, c: ctmir::sem_eff::Cfg, mem: Mem, fr: EFr, t: Tgt, d: Pl, k: Option<nat>, n: nat, r: ctmir::sem_eff::IoRet)
    requires
        t.j < m.insts@.len(), ctmir::sem_eff_leaf::leaf_of(m.insts@[t.j as int]) == Some(Leaf::Exit), !panics(m.insts@[t.j as int]), t.vs.len() == 1, num_arg(t.vs[0]) == Ok::<nat, Er>(n),
        (e.io)(c.io, exit_q(n)) == r,
    ensures call(m, e, c, mem, fr, t, Some(d), k) == St::Halt(EOut::Exit(c.io.push((exit_q(n), r)))),
{
    hide(ctmir::sem_eff_leaf::leaf_of);
    hide(panics);
    hide(num_arg);
    hide(enter);
    hide(ctmir::sem_eff_ev::set);
}

/// The machine makes no exchange from `s` on.
pub open spec fn silent(w: Side, s: MState, k: nat) -> bool { forall|m: nat| (#[trigger] run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, m)).calls.len() == 0 }

/// The machine's side of an exit.
#[verifier::spinoff_prover]
proof fn lemma_exit_mach(img: Image, w: Side, lay: Layout, sym: u64, p: Pt, s: MState, n: nat, h0: How) -> (r: (MState, How, ctmir::sem_eff::IoRet, ctmir::sem_eff::Io))
    requires
        at_asm(img, w, lay, sym, exit_code(), s), leads(w.z, p.s, p.k, s, h0.tr, seq![], h0.b), same32(n, s.gpr[7]),
    ensures
        r.1.a == 1, r.3 == p.c.io.push((exit_q(n), r.2)), mach(w, p, r.0, r.3, r.1),
        silent(w, r.0, p.k + r.1.cs.len()),
{
    hide(inside);
    hide(io_abs);
    hide(sys_post);
    hide(exit_code);
    hide(run);
    let z = fix_asm(w, lay, sym, exit_code(), s);
    lemma_inside(img, w, lay, sym, exit_code(), s);
    let (a, tr) = lemma_exit_from(z, s, p.k);
    let (c, e0) = (exit_call(s), Seq::<(MState, MState)>::empty());
    let cs = seq![(c, a)];
    lemma_leads_as(w.z, z, s, p.k, a, tr, cs, 2);
    assert(p.k + e0.len() == p.k);
    lemma_leads_trans(w.z, p.s, p.k, s, h0.tr, e0, h0.b, a, tr, cs, 2);
    assert(e0 + cs =~= cs);
    let (q, x) = (exit_q(n), ctmir::sem_eff::IoRet { ret: a.gpr[0], got: seq![] });
    lemma_exit_io(s, a, n);
    lemma_io_one(c, a);
    lemma_io_more(p.c.io, q, x);
    let h = How { a: 1, b: h0.b + 2, tr: h0.tr + tr, cs };
    assert forall|m: nat| (#[trigger] run(w.z.ctx, w.z.e, a, w.z.ret, w.z.rsp0, p.k + h.cs.len(), m)).calls.len() == 0 by {
        if m == 0 { reveal_with_fuel(run, 1); } else { assert(run(z.ctx, z.e, a, z.ret, z.rsp0, p.k + 1, m).calls.len() == 0); }
    }
    (a, h, x, p.c.io.push((q, x)))
}

/// MIR's side.
#[verifier::spinoff_prover]
proof fn lemma_exit_mir(w: Side, p: Pt, e: EEnv, mem: Mem, t: Tgt, fr: EFr, d: Pl, k: Option<nat>, n: nat, x: ctmir::sem_eff::IoRet)
    requires
        is_leaf_of(w, t, Leaf::Exit), !panics(w.m.insts@[t.j as int]), t.vs.len() == 1, num_at(t.vs, 0, n), follows(w.fx, e, p.ch, p.c.io.push((exit_q(n), x))),
        follows(w.fx, e, p.ch, p.c.io) ==> comes_to(w, p, e, mem, fr, t, d, k),
    ensures adv(w.m, e, p.c, 1) == St::Halt(EOut::Exit(p.c.io.push((exit_q(n), x)))),
{
    hide(panics);
    hide(num_arg);
    hide(step);
    hide(call);
    hide(ctmir::sem_eff_leaf::leaf_of);
    lemma_less_io(w, e, p.ch, p.c.io, exit_q(n), x);
    lemma_adv1(w, e, p);
    lemma_asked_so(w, e, p.ch, p.c.io, exit_q(n), x);
    lemma_call_exit(w.m, e, p.c, mem, fr, t, d, k, n, x);
}

/// MIR's side, for every environment.
#[verifier::spinoff_prover]
proof fn lemma_exit_all(w: Side, p: Pt, mem: Mem, t: Tgt, fr: EFr, d: Pl, k: Option<nat>, n: nat, x: ctmir::sem_eff::IoRet, io1: ctmir::sem_eff::Io)
    requires
        io1 == p.c.io.push((exit_q(n), x)), is_leaf_of(w, t, Leaf::Exit), !panics(w.m.insts@[t.j as int]), t.vs.len() == 1, num_at(t.vs, 0, n),
        forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, p.c.io) ==> comes_to(w, p, e, mem, fr, t, d, k),
    ensures forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, io1) ==> adv(w.m, e, p.c, 1) == St::Halt(EOut::Exit(io1)),
{
    hide(panics);
    hide(num_at);
    hide(comes_to);
    hide(is_leaf_of);
    hide(follows);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, io1) implies adv(w.m, e, p.c, 1) == St::Halt(EOut::Exit(io1)) by { lemma_exit_mir(w, p, e, mem, t, fr, d, k, n, x); }
}

#[verifier::spinoff_prover]
proof fn lemma_ends(w: Side, p: Pt, io1: ctmir::sem_eff::Io, a: MState, h: How)
    requires
        h.a == 1, mach(w, p, a, io1, h), silent(w, a, p.k + h.cs.len()),
        forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, io1) ==> adv(w.m, e, p.c, 1) == St::Halt(EOut::Exit(io1)),
    ensures ending(w, p, p.ch, EOut::Exit(io1), a, h),
{
    hide(follows);
    hide(run);
    hide(mach);
    lemma_prefix_refl(p.ch.ob);
    lemma_prefix_refl(p.ch.mp);
    reveal(ending);
}

/// **`rt_exit`** ends both runs with one exchange, and the machine makes no other.
#[verifier::spinoff_prover]
pub proof fn thm_piece_exit(img: Image, w: Side, lay: Layout, sym: u64, p: Pt, mem: Mem, s: MState, t: Tgt, fr: EFr, d: Pl, k: Option<nat>, n: nat, h0: How) -> (r: (EOut, MState, How))
    requires
        at_asm(img, w, lay, sym, exit_code(), s), leads(w.z, p.s, p.k, s, h0.tr, seq![], h0.b),
        is_leaf_of(w, t, Leaf::Exit), !panics(w.m.insts@[t.j as int]), t.vs.len() == 1, num_at(t.vs, 0, n), same32(n, s.gpr[7]),
        forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, p.c.io) ==> comes_to(w, p, e, mem, fr, t, d, k),
    ensures ending(w, p, p.ch, r.0, r.1, r.2), r.0 is Exit,
{
    hide(panics);
    hide(num_at);
    hide(step);
    hide(same32);
    hide(exit_q);
    hide(comes_to);
    hide(at_asm);
    hide(silent);
    hide(is_leaf_of);
    hide(follows);
    hide(mach);
    let (a, h, x, io1) = lemma_exit_mach(img, w, lay, sym, p, s, n, h0);
    lemma_exit_all(w, p, mem, t, fr, d, k, n, x, io1);
    lemma_ends(w, p, io1, a, h);
    (EOut::Exit(io1), a, h)
}

/// Who follows a longer list of exchanges follows a shorter.
proof fn lemma_less_io(w: Side, e: EEnv, ch: Ch, io: ctmir::sem_eff::Io, q: ctmir::sem_eff::IoCall, r: ctmir::sem_eff::IoRet)
    requires follows(w.fx, e, ch, io.push((q, r))),
    ensures follows(w.fx, e, ch, io),
{
    let l = io.push((q, r));
    assert forall|j: int| 0 <= j < io.len() implies (e.io)(io.take(j), (#[trigger] io[j]).0) == io[j].1 by { assert(l[j] == io[j]); assert(l.take(j) =~= io.take(j)); }
}

} // verus!
