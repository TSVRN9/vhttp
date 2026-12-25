//! The system-call wrappers in the image (docs/x86/runtime.md §3): `rt_sys6` makes one call with its arguments moved to the
//! kernel's registers and returns the kernel's answer; `rt_exit` makes exit_group(2) and never goes on, since a UD2
//! follows the SYSCALL (`sys::sys_post` lets the model run on past that call). `check_sys` compares the bytes.
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, sysv_ret};
use crate::abi::Layout;
use crate::asm::Contract;
#[cfg(verus_keep_ghost)]
use crate::asm::{asm_entry, asm_returns, asm_row};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
use crate::mem_img::{holds_x, img_ok_x};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds, lemma_state0, state0};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::mem_tr::*;
#[cfg(verus_keep_ghost)]
use crate::rt_code::*;
use crate::rt_code::{exit_code_x, sys6_code_x};
#[cfg(verus_keep_ghost)]
use crate::rt_more::*;
#[cfg(verus_keep_ghost)]
use crate::rt_run::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
use crate::step::{End, Env, RunOut};
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use vstd::prelude::*;

verus! {

// ---- rt_sys6(number, a0, .., a5) ----

/// The state at the SYSCALL of `rt_sys6` entered in `s`: the number in rax, the arguments in the kernel's registers, the
/// last one from the stack (psABI §3.2.3, §A.2.1).
pub open spec fn sys6_call(s: MState) -> MState {
    let g = s.gpr;
    MState {
        rip: wrap(s.rip + 0x19),
        gpr: g.update(0, g[7]).update(7, g[6]).update(6, g[2]).update(2, g[1]).update(10, g[8]).update(8, g[9])
            .update(9, le_bytes(s.mem, wrap(g[4] + 8), 8) as u64),
        ..s
    }
}

/// The ABI's entry (DF clear, psABI §3.2.1), `sys_pre` of that state, and the kernel is not handed the return address to write over.
pub open spec fn sys6_pre(s: MState) -> bool {
    &&& state_ok(s) && !s.df && mapped(s, s.gpr[4], 16)
    &&& sys_pre(sys6_call(s))
    &&& forall|k: int| 0 <= k < 8 ==> !in_outputs(sys6_call(s), #[trigger] wrap(s.gpr[4] + k))
}

/// One call was made, that one, and the kernel's answer is the return state but for the return itself.
pub open spec fn sys6_post(s: MState, r: MState, cs: Seq<(MState, MState)>) -> bool {
    &&& cs.len() == 1 && cs[0].0 == sys6_call(s)
    &&& sys_post(cs[0].0, cs[0].1) && sys_ret(cs[0].0, cs[0].1) && state_ok(cs[0].1)
    &&& r == after_ret(cs[0].1)
    &&& sysv_ret(s, r)
}

/// What the kernel sees leaks and nothing else: the number and as many arguments as it has.
pub open spec fn sys6_leak(at: u64, rsp: u64, v: Seq<u64>) -> Seq<Leak> {
    seq![p(at, 0x0), p(at, 0x3), p(at, 0x6), p(at, 0x9), p(at, 0xc), p(at, 0xf), p(at, 0x12), Leak::Rd(wrap(rsp + 8), 8), p(at, 0x17), Leak::Vt(v),
        p(at, 0x19), vt0(), Leak::Rd(rsp, 8)]
}

pub open spec fn sys6_contract() -> Contract {
    Contract {
        pre: |s: MState| sys6_pre(s),
        post: |s: MState, r: MState, cs: Seq<(MState, MState)>| sys6_post(s, r, cs),
        pubs: |s: MState| sys_args(sys6_call(s)),
        leak: |at: u64, rsp: u64, v: Seq<u64>| sys6_leak(at, rsp, v),
    }
}

/// The bytes a call hands to the kernel to write are writable.
pub proof fn lemma_outputs_wr(s: MState, a: u64)
    requires sys_pre(s), in_outputs(s, a),
    ensures s.wr.contains(a),
{
    let j = choose|j: int| 0 <= j < outputs(s).len() && in_range((#[trigger] outputs(s)[j]).0, outputs(s)[j].1, a);
    let (q, n) = outputs(s)[j];
    assert(n > 0);
    assert(can_write(s, q, n));
    assert(wrap(q + (a - q)) == a);
}

/// After any allowed answer the bytes that were mapped and not writable are as they were, and so is any mapped byte
/// outside the outputs.
#[verifier::spinoff_prover]
pub proof fn lemma_answer(s: MState, s2: MState, a: u64)
    requires sys_pre(s), sys_post(s, s2), s.mem.dom().contains(a),
    ensures
        s2.mem.dom().contains(a), !in_outputs(s, a) ==> s2.mem[a] == s.mem[a],
        !s.wr.contains(a) ==> !s2.wr.contains(a) && s2.mem[a] == s.mem[a],
{
    hide(outputs);
    if in_outputs(s, a) { lemma_outputs_wr(s, a); }
    if s.gpr[0] == SYS_MMAP && !is_err(s2.gpr[0]) {
        assert(!in_range(s2.gpr[0], page_up(arg(s, 1)), a));
    }
}

/// The code is in place after a call.
pub proof fn lemma_code_answer(z: Fix, s: MState, s2: MState)
    requires code_in(z, s.mem, s.wr), sys_pre(s), sys_post(s, s2),
    ensures code_in(z, s2.mem, s2.wr),
{
    assert forall|o: int| 0 <= o < z.bs.len() implies {
        let a = #[trigger] pc(z, o);
        s2.mem.dom().contains(a) && z.ctx.code.contains(a) && !s2.wr.contains(a) && s2.mem[a] == z.bs[o]
    } by {
        lemma_answer(s, s2, pc(z, o));
    }
}

/// `rt_sys6` up to its SYSCALL.
#[verifier::spinoff_prover]
proof fn sys6_head(z: Fix, s: MState) -> (t: Tr)
    requires inside(z, s), s.rip == z.at, z.bs == sys6_code(), sys6_pre(s),
    ensures
        ok(t), t.z == z, t.s0 == s, t.m == 7, t.s.rip == pc(z, 0x17), at_sys(z, t.s, 0x17) == sys6_call(s),
        t.tr == seq![p(z.at, 0x0), p(z.at, 0x3), p(z.at, 0x6), p(z.at, 0x9), p(z.at, 0xc), p(z.at, 0xf), p(z.at, 0x12),
            Leak::Rd(wrap(s.gpr[4] + 8), 8)],
{
    hide(dec0);
    hide(code_in);
    hide(sys6_code);
    hide(sys_pre);
    hide(in_outputs);
    hide(le_bytes);
    assert(z.at + z.bs.len() <= u64::MAX && z.bs.len() == 41) by { reveal(code_in); sys6_dec(0); }
    assert(pc(z, 0) == z.at);
    sys6_dec(0x0);
    sys6_dec(0x3);
    sys6_dec(0x6);
    sys6_dec(0x9);
    sys6_dec(0xc);
    sys6_dec(0xf);
    sys6_dec(0x12);
    let t0 = x_start(z, s);
    let t1 = x_mov(t0, 0x0, Gpr::Rax, rg(Gpr::Rdi), 3);
    let t2 = x_mov(t1, 0x3, Gpr::Rdi, rg(Gpr::Rsi), 3);
    let t3 = x_mov(t2, 0x6, Gpr::Rsi, rg(Gpr::Rdx), 3);
    let t4 = x_mov(t3, 0x9, Gpr::Rdx, rg(Gpr::Rcx), 3);
    let t5 = x_mov(t4, 0xc, Gpr::R10, rg(Gpr::R8), 3);
    let t6 = x_mov(t5, 0xf, Gpr::R8, rg(Gpr::R9), 3);
    assert(mapped(t6.s, wrap(s.gpr[4] + 8), 8)) by {
        assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(wrap(s.gpr[4] + 8) + k)) by {
            assert(wrap(wrap(s.gpr[4] + 8) + k) == wrap(s.gpr[4] + (8 + k)));
        }
    }
    let t7 = x_ldd(t6, 0x12, Gpr::R9, Gpr::Rsp, 8, 5);
    let c = sys6_call(s);
    assert(at_sys(z, t7.s, 0x17).gpr =~= c.gpr);
    assert(pc(z, 0x19) == wrap(s.rip + 0x19));
    assert(t7.tr =~= seq![p(z.at, 0x0), p(z.at, 0x3), p(z.at, 0x6), p(z.at, 0x9), p(z.at, 0xc), p(z.at, 0xf), p(z.at, 0x12),
        Leak::Rd(wrap(s.gpr[4] + 8), 8)]);
    t7
}

/// **`rt_sys6`**, from its entry to its return, 9 steps, as part of any run `z` that does not end inside it.
#[verifier::spinoff_prover]
pub proof fn lemma_sys6(z: Fix, s: MState, k: nat) -> (r: MState)
    requires
        inside(z, s), s.rip == z.at, z.bs == sys6_code(), sys6_pre(s), env_ok(z.e),
    ensures ({
        let c = sys6_call(s);
        let cs = seq![(c, (z.e.ans)(k, c))];
        &&& leads(z, s, k, r, sys6_leak(z.at, s.gpr[4], sys_args(c)), cs, 9)
        &&& r.rip == le_bytes(s.mem, s.gpr[4], 8) && r.gpr[4] == wrap(s.gpr[4] + 8)
        &&& sys6_post(s, r, cs)
    }),
{
    hide(dec0);
    hide(code_in);
    hide(sys6_code);
    hide(sys_pre);
    hide(sys_post);
    hide(sys_args);
    hide(in_outputs);
    hide(le_bytes);
    let c = sys6_call(s);
    let t = sys6_head(z, s);
    x_done(t);
    lemma_leads_goes(z, z, s, k, t.s, t.tr, 7);
    sys6_dec(0x17);
    sys6_dec(0x19);
    lemma_sys_step(z, t.s, k, 0x17);
    let a = (z.e.ans)(k, c);
    let cs = seq![(c, a)];
    let e1 = seq![p(z.at, 0x17), Leak::Vt(sys_args(c))];
    assert(k + Seq::<(MState, MState)>::empty().len() == k);
    lemma_leads_trans(z, s, k, t.s, t.tr, seq![], 7, a, e1, cs, 1);
    assert(state_ok(a) && sys_ret(c, a) && sys_post(c, a));
    lemma_code_answer(z, c, a);
    assert(inside(z, a));
    assert forall|j: int| 0 <= j < 8 implies s.mem[#[trigger] wrap(s.gpr[4] + j)] == a.mem[wrap(s.gpr[4] + j)] && a.mem.dom().contains(wrap(s.gpr[4] + j)) by {
        assert(!in_outputs(c, wrap(s.gpr[4] + j)));
        lemma_answer(c, a, wrap(s.gpr[4] + j));
    }
    lemma_le_same(s.mem, a.mem, s.gpr[4], 8);
    lemma_le_max(s.mem, s.gpr[4]);
    let u = x_start(z, a);
    x_ret(u, 0x19, 1);
    let r = after_ret(a);
    let e2 = seq![] + seq![p(z.at, 0x19), vt0(), Leak::Rd(s.gpr[4], 8)];
    lemma_leads_goes(z, z, a, k + 1, r, e2, 1);
    let c0 = Seq::<(MState, MState)>::empty() + cs;
    assert(c0.len() == 1);
    lemma_leads_trans(z, s, k, a, t.tr + e1, c0, 8, r, e2, seq![], 1);
    assert(c0 + seq![] =~= cs);
    assert(t.tr + e1 + e2 =~= sys6_leak(z.at, s.gpr[4], sys_args(c)));
    r
}

// ---- rt_exit(code) ----

/// From every entry the run makes one system call, exit_group with the argument, and gets no further.
pub open spec fn exit_ok(img: Image, sym: u64) -> bool {
    forall|e: Env, lay: Layout, s: MState, n: nat|
        env_ok(e) && #[trigger] loaded(img, lay.base, s) && s.rip == wrap(lay.base + sym) && lay.rsp == s.gpr[4] && state_ok(s) && n >= 3 ==> {
            let o = #[trigger] run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n);
            &&& o.end is Faulted
            &&& o.calls.len() == 1 && o.calls[0].0.gpr[0] == SYS_EXIT_GROUP && o.calls[0].0.gpr[7] == s.gpr[7]
        }
}

/// The state at the SYSCALL of `rt_exit` entered in `s`.
pub open spec fn exit_call(s: MState) -> MState { MState { rip: wrap(s.rip + 7), gpr: s.gpr.update(0, SYS_EXIT_GROUP), ..s } }

/// `rt_exit`, as part of any run `z`: two steps with the one call, after which the machine makes no other.
#[verifier::spinoff_prover]
pub proof fn lemma_exit_from(z: Fix, s: MState, k: nat) -> (r: (MState, Seq<Leak>))
    requires inside(z, s), s.rip == z.at, z.bs == exit_code(), env_ok(z.e),
    ensures ({
        let (c, a) = (exit_call(s), r.0);
        &&& leads(z, s, k, a, r.1, seq![(c, a)], 2) && sys_post(c, a) && sys_ret(c, a)
        &&& forall|n: nat| n > 0 ==> #[trigger] run(z.ctx, z.e, a, z.ret, z.rsp0, k + 1, n) == (RunOut { trace: seq![], calls: seq![], end: End::Faulted })
    }),
{
    hide(dec0);
    hide(code_in);
    hide(exit_code);
    hide(run);
    hide(sys_post);
    assert(pc(z, 0) == z.at);
    exit_dec(0x0);
    exit_dec(0x5);
    exit_dec(0x7);
    let t0 = x_start(z, s);
    let t = x_movi(t0, 0x0, Gpr::Rax, 0xe7, 5);
    x_done(t);
    lemma_leads_goes(z, z, s, k, t.s, t.tr, 1);
    let c = at_sys(z, t.s, 0x5);
    assert(z.at + 24 <= u64::MAX) by { reveal(code_in); }
    assert(pc(z, 0x7) == wrap(s.rip + 7));
    assert(c.gpr =~= exit_call(s).gpr);
    assert(c == exit_call(s));
    lemma_sys_step(z, t.s, k, 0x5);
    let a = (z.e.ans)(k, c);
    let (cs, e1) = (seq![(c, a)], seq![p(z.at, 0x5), Leak::Vt(sys_args(c))]);
    let c0 = Seq::<(MState, MState)>::empty();
    assert(k + c0.len() == k);
    lemma_leads_trans(z, s, k, t.s, t.tr, c0, 1, a, e1, cs, 1);
    assert(c0 + cs =~= cs);
    assert(sys_ret(c, a) && sys_post(c, a));
    assert(sys_pre(c));
    lemma_code_answer(z, c, a);
    assert(inside(z, a));
    assert forall|n: nat| n > 0 implies #[trigger] run(z.ctx, z.e, a, z.ret, z.rsp0, k + 1, n) == (RunOut { trace: seq![], calls: seq![], end: End::Faulted }) by { lemma_ud2(z, a, k + 1, 0x7, n); }
    (a, t.tr + e1)
}

pub proof fn lemma_exit(z: Fix, s: MState, n: nat)
    requires inside(z, s), s.rip == z.at, z.bs == exit_code(), env_ok(z.e), n >= 3,
    ensures ({
        let o = run(z.ctx, z.e, s, z.ret, z.rsp0, 0, n);
        &&& o.end is Faulted
        &&& o.calls.len() == 1 && o.calls[0].0.gpr[0] == SYS_EXIT_GROUP && o.calls[0].0.gpr[7] == s.gpr[7]
    }),
{
    hide(run);
    hide(inside);
    let (a, tr) = lemma_exit_from(z, s, 0);
    assert(s.gpr.len() == 16) by { reveal(inside); }
    let cs = seq![(exit_call(s), a)];
    reveal(leads);
    let q = run(z.ctx, z.e, a, z.ret, z.rsp0, 1, (n - 2) as nat);
    assert(q == (RunOut { trace: seq![], calls: seq![], end: End::Faulted }));
    assert(run(z.ctx, z.e, s, z.ret, z.rsp0, 0, (n - 2) as nat + 2) == RunOut { trace: tr + q.trace, calls: cs + q.calls, end: q.end });
    assert(cs + q.calls =~= cs);
}

// ---- the check ----

pub open spec fn sys_ok(img: Image, sys6: u64, exit: u64) -> bool { asm_row(img, sys6, sys6_contract()) && exit_ok(img, exit) }

#[verifier::spinoff_prover]
proof fn lemma_sys6_returns(img: Image, sym: u64, e: Env, lay: Layout, s: MState)
    requires holds(img, sym, sys6_code()), asm_entry(img, sym, sys6_contract(), e, lay, s),
    ensures asm_returns(img, sys6_contract(), e, lay, s, 9),
{
    let z = Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: s.rip, bs: sys6_code() };
    lemma_holds(img, sym, z, lay.base, s);
    let r = lemma_sys6(z, s, 0);
    let c = sys6_call(s);
    let cs = seq![(c, (e.ans)(0, c))];
    reveal(leads);
    let q = run(z.ctx, e, r, z.ret, z.rsp0, 1, 0);
    assert(q == RunOut { trace: seq![], calls: seq![], end: End::Returned(r) }) by { reveal_with_fuel(run, 1); }
    let tr = sys6_leak(s.rip, s.gpr[4], sys_args(c));
    assert(cs.len() == 1);
    assert(run(z.ctx, z.e, s, z.ret, z.rsp0, 0, 0 + 9) == RunOut { trace: tr + q.trace, calls: cs + q.calls, end: q.end });
    assert(tr + q.trace =~= tr);
    assert(cs + q.calls =~= cs);
}

/// An entry: close(0), which needs no pointer.
#[verifier::spinoff_prover]
proof fn lemma_sys6_entry(img: Image, sym: u64)
    requires img_ok(img),
    ensures exists|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, sys6_contract(), e, lay, s),
{
    hide(loaded);
    hide(env_ok);
    hide(le_bytes);
    lemma_state0(img, sym);
    lemma_env_sat();
    let e = choose|e: Env| env_ok(e);
    let s0 = state0(img, sym);
    let s = MState { gpr: s0.gpr.update(7, SYS_CLOSE), ..s0 };
    assert(loaded(img, 0, s)) by { reveal(loaded); }
    let c = sys6_call(s);
    assert(c.gpr[0] == SYS_CLOSE);
    assert(outputs(c).len() == 0);
    let lay = Layout { base: 0, fs: 0, ret: le_bytes(s.mem, s.gpr[4], 8) as u64, rsp: s.gpr[4], stk: 0, ptrs: seq![], args: seq![] };
    lemma_le_max(s.mem, s.gpr[4]);
    assert(sys6_pre(s));
    assert(asm_entry(img, sym, sys6_contract(), e, lay, s));
}

/// `rt_exit` entered at `s`: the call is made and the UD2 after it faults.
#[verifier::spinoff_prover]
proof fn lemma_exit_at(img: Image, sym: u64, e: Env, lay: Layout, s: MState, n: nat)
    requires holds(img, sym, exit_code()), env_ok(e), loaded(img, lay.base, s), s.rip == wrap(lay.base + sym), lay.rsp == s.gpr[4], state_ok(s), n >= 3,
    ensures ({
        let o = run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n);
        o.end is Faulted && o.calls.len() == 1 && o.calls[0].0.gpr[0] == SYS_EXIT_GROUP && o.calls[0].0.gpr[7] == s.gpr[7]
    }),
{
    hide(loaded);
    hide(env_ok);
    hide(state_ok);
    hide(holds);
    hide(run);
    let z = Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: s.rip, bs: exit_code() };
    lemma_holds(img, sym, z, lay.base, s);
    lemma_exit(z, s, n);
}

#[verifier::spinoff_prover]
proof fn lemma_exit_ok(img: Image, sym: u64)
    requires holds(img, sym, exit_code()),
    ensures exit_ok(img, sym),
{
    hide(loaded);
    hide(env_ok);
    hide(state_ok);
    hide(holds);
    hide(run);
    assert forall|e: Env, lay: Layout, s: MState, n: nat|
        env_ok(e) && #[trigger] loaded(img, lay.base, s) && s.rip == wrap(lay.base + sym) && lay.rsp == s.gpr[4] && state_ok(s) && n >= 3 implies {
            let o = #[trigger] run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n);
            &&& o.end is Faulted
            &&& o.calls.len() == 1 && o.calls[0].0.gpr[0] == SYS_EXIT_GROUP && o.calls[0].0.gpr[7] == s.gpr[7]
        } by {
        lemma_exit_at(img, sym, e, lay, s, n);
    }
}

/// The image can be loaded and holds the two wrappers at their symbols: `rt_exit` with a UD2 after its SYSCALL.
pub fn check_sys(img: &Image, sys6: u64, exit: u64) -> (r: bool)
    ensures r ==> sys_ok(*img, sys6, exit),
{
    let (a, b) = (sys6_code_x(), exit_code_x());
    let ok = img_ok_x(img) && holds_x(img, sys6, &a) && holds_x(img, exit, &b);
    proof {
        if ok {
            lemma_exit_ok(*img, exit);
            lemma_sys6_entry(*img, sys6);
            assert forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(*img, sys6, sys6_contract(), e, lay, s) implies
                exists|n: nat| #[trigger] asm_returns(*img, sys6_contract(), e, lay, s, n) by {
                lemma_sys6_returns(*img, sys6, e, lay, s);
            }
        }
    }
    ok
}

} // verus!
