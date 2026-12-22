//! Two more of the runtime's calls (docs/x86/runtime.md §6): `Asm::exit`, which ends the process, and `rt_start`, which `_start` calls and
//! which calls the verified `rt::start::main` with the records and the mode.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{loaded, stays_w};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds};
use crate::mem_img::{holds_x, img_ok_x};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::rt_code::exit_code_x;
#[cfg(verus_keep_ghost)]
use crate::rt_code::exit_code;
#[cfg(verus_keep_ghost)]
use crate::rt_glue::{at_v, holds_g};
use crate::rt_glue_at::*;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::lemma_exit;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
use crate::step::{End, Env, RunOut};
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use crate::tv_glue::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- a call with nothing after it ----

/// The stack such a function uses: a push that keeps `rsp` a multiple of 16, and the return address of its own call.
pub const DOWN: u64 = 16;

/// The function has called `to`: rdi and rsi are as at entry, and nothing was written but its own stack.
pub open spec fn call_way(to: u64, ns: Seq<Node>, w: Way) -> bool {
    let g = w.m.g@;
    &&& !w.ret && w.m.pc == to && w.m.log@.len() == 0 && g.len() == 16 && plain_ls(ns, w.ls@)
    &&& at_v(ns, g, 7, (V_GPR + 7) as usize) && at_v(ns, g, 6, (V_GPR + 6) as usize)
    &&& g[4] < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, g[4]) == wrap(q.vars[3] - DOWN)
}

fn call_way_x(to: u64, a: &Arena, w: &Way) -> (r: bool)
    requires a.wf(), w.m.g@.len() == 16,
    ensures r ==> call_way(to, a.ns@, *w),
{
    if w.ret || w.m.pc != to || w.m.log.len() != 0 || !plain_ls_x(a, &w.ls) || !is_var(a, w.m.g[7], V_GPR + 7) || !is_var(a, w.m.g[6], V_GPR + 6) { return false; }
    let t = w.m.g[4];
    if t >= a.ns.len() { return false; }
    match crate::tv_step_opnd::resolve(a, t) { Some(c) => c == 0u64.wrapping_sub(DOWN), None => false }
}

pub open spec fn call_walk(img: Image, to: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, w: Way) -> bool {
    holds_g(img, g) && g.up == 0 && g.stk == DOWN && m_in(n0, m, g.sym) && walked(g, n0, seq![], m, seq![], n1, seq![w]) && call_way(to, n1, w)
}

/// `u` differs from `s` in the stack below `rsp`, `down` bytes, in registers and in flags.
pub open spec fn stacked(s: MState, u: MState, down: int) -> bool {
    u.mem.dom() == s.mem.dom() && u.wr == s.wr && forall|a: u64| !(s.gpr[4] - down <= a < s.gpr[4]) ==> #[trigger] u.mem[a] == s.mem[a]
}

/// The image stays loaded under writes to writable bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_still_loaded(img: Image, base: u64, s: MState, u: MState)
    requires loaded(img, base, s), u.mem.dom() == s.mem.dom(), u.wr == s.wr, forall|a: u64| s.mem.dom().contains(a) && !s.wr.contains(a) ==> #[trigger] u.mem[a] == s.mem[a],
    ensures loaded(img, base, u),
{
    hide(crate::elf::rel_byte);
    hide(crate::elf::file_byte);
}

proof fn lemma_room(s: MState, n: u64, a: u64)
    requires room(s, s.gpr[4] as int, n),
    ensures s.gpr[4] - n <= a < s.gpr[4] ==> s.wr.contains(a),
{
    if s.gpr[4] - n <= a < s.gpr[4] { let t = s.gpr[4] as int; assert(t - n <= a < t); assert(s.mem.dom().contains(a)); }
}

/// The run from the entry `s` to the entry of `to`.
#[verifier::spinoff_prover]
proof fn lemma_call_run(img: Image, to: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, w: Way, e: Env, lay: Layout, s: MState) -> (r: (MState, nat))
    requires call_walk(img, to, g, n0, m, n1, w), enters(img, g.sym, lay, s), abi_in(s), room(s, s.gpr[4] as int, DOWN),
    ensures ({
        let (u, n) = r;
        &&& goes(fix_of(img, g, e, lay, s), s, u, sl_vals(n1, lq(lay.base, lay.rsp), w.ls@), n)
        &&& loaded(img, lay.base, u) && u.rip == wrap(lay.base + to) && state_ok(u) && !u.df && stacked(s, u, DOWN as int)
        &&& u.gpr[4] == s.gpr[4] - DOWN && u.gpr[7] == s.gpr[7] && u.gpr[6] == s.gpr[6]
    }),
{
    hide(loaded);
    hide(holds);
    let l2 = lay_of(lay, DOWN);
    let z = fix_of(img, g, e, lay, s);
    let q = vq(g.gs@, l2, s, seq![]);
    lemma_here(img, g, e, lay, s, n0, m);
    reveal(walked);
    let ws = seq![w];
    let (k, u, n) = choose|k: int, u: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, z, n1, q, l2, s, ws[k], s, u, n);
    assert(ws[k] == w);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == s.gpr[i] by {}
    let gg = w.m.g@;
    assert forall|i: int| 0 <= i < 16 implies u.gpr[i] == val(n1, q, #[trigger] gg[i]) by {}
    assert(u.gpr[7] == s.gpr[7] && u.gpr[6] == s.gpr[6]) by { let _ = (gg[7], gg[6]); assert(q.vars[V_GPR + 7] == s.gpr[7]); assert(q.vars[V_GPR + 6] == s.gpr[6]); }
    assert(u.gpr[4] == s.gpr[4] - DOWN) by { let _ = gg[4]; }
    assert forall|a: u64| !(s.gpr[4] - DOWN <= a < s.gpr[4]) implies #[trigger] u.mem[a] == s.mem[a] by { assert(!own(l2, a)); }
    assert forall|a: u64| !s.wr.contains(a) implies #[trigger] u.mem[a] == s.mem[a] by { lemma_room(s, DOWN, a); }
    lemma_still_loaded(img, lay.base, s, u);
    (u, n)
}

fn check_call(img: &Image, to: u64, sym: u64) -> (r: Option<Ghost<(Gl, Seq<Node>, MS, Seq<Node>, Way)>>)
    requires img_ok(*img),
    ensures r matches Some(x) ==> call_walk(*img, to, x@.0, x@.1, x@.2, x@.3, x@.4) && x@.0.sym == sym,
{
    hide(holds);
    let mut stops: Vec<u64> = Vec::new();
    stops.push(to);
    proof { assert(crate::tv_rom::segs_apart(*img)); }
    let none: Vec<Rg> = Vec::new();
    proof { assert(none@ =~= seq![]); }
    let g = match code_of_x(img, sym, DOWN, 0, none, stops) { Some(g) => g, None => return None };
    let (mut a, m) = enter_x(sym);
    let ghost (n0, m0) = (a.ns@, m);
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    proof { assert(fs@ =~= seq![] && ls@ =~= seq![]); assert(ms_in(a.ns@, g.stk, m)); }
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 64) || ws.len() != 1 { return None; }
    proof { assert(way_in(a.ns@, g.stk, ws@[0])); assert(ws@ =~= seq![ws@[0]]); }
    if !call_way_x(to, &a, &ws[0]) { return None; }
    Some(Ghost((g, n0, m0, a.ns@, ws@[0])))
}

// ---- Asm::exit ----

/// **The row of `Asm::exit(code)`** at `sym`: from every entry the run makes one system call, exit_group with the argument, and gets no further.
pub open spec fn gone(img: Image, sym: u64) -> bool {
    forall|e: Env, lay: Layout, s: MState| env_ok(e) && #[trigger] enters(img, sym, lay, s) && abi_in(s) && room(s, s.gpr[4] as int, DOWN) ==> #[trigger] stops_by(img, e, lay, s)
}

pub open spec fn stops_by(img: Image, e: Env, lay: Layout, s: MState) -> bool {
    exists|m: nat| #[trigger] stops_in(img, e, lay, s, m)
}

pub open spec fn stops_in(img: Image, e: Env, lay: Layout, s: MState, m: nat) -> bool {
    forall|n: nat| n >= m ==> stopped(s, #[trigger] run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n))
}

pub open spec fn stopped(s: MState, o: RunOut) -> bool { o.end is Faulted && o.calls.len() == 1 && o.calls[0].0.gpr[0] == SYS_EXIT_GROUP && o.calls[0].0.gpr[7] == s.gpr[7] }

#[verifier::spinoff_prover]
proof fn lemma_gone(img: Image, exit: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, w: Way, e: Env, lay: Layout, s: MState)
    requires call_walk(img, exit, g, n0, m, n1, w), holds(img, exit, exit_code()), env_ok(e), enters(img, g.sym, lay, s), abi_in(s), room(s, s.gpr[4] as int, DOWN),
    ensures stops_by(img, e, lay, s),
{
    hide(loaded);
    hide(holds);
    hide(run);
    hide(exit_code);
    hide(call_walk);
    hide(env_ok);
    let (u, n1_) = lemma_call_run(img, exit, g, n0, m, n1, w, e, lay, s);
    let z = fix_of(img, g, e, lay, s);
    let y = Fix { sp: u.gpr[4], at: u.rip, bs: exit_code(), ..z };
    lemma_holds(img, exit, y, lay.base, u);
    assert(inside(y, u));
    assert forall|n: nat| n >= 3 + n1_ implies stopped(s, #[trigger] run(ctx_of(img, lay), e, s, lay.ret, lay.rsp, 0, n)) by {
        let k = (n - n1_) as nat;
        lemma_exit(y, u, k);
        reveal(goes);
        assert(run(z.ctx, z.e, s, z.ret, z.rsp0, 0, k + n1_).calls == run(z.ctx, z.e, u, z.ret, z.rsp0, 0, k).calls);
    }
    assert(stops_in(img, e, lay, s, 3 + n1_));
}

/// `Asm::exit` is at `sym`, `rt_exit` at `exit`.
pub fn check_gone(img: &Image, exit: u64, sym: u64) -> (r: bool)
    ensures r ==> gone(*img, sym),
{
    hide(holds);
    let b = exit_code_x();
    if !img_ok_x(img) || !holds_x(img, exit, &b) { return false; }
    match check_call(img, exit, sym) {
        Some(x) => {
            proof {
                let (g, n0, m, n1, w) = x@;
                assert forall|e: Env, lay: Layout, s: MState| env_ok(e) && #[trigger] enters(*img, sym, lay, s) && abi_in(s) && room(s, s.gpr[4] as int, DOWN)
                    implies #[trigger] stops_by(*img, e, lay, s) by { lemma_gone(*img, exit, g, n0, m, n1, w, e, lay, s); }
            }
            true
        },
        None => false,
    }
}

// ---- rt_start ----

/// **The row of `rt_start(records, mode)`** at `sym`: from every entry the run comes, without a system call, to the entry of `main`
/// with the same two arguments, the ABI's alignment again, `rsp` 16 lower, and no byte changed but its own 16 of stack. It goes on from there as a run entered at `main` does.
pub open spec fn starts(img: Image, sym: u64, main: u64) -> bool {
    forall|e: Env, lay: Layout, s: MState| #[trigger] enters(img, sym, lay, s) && abi_in(s) && room(s, s.gpr[4] as int, DOWN) ==> #[trigger] main_from(img, main, e, lay, s)
}

pub open spec fn main_from(img: Image, main: u64, e: Env, lay: Layout, s: MState) -> bool {
    exists|u: MState, tr: Seq<Leak>, n: nat| #[trigger] goes(Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: 0, at: 0, bs: seq![] }, s, u, tr, n) && in_main(img, main, lay, s, u)
}

pub open spec fn in_main(img: Image, main: u64, lay: Layout, s: MState, u: MState) -> bool {
    &&& loaded(img, lay.base, u) && u.rip == wrap(lay.base + main) && abi_in(u) && stacked(s, u, DOWN as int)
    &&& u.gpr[4] == s.gpr[4] - DOWN && u.gpr[7] == s.gpr[7] && u.gpr[6] == s.gpr[6]
}

/// `goes` does not look at the code or at `sp`.
pub proof fn lemma_goes_as(z: Fix, y: Fix, s: MState, u: MState, tr: Seq<Leak>, n: nat)
    requires goes(z, s, u, tr, n), y.ctx == z.ctx, y.e == z.e, y.ret == z.ret, y.rsp0 == z.rsp0,
    ensures goes(y, s, u, tr, n),
{
    hide(run);
    reveal(goes);
    assert forall|k: nat, m: nat| #[trigger] run(y.ctx, y.e, s, y.ret, y.rsp0, k, m + n) == {
        let r = run(y.ctx, y.e, u, y.ret, y.rsp0, k, m);
        RunOut { trace: tr + r.trace, calls: r.calls, end: r.end }
    } by { let _ = run(z.ctx, z.e, s, z.ret, z.rsp0, k, m + n); }
}

pub fn check_start(img: &Image, main: u64, sym: u64) -> (r: bool)
    ensures r ==> starts(*img, sym, main),
{
    hide(holds);
    hide(loaded);
    hide(call_walk);
    if !img_ok_x(img) { return false; }
    match check_call(img, main, sym) {
        Some(x) => {
            proof {
                let (g, n0, m, n1, w) = x@;
                assert forall|e: Env, lay: Layout, s: MState| #[trigger] enters(*img, sym, lay, s) && abi_in(s) && room(s, s.gpr[4] as int, DOWN)
                    implies #[trigger] main_from(*img, main, e, lay, s) by {
                    let (u, n) = lemma_call_run(*img, main, g, n0, m, n1, w, e, lay, s);
                    let z = fix_of(*img, g, e, lay, s);
                    let y = Fix { ctx: ctx_of(*img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: 0, at: 0, bs: seq![] };
                    lemma_goes_as(z, y, s, u, sl_vals(n1, lq(lay.base, lay.rsp), w.ls@), n);
                    assert(in_main(*img, main, lay, s, u));
                }
            }
            true
        },
        None => false,
    }
}

} // verus!
