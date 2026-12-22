//! The runtime's calls into the assembly, as the compiler left them in the image (docs/x86/runtime.md §6): `__rust_alloc` and
//! `__rust_dealloc` are `rt_alloc` and `rt_free` on the records, and `Asm::exit` ends the process. Each is walked by `tv_glue` from
//! its entry to the assembly's, whose own proved contract takes over there.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
use crate::alloc::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{class_v, cls_apart, cls_rep, heap_ok, in_stk, own, rec_w, view};
use crate::asm::Contract;
#[cfg(verus_keep_ghost)]
use crate::asm::{asm_entry, asm_returns};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::rt_glue_at::*;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::exit_ok;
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

// ---- the allocator's two calls ----

/// The image's symbols: the assembly's entry point, and the records.
#[derive(Clone, Copy)]
pub struct Tail { pub to: u64, pub recs: u64 }

/// The state in which the call reaches the assembly: the arguments one register on, the records in front.
pub open spec fn moved(t: Tail, f: AllocFn, base: u64, s: MState) -> MState {
    let g = s.gpr;
    let g1 = g.update(7, wrap(base + t.recs)).update(6, g[7]).update(2, g[6]);
    MState { rip: wrap(base + t.to), gpr: if f is Free { g1.update(1, g[2]) } else { g1 }, ..s }
}

/// **The row of `__rust_alloc(size, align)` and `__rust_dealloc(p, size, align)`**, Rust's arguments in rdi, rsi and rdx: the assembly's contract on
/// the records. `sym` is the function's own offset, `at - sym` the load base; `ns` and `ls` are the call's leaks up to the jump.
pub open spec fn heap_contract(t: Tail, f: AllocFn, sym: u64, ns: Seq<Node>, ls: Seq<SL>) -> Contract {
    Contract {
        pre: |s: MState| abi_in(s) && alloc_pre(f, moved(t, f, wrap(s.rip - sym), s)),
        post: |s: MState, s2: MState, calls: Seq<(MState, MState)>| alloc_post(f, moved(t, f, wrap(s.rip - sym), s), s2) && calls.len() == 0,
        pubs: |s: MState| alloc_pubs(f, moved(t, f, wrap(s.rip - sym), s)),
        leak: |at: u64, rsp: u64, v: Seq<u64>| sl_vals(ns, lq(wrap(at - sym), rsp), ls) + alloc_leak(f, wrap(at - sym + t.to), rsp, v),
    }
}

/// From every entry the function returns, and does what `c` says.
pub open spec fn returns_all(img: Image, sym: u64, c: Contract) -> bool {
    forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(img, sym, c, e, lay, s) ==> exists|n: nat| #[trigger] asm_returns(img, c, e, lay, s, n)
}

/// What a way must be: the jump to `t.to`, nothing written, the arguments moved, and no leak but the code's address and `rsp`.
pub open spec fn tail_way(t: Tail, f: AllocFn, fixed: bool, ns: Seq<Node>, w: Way) -> bool {
    let g = w.m.g@;
    &&& !w.ret && w.m.pc == t.to && w.m.log@.len() == 0 && g.len() == 16 && plain_ls(ns, w.ls@)
    &&& forall|q: Rho| q.vars.len() >= V_CUT && (fixed ==> q.vars[0] == 0) ==> #[trigger] val(ns, q, g[7]) == wrap(q.vars[0] + t.recs)
    &&& kept(ns, g) && at_v(ns, g, 4, V_RSP) && at_v(ns, g, 6, (V_GPR + 7) as usize) && at_v(ns, g, 2, (V_GPR + 6) as usize)
    &&& f is Free ==> at_v(ns, g, 1, (V_GPR + 2) as usize)
}

pub open spec fn at_v(ns: Seq<Node>, g: Seq<usize>, i: int, v: usize) -> bool { g[i] < ns.len() && ns[g[i] as int] == Node::Var(v) }

fn tail_way_x(img: &Image, t: Tail, f: AllocFn, a: &Arena, w: &Way) -> (r: bool)
    requires a.wf(), w.m.g@.len() == 16,
    ensures r ==> tail_way(t, f, img.fixed, a.ns@, *w),
{
    !w.ret && w.m.pc == t.to && w.m.log.len() == 0 && plain_ls_x(a, &w.ls) && is_addr(img, a, w.m.g[7], t.recs) && kept_x(a, &w.m)
        && is_var(a, w.m.g[4], V_RSP) && is_var(a, w.m.g[6], V_GPR + 7) && is_var(a, w.m.g[2], V_GPR + 6)
        && (match f { AllocFn::Free => is_var(a, w.m.g[1], V_GPR + 2), AllocFn::Alloc => true })
}

/// The allocator's words are memory's.
proof fn lemma_same_rec(u: MState, v: MState, hp: u64)
    requires u.mem == v.mem,
    ensures forall|b: int, j: int| #[trigger] rec_w(u, hp, b, j) == rec_w(v, hp, b, j), view(u, hp) == view(v, hp),
{
    assert forall|b: int, j: int| #[trigger] rec_w(u, hp, b, j) == rec_w(v, hp, b, j) by {}
    assert forall|b: int| 0 <= b < 64 implies class_v(u, hp, b) == class_v(v, hp, b) by { assert(class_v(u, hp, b).free =~= class_v(v, hp, b).free); }
    assert(view(u, hp) =~= view(v, hp));
}

proof fn lemma_same_own(u: MState, v: MState, hp: u64, a: int)
    requires u.mem == v.mem, own(u, hp, a),
    ensures own(v, hp, a),
{
    hide(crate::alloc_rep::word);
    lemma_same_rec(u, v, hp);
    if !(hp <= a < hp + 4096) { let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(u, hp, b, a); assert(in_stk(v, hp, b, a)); }
}

#[verifier::spinoff_prover]
proof fn lemma_same_ok(u: MState, v: MState, hp: u64)
    requires u.mem == v.mem, u.wr == v.wr, heap_ok(u, hp),
    ensures heap_ok(v, hp),
{
    hide(rec_w);
    hide(view);
    hide(heap::model::heap_inv);
    lemma_same_rec(u, v, hp);
    assert forall|b: int| 0 <= b < 64 implies #[trigger] cls_rep(v, hp, b) by { assert(cls_rep(u, hp, b)); }
    assert forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 implies #[trigger] cls_apart(v, hp, b, d) by { assert(cls_apart(u, hp, b, d)); }
}

/// The allocator reads registers and memory, no flag and nothing else.
proof fn lemma_same_heap(u: MState, v: MState, hp: u64)
    requires u.mem == v.mem, u.wr == v.wr,
    ensures heap_ok(u, hp) == heap_ok(v, hp), view(u, hp) == view(v, hp), forall|a: int| own(u, hp, a) == #[trigger] own(v, hp, a),
        forall|b: int, j: int| #[trigger] rec_w(u, hp, b, j) == rec_w(v, hp, b, j),
{
    hide(heap_ok);
    hide(view);
    hide(own);
    hide(rec_w);
    lemma_same_rec(u, v, hp);
    if heap_ok(u, hp) { lemma_same_ok(u, v, hp); }
    if heap_ok(v, hp) { lemma_same_ok(v, u, hp); }
    assert forall|a: int| own(u, hp, a) == #[trigger] own(v, hp, a) by {
        if own(u, hp, a) { lemma_same_own(u, v, hp, a); }
        if own(v, hp, a) { lemma_same_own(v, u, hp, a); }
    }
}

/// The two states the allocator's contract cannot tell apart.
pub open spec fn like(u: MState, v: MState) -> bool {
    &&& u.mem == v.mem && u.wr == v.wr && u.df == v.df && state_ok(u) && state_ok(v)
    &&& forall|i: int| 1 <= i < 8 || 12 <= i < 16 ==> i == 1 || #[trigger] u.gpr[i] == v.gpr[i]
}

#[verifier::spinoff_prover]
proof fn lemma_like(f: AllocFn, u: MState, v: MState)
    requires like(u, v), f is Free ==> u.gpr[1] == v.gpr[1],
    ensures alloc_pre(f, u) == alloc_pre(f, v), alloc_pubs(f, u) == alloc_pubs(f, v), forall|r: MState| #[trigger] alloc_post(f, u, r) == alloc_post(f, v, r),
{
    hide(heap_ok);
    hide(view);
    hide(own);
    hide(rec_w);
    hide(heap::model::served);
    hide(heap::model::step);
    hide(heap::model::replay);
    let hp = u.gpr[7];
    assert(v.gpr[7] == hp && v.gpr[4] == u.gpr[4] && v.gpr[6] == u.gpr[6] && v.gpr[2] == u.gpr[2] && u.gpr[3] == v.gpr[3] && u.gpr[5] == v.gpr[5]);
    lemma_same_heap(u, v, hp);
    assert(req_of(f, u) == req_of(f, v));
    assert(alloc_pubs(f, u) =~= alloc_pubs(f, v));
    assert forall|r: MState| #[trigger] alloc_post(f, u, r) == alloc_post(f, v, r) by {
        assert forall|j: int| 12 <= j < 16 implies #[trigger] u.gpr[j] == v.gpr[j] by {}
        if alloc_post(f, u, r) { lemma_post_le(f, u, v, r); }
        if alloc_post(f, v, r) { lemma_post_le(f, v, u, r); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_post_le(f: AllocFn, u: MState, v: MState, r: MState)
    requires
        like(u, v), req_of(f, u) == req_of(f, v), alloc_post(f, u, r), view(u, u.gpr[7]) == view(v, u.gpr[7]), u.gpr[7] == v.gpr[7], u.gpr[4] == v.gpr[4], u.gpr[3] == v.gpr[3], u.gpr[5] == v.gpr[5],
        forall|a: int| own(u, u.gpr[7], a) == #[trigger] own(v, u.gpr[7], a),
    ensures alloc_post(f, v, r),
{
    hide(heap_ok);
    hide(view);
    hide(own);
    hide(heap::model::served);
    hide(heap::model::step);
    hide(heap::model::replay);
    assert forall|j: int| 12 <= j < 16 implies #[trigger] r.gpr[j] == v.gpr[j] by { assert(u.gpr[j] == v.gpr[j]); }
}

/// The walk from `m`, and that each of its ways is one of the two calls'.
pub open spec fn tail_walk(img: Image, t: Tail, f: AllocFn, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>) -> bool {
    &&& holds_g(img, g) && g.up == 0 && g.stk == 0 && m_in(n0, m, g.sym) && walked(g, n0, seq![], m, seq![], n1, ws)
    &&& forall|k: int| 0 <= k < ws.len() ==> tail_way(t, f, img.fixed, n1, #[trigger] ws[k]) && ws[k].ls@ == ws[0].ls@
}

pub open spec fn holds_g(img: Image, g: Gl) -> bool { crate::mem_img::holds(img, g.sym, g.code@) && crate::tv_rom::grown(img, seq![], g.gs@) }

/// The run from the function's entry `s` to the assembly's.
#[verifier::spinoff_prover]
proof fn lemma_tail_run(img: Image, t: Tail, f: AllocFn, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>, e: Env, lay: Layout, s: MState) -> (r: (MState, nat))
    requires tail_walk(img, t, f, g, n0, m, n1, ws), enters(img, g.sym, lay, s), abi_in(s),
    ensures ({
        let (u, n) = r;
        let v = moved(t, f, lay.base, s);
        &&& s.rip == lay.base + g.sym && ws.len() > 0
        &&& goes(fix_of(img, g, e, lay, s), s, u, sl_vals(n1, lq(lay.base, lay.rsp), ws[0].ls@), n)
        &&& u.rip == wrap(lay.base + t.to) && like(u, v) && (f is Free ==> u.gpr[1] == v.gpr[1])
    }),
{
    hide(loaded);
    hide(crate::mem_img::holds);
    let l2 = lay_of(lay, 0);
    let z = fix_of(img, g, e, lay, s);
    let q = vq(g.gs@, l2, s, seq![]);
    assert(img.fixed ==> lay.base == 0) by { reveal(loaded); }
    lemma_here(img, g, e, lay, s, n0, m);
    reveal(walked);
    let (k, u, n) = choose|k: int, u: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, z, n1, q, l2, s, ws[k], s, u, n);
    let w = ws[k];
    assert(tail_way(t, f, img.fixed, n1, w));
    assert(q.vars.len() >= V_CUT && q.vars[0] == lay.base && q.vars[3] == lay.rsp);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == s.gpr[i] by {}
    assert(w.ls@ == ws[0].ls@);
    assert(goes(z, s, u, sl_vals(n1, q, w.ls@), n));
    let gg = w.m.g@;
    let v = moved(t, f, lay.base, s);
    assert forall|i: int| 0 <= i < 16 implies u.gpr[i] == val(n1, q, #[trigger] gg[i]) by {}
    assert(u.gpr[7] == wrap(lay.base + t.recs)) by { let _ = gg[7]; }
    assert(u.gpr[6] == s.gpr[7] && u.gpr[2] == s.gpr[6] && u.gpr[4] == s.gpr[4]) by { let _ = (gg[6], gg[2], gg[4]); assert(q.vars[V_GPR + 7] == s.gpr[7]); assert(q.vars[V_GPR + 6] == s.gpr[6]); }
    if f is Free { let _ = gg[1]; assert(q.vars[V_GPR + 2] == s.gpr[2]); }
    assert forall|i: int| i == 3 || i == 5 || 12 <= i < 16 implies u.gpr[i] == s.gpr[i] by { let _ = gg[i]; assert(q.vars[V_GPR + i] == s.gpr[i]); }
    assert(u.mem =~= s.mem) by {
        assert forall|a: u64| #[trigger] u.mem[a] == s.mem[a] by { assert(!crate::tv_sym::own(l2, a)); }
    }
    assert(state_ok(v));
    (u, n)
}

/// The assembly's row from there.
#[verifier::spinoff_prover]
proof fn lemma_tail(img: Image, t: Tail, f: AllocFn, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>, tab: AllocTab, e: Env, lay: Layout, s: MState)
    requires
        tail_walk(img, t, f, g, n0, m, n1, ws), alloc_ok(img, tab), t.to == alloc_sym(tab, f),
        asm_entry(img, g.sym, heap_contract(t, f, g.sym, n1, ws[0].ls@), e, lay, s),
    ensures exists|n: nat| #[trigger] asm_returns(img, heap_contract(t, f, g.sym, n1, ws[0].ls@), e, lay, s, n),
{
    hide(tail_walk);
    hide(crate::mem_img::holds);
    hide(alloc_pre);
    hide(alloc_post);
    hide(alloc_pubs);
    hide(alloc_leak);
    hide(env_ok);
    hide(run);
    assert(wrap(s.rip - g.sym) == lay.base) by {
        let r = lemma_tail_run(img, t, f, g, n0, m, n1, ws, e, lay, s);
    }
    let v = moved(t, f, lay.base, s);
    let (u, n1_) = lemma_tail_run(img, t, f, g, n0, m, n1, ws, e, lay, s);
    let c = heap_contract(t, f, g.sym, n1, ws[0].ls@);
    lemma_like(f, u, v);
    let sym = alloc_sym(tab, f);
    let ac = alloc_contract(f);
    assert(loaded(img, lay.base, u)) by { reveal(loaded); }
    assert(asm_entry(img, sym, ac, e, lay, u));
    let n2 = choose|n: nat| #[trigger] asm_returns(img, ac, e, lay, u, n);
    lemma_tail_end(img, t, f, g, n1, ws[0].ls@, e, lay, s, u, n1_, n2);
}

/// The two parts are one run.
#[verifier::spinoff_prover]
proof fn lemma_tail_end(img: Image, t: Tail, f: AllocFn, g: Gl, ns: Seq<Node>, ls: Seq<SL>, e: Env, lay: Layout, s: MState, u: MState, a: nat, b: nat)
    requires
        goes(fix_of(img, g, e, lay, s), s, u, sl_vals(ns, lq(lay.base, lay.rsp), ls), a), asm_returns(img, alloc_contract(f), e, lay, u, b),
        s.rip == lay.base + g.sym, u.rip == wrap(lay.base + t.to), like(u, moved(t, f, lay.base, s)), f is Free ==> u.gpr[1] == moved(t, f, lay.base, s).gpr[1],
        wrap(s.rip - g.sym) == lay.base,
    ensures asm_returns(img, heap_contract(t, f, g.sym, ns, ls), e, lay, s, b + a),
{
    hide(alloc_pre);
    hide(alloc_post);
    hide(alloc_pubs);
    hide(alloc_leak);
    hide(run);
    let v = moved(t, f, lay.base, s);
    lemma_like(f, u, v);
    let z = fix_of(img, g, e, lay, s);
    reveal(goes);
    let o = run(ctx_of(img, lay), e, u, lay.ret, lay.rsp, 0, b);
    assert(run(z.ctx, z.e, s, z.ret, z.rsp0, 0, b + a).calls == o.calls);
    assert(wrap(s.rip - g.sym + t.to) == u.rip);
}

/// The rows of `__rust_alloc` and `__rust_dealloc` at `alloc` and `free`, for some fixed leaks before the jump.
pub open spec fn tails_ok(img: Image, tab: AllocTab, recs: u64, alloc: u64, free: u64) -> bool {
    &&& exists|ns: Seq<Node>, ls: Seq<SL>| returns_all(img, alloc, #[trigger] heap_contract(Tail { to: tab.alloc, recs }, AllocFn::Alloc, alloc, ns, ls))
    &&& exists|ns: Seq<Node>, ls: Seq<SL>| returns_all(img, free, #[trigger] heap_contract(Tail { to: tab.free, recs }, AllocFn::Free, free, ns, ls))
}

fn check_tail(img: &Image, tab: &AllocTab, f: AllocFn, recs: u64, sym: u64) -> (r: bool)
    requires crate::mem_img::img_ok(*img), alloc_ok(*img, *tab),
    ensures r ==> exists|ns: Seq<Node>, ls: Seq<SL>| returns_all(*img, sym, #[trigger] heap_contract(Tail { to: alloc_sym(*tab, f), recs }, f, sym, ns, ls)),
{
    hide(alloc_ok);
    hide(crate::mem_img::holds);
    let to = match f { AllocFn::Alloc => tab.alloc, AllocFn::Free => tab.free };
    let t = Tail { to, recs };
    let mut stops: Vec<u64> = Vec::new();
    stops.push(to);
    proof { assert(crate::tv_rom::segs_apart(*img)); }
    let none: Vec<Rg> = Vec::new();
    proof { assert(none@ =~= seq![]); }
    let g = match code_of_x(img, sym, 0, 0, none, stops) { Some(g) => g, None => return false };
    let (mut a, m) = enter_x(sym);
    let ghost (n0, m0) = (a.ns@, m);
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    proof { assert(fs@ =~= seq![] && ls@ =~= seq![]); }
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 64) { return false; }
    if ws.len() != 1 { return false; }
    proof { assert(way_in(a.ns@, g.stk, ws@[0])); }
    if !tail_way_x(img, t, f, &a, &ws[0]) { return false; }
    proof {
        assert(tail_walk(*img, t, f, g, n0, m0, a.ns@, ws@));
        let c = heap_contract(t, f, sym, a.ns@, ws@[0].ls@);
        assert forall|e: Env, lay: Layout, s: MState| #[trigger] asm_entry(*img, sym, c, e, lay, s) implies exists|n: nat| #[trigger] asm_returns(*img, c, e, lay, s, n) by {
            lemma_tail(*img, t, f, g, n0, m0, a.ns@, ws@, *tab, e, lay, s);
        }
        assert(returns_all(*img, sym, c));
    }
    true
}

/// **`__rust_alloc` at `alloc` and `__rust_dealloc` at `free` are the allocator's calls on the records at `recs`.**
pub fn check_tails(img: &Image, tab: &AllocTab, recs: u64, alloc: u64, free: u64) -> (r: bool)
    ensures r ==> tails_ok(*img, *tab, recs, alloc, free),
{
    if !check_alloc(img, tab) || !crate::mem_img::img_ok_x(img) { return false; }
    check_tail(img, tab, AllocFn::Alloc, recs, alloc) && check_tail(img, tab, AllocFn::Free, recs, free)
}

} // verus!
