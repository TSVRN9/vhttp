//! **`rt_sys6` and `rt_exit` as leaves** (docs/x86/calls.md §2.5, stage E7). An argument that is a number must be one on both sides (`num_in`), one that is a buffer
//! the pointer that MIR has (`ptr_is`): `ctmir::sem_eff_sys::named` then says which object the bytes are in. **Open**: that no byte handed over is part of a pointer
//! (`sent_plain`) is a hypothesis; MIR sends the address that it gave the object, the machine its own.
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::mid_pt;
#[cfg(verus_keep_ghost)]
use crate::ef_leaves::*;
use crate::ef_leaves::Got;
#[cfg(verus_keep_ghost)]
use crate::ef_left::{left, may_stir};
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone;
#[cfg(verus_keep_ghost)]
use crate::ef_out::{buf, lemma_obj_at, lemma_one, lies, plain};
#[cfg(verus_keep_ghost)]
use crate::ef_piece::{moves, served};
#[cfg(verus_keep_ghost)]
use crate::ef_piece_heap::{num_at, tally, tied};
#[cfg(verus_keep_ghost)]
use crate::ef_piece_sys::*;
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::follows;
use crate::ef_sim::{Pt, Side};
use crate::ef_stand::*;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::{stirred, stirs, writables};
#[cfg(verus_keep_ghost)]
use crate::ef_sys::{arg_ok, args_ok, asked, ptr_len, takes};
use crate::ef_val::Vw;
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, heap_base, mem_rep, obj_rep, ptr_rep, seen};
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use crate::rt_code::sys6_code;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::sys6_call;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
#[cfg(verus_keep_ghost)]
use crate::sys::arg;
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec, dec_pv, enc, Er, Prov, Uk};
use ctmir::sem_eff::{EEnv, Mem, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{leaf, num_arg, LRes};
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys as es;
use vstd::prelude::*;

verus! {

/// Argument `k` of the call `nr` is the address of a buffer (`ef_sys::ptr_len`).
pub open spec fn is_buf(nr: nat, k: int) -> bool {
    if nr == es::nr_read() || nr == es::nr_write() || nr == es::nr_fstat() || nr == es::nr_clock() || nr == es::nr_bind() || nr == es::nr_openat() { k == 1 }
    else if nr == es::nr_setsockopt() { k == 3 }
    else if nr == es::nr_sendto() { k == 1 || k == 4 }
    else if nr == es::nr_recvfrom() { k == 1 || k == 4 || k == 5 }
    else if nr == es::nr_ppoll() { k == 0 || k == 2 }
    else { nr == es::nr_random() && k == 0 }
}

/// Argument `i` is a pointer that `x` stands for, whatever it points to, or no value.
pub open spec fn ptr_is(we: We, v: Vw, vs: Seq<EV>, i: int, x: u64) -> bool {
    0 <= i < vs.len() && vs[i].bs.len() == 8 && (dec_pv(vs[i].bs) matches Some(p) ==> ptr_rep(we.kn, v.mem, v.l, p, x as nat))
}

/// The seven arguments and the machine's words for them; `c`: the machine at its SYSCALL.
pub open spec fn args_in(we: We, v: Vw, vs: Seq<EV>, nr: nat, c: MState) -> bool {
    &&& vs.len() == 7 && c.gpr[0] == nr && num_in(vs, 0, c.gpr[0])
    &&& forall|k: int| 0 <= k < 6 ==> #[trigger] arg_in(we, v, vs, nr, c, k)
}

/// Argument `k`, counted without the number of the call.
pub open spec fn arg_in(we: We, v: Vw, vs: Seq<EV>, nr: nat, c: MState, k: int) -> bool { if is_buf(nr, k) { ptr_is(we, v, vs, k + 1, arg(c, k)) } else { num_in(vs, k + 1, arg(c, k)) } }

/// MIR's numbers.
pub open spec fn nums_of(vs: Seq<EV>) -> Seq<nat> { Seq::new(6, |i: int| num_arg(vs[i + 1])->Ok_0) }

/// No byte that the kernel reads is part of a pointer.
pub open spec fn sent_plain(mem: Mem, nr: nat, a: Seq<nat>) -> bool {
    forall|k: int| 0 <= k < 6 && #[trigger] takes(nr, k) ==> (ptr_len(mem, nr, a, k) matches Some(n) ==> plain(mem, a[k], n))
}

/// A pointer to a live object, whose bytes `[a, a + n)` are in it, is where the machine has them.
proof fn lemma_lies_at(kn: Known, mem: Mem, l: Lie, s: MState, p: PV, x: u64, n: nat, id: nat)
    requires
        mem_rep(kn, mem, l, s), ptr_rep(kn, mem, l, p, x as nat), p.prov matches Some(Prov::Obj { id: i, .. }) && i == id, id < mem.objs.len(), es::holds(mem.objs[id as int], p.addr, n, false), n > 0,
    ensures lies(kn, mem, l, p.addr, x, n, id),
{
    let o = mem.objs[id as int];
    let c = if frozen(mem, id) { choose|c: nat| #[trigger] kn.copy.contains((id, c)) && x == wrap(c + p.addr - o.addr) } else { (l.at)(id)->Some_0 };
    if !frozen(mem, id) { assert(seen(mem, l, id)); }
    assert(obj_rep(kn, mem, l, o, c, s));
    assert(x == c + (p.addr - o.addr));
}

/// The kernel finds the bytes in the object that the pointer names.
proof fn lemma_named(mem: Mem, v: EV, a: nat, n1: nat, n: nat, w: bool) -> (id: nat)
    requires lone(mem), es::names(mem, v, n1), n1 > 0, n >= n1, dec(v.bs) == Some(a), es::obj_at(mem, a, n, w) is Some,
    ensures id < mem.objs.len(), es::holds(mem.objs[id as int], a, n, w), dec_pv(v.bs) matches Some(p) && p.addr == a && (p.prov matches Some(Prov::Obj { id: i, .. }) && i == id),
{
    let id = es::obj_at(mem, a, n, w)->Some_0;
    lemma_obj_at(mem, a, n, w);
    let p = dec_pv(v.bs)->Some_0;
    if let Some(Prov::Obj { id: i, .. }) = p.prov { lemma_one(mem, i, id, a as int); }
    id
}

/// A buffer.
proof fn lemma_buf(we: We, v: Vw, s: MState, vs: Seq<EV>, k: int, x: u64, n1: nat, n: nat, w: bool)
    requires
        mem_rep(we.kn, v.mem, v.l, s), lone(v.mem), ptr_is(we, v, vs, k + 1, x), num_arg(vs[k + 1]) is Ok, n > 0 ==> n1 > 0 && n >= n1 && es::names(v.mem, vs[k + 1], n1) && es::obj_at(v.mem, num_arg(vs[k + 1])->Ok_0, n, w) is Some,
    ensures buf(we.kn, v.mem, v.l, num_arg(vs[k + 1])->Ok_0, x, n),
{
    hide(mem_rep);
    hide(crate::eff_abi::ptr_at);
    let (e, a) = (vs[k + 1], num_arg(vs[k + 1])->Ok_0);
    let p = dec_pv(e.bs)->Some_0;
    assert(p.addr == a);
    assert(ptr_rep(we.kn, v.mem, v.l, p, x as nat));
    if n > 0 {
        let id = lemma_named(v.mem, e, a, n1, n, w);
        lemma_lies_at(we.kn, v.mem, v.l, s, p, x, n, id);
    }
}

/// Which buffer of `es::bufs` argument `k` is.
pub open spec fn buf_no(nr: nat, k: int) -> int {
    if nr == es::nr_sendto() { if k == 1 { 0 } else { 1 } } else if nr == es::nr_recvfrom() { if k == 1 { 0 } else if k == 4 { 1 } else { 2 } } else if nr == es::nr_ppoll() { if k == 0 { 0 } else { 1 } } else { 0 }
}

/// The kernel may write it.
pub open spec fn may_w(nr: nat) -> bool { nr == es::nr_read() || nr == es::nr_fstat() || nr == es::nr_clock() || nr == es::nr_recvfrom() || nr == es::nr_ppoll() || nr == es::nr_random() }

/// Where MIR has a row, the buffer is in an object.
#[verifier::spinoff_prover]
proof fn lemma_len(mem: Mem, nr: nat, a: Seq<nat>, k: int)
    requires es::scall(mem, nr, a) is Some, 0 <= k < 6, is_buf(nr, k),
    ensures ({
        let (bs, i) = (es::bufs(mem, nr, a), buf_no(nr, k));
        &&& 0 <= i < bs.len() && bs[i].0 == k
        &&& ptr_len(mem, nr, a, k) matches Some(n) && (n > 0 ==> bs[i].1 > 0 && n >= bs[i].1 && es::obj_at(mem, a[k], n, may_w(nr)) is Some)
    }),
{
    hide(es::obj_at);
    hide(es::outs_apart);
    if nr == es::nr_openat() {
        let n = choose|n: nat| es::cstr(mem, a[1], n);
        assert(es::cstr(mem, a[1], n));
        assert(es::kread(mem, a[1], n + 1) is Some);
    }
}

/// **The kernel is asked for what MIR asks for.**
#[verifier::spinoff_prover]
proof fn lemma_args(we: We, v: Vw, s: MState, vs: Seq<EV>, nr: nat, c: MState)
    requires
        mem_rep(we.kn, v.mem, v.l, s), lone(v.mem), args_in(we, v, vs, nr, c), crate::state::state_ok(c), forall|i: int| 0 <= i < 7 ==> #[trigger] num_arg(vs[i]) is Ok,
        es::scall(v.mem, nr, nums_of(vs)) is Some, es::named(v.mem, nr, nums_of(vs), vs), sent_plain(v.mem, nr, nums_of(vs)),
    ensures args_ok(we.kn, v.mem, v.l, nr, nums_of(vs), c),
{
    hide(mem_rep);
    hide(num_arg);
    hide(es::scall);
    hide(es::bufs);
    hide(es::names);
    hide(es::obj_at);
    hide(ptr_rep);
    hide(ptr_len);
    hide(buf);
    hide(plain);
    let a = nums_of(vs);
    assert forall|k: int| 0 <= k < 6 implies #[trigger] arg_ok(we.kn, v.mem, v.l, nr, a, c, k) by {
        assert(num_arg(vs[k + 1]) is Ok && arg_in(we, v, vs, nr, c, k));
        if is_buf(nr, k) {
            assert(ptr_is(we, v, vs, k + 1, arg(c, k)));
            lemma_len(v.mem, nr, a, k);
            let (i, n) = (buf_no(nr, k), ptr_len(v.mem, nr, a, k)->Some_0);
            let b = es::bufs(v.mem, nr, a)[i];
            if n > 0 { assert(es::names(v.mem, vs[b.0 as int + 1], b.1)); }
            lemma_buf(we, v, s, vs, k, arg(c, k), b.1, n, may_w(nr));
        } else {
            assert(ptr_len(v.mem, nr, a, k) is None) by { reveal(ptr_len); }
        }
    }
}

/// An argument that is no value.
proof fn lemma_sys_no_value(w: Side, mem: Mem, io: ctmir::sem_eff::Io, tg: Tgt, rt: Ty)
    requires tg.vs.len() == 7, exists|i: int| 0 <= i < 7 && #[trigger] num_arg(tg.vs[i]) is Err,
    ensures forall|e: EEnv| #[trigger] leaf(w.m, e, mem, io, Leaf::Syscall, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Invalid)),
{
    hide(num_arg);
    hide(leaf);
    hide(es::scall);
    hide(es::named);
    assert forall|e: EEnv| #[trigger] leaf(w.m, e, mem, io, Leaf::Syscall, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Invalid)) by { lemma_is_sys(w.m, e, mem, io, tg.g, tg.vs, rt); }
}

/// What the wrapper leaves is what the leaf rule wants.
#[verifier::spinoff_prover]
proof fn lemma_left_sys(we: We, w: Side, b: Bk, v: Vw, pm: Pt, g: Got, tg: Tgt, rt: Ty)
    requires
        enters_leaf(we, w, 0, b, v, pm), we.heap, served(w, mid_of(pm), tg, Leaf::Syscall, rt, g.m1, g.bs, g.h), answered_at(we.kn, v.l, heap_base() as int, mid_of(pm), g.m1, g.bs),
        g.m1.ch.nu == pm.ch.nu, stirred(we.kn, v.l, pm.c.mem, g.m1.mem, pm.s, g.m1.s), g.l1 == v.l,
    ensures does(w, we, 0, Leaf::Syscall, v, pm, tg, rt, g),
{
    hide(mem_rep);
    hide(crate::ef_leaf::whole_objs);
    hide(crate::eff_abi::low);
    hide(crate::ef_stir::stays);
    hide(ptr_rep);
    hide(lone);
    hide(crate::ef_realloc::clear);
    hide(crate::elf::loaded);
    let r = pm.s.gpr[4];
    assert(g.m1.s.gpr[4] == r + 8);
    assert(moves(w, mid_of(pm), g.m1, g.h)) by { reveal(served); }
    lemma_moved(w, mid_of(pm), g.m1, g.h);
    let (d, d2) = (writables(pm.c.mem, v.l), may_stir(r, 0, pm.c.mem, v.l));
    assert forall|x: int| #[trigger] d(x) implies d2(x) by {}
    lemma_stir_wide(we.kn.recs, d, d2, pm.s, g.m1.s);
    assert(crate::ef_leaf::ptrs_kept(we.kn, pm.c.mem, v.l, g.m1.mem, v.l));
    reveal(left);
}

/// The result is the kernel's number, in rax.
pub open spec fn num_got(g: Got) -> bool { g.bs == enc(g.m1.s.gpr[0] as nat, 8, None) }

/// The hypotheses of the wrapper's row but the arguments.
proof fn lemma_enters_sys(we: We, w: Side, sym: u64, b: Bk, v: Vw, pm: Pt)
    requires
        holds(we.img, sym, sys6_code()), enters_leaf(we, w, 0, b, v, pm), we.heap, pm.s.rip == wrap(we.base + sym), env_ok(w.z.e), pm.s.gpr[4] + 16 <= u64::MAX, mapped(pm.s, pm.s.gpr[4], 16),
    ensures
        at_asm(we.img, w, lay_leaf(we, 0, b, pm), sym, sys6_code(), pm.s), tied(we.kn, v.l, heap_base() as int, mid_of(pm)), lone(pm.c.mem), crate::ef_realloc::clear(we.kn, pm.c.mem, v.l, pm.s, ra(pm.s)),
        mem_rep(we.kn, pm.c.mem, v.l, pm.s), v.mem == pm.c.mem,
{
    hide(mem_rep);
    hide(crate::elf::loaded);
    hide(holds);
    hide(env_ok);
    let r = pm.s.gpr[4];
    assert forall|x: int| #[trigger] ra(pm.s)(x) implies crate::ef_re::frame_ra(r, 0)(x) by {}
}

/// `mmap`, where every argument is a number.
#[verifier::spinoff_prover]
proof fn lemma_does_mmap(w: Side, we: We, sym: u64, b: Bk, v: Vw, pm: Pt, nr: nat, tg: Tgt, rt: Ty) -> (r: Result<Got, Uk>)
    requires
        holds(we.img, sym, sys6_code()), enters_leaf(we, w, 0, b, v, pm), we.heap, pm.s.rip == wrap(we.base + sym), env_ok(w.z.e), pm.s.gpr[4] + 16 <= u64::MAX, mapped(pm.s, pm.s.gpr[4], 16),
        args_in(we, v, tg.vs, nr, sys6_call(pm.s)), nr == es::nr_mmap(),
        forall|i: int| 0 <= i < 7 ==> #[trigger] num_arg(tg.vs[i]) is Ok,
    ensures match r { Ok(g) => does(w, we, 0, Leaf::Syscall, v, pm, tg, rt, g) && num_got(g), Err(u) => halts(w, Leaf::Syscall, pm, tg, rt, u) },
{
    hide(holds);
    hide(enters_leaf);
    hide(env_ok);
    hide(num_arg);
    hide(leaf);
    hide(mem_rep);
    hide(at_asm);
    hide(tied);
    hide(crate::ef_realloc::clear);
    hide(lone);
    hide(args_ok);
    hide(stirred);
    hide(ptr_is);
    hide(is_buf);
    let (a, c, vs) = (mid_of(pm), sys6_call(pm.s), tg.vs);
    let n = nums_of(vs);
    assert(num_arg(vs[0]) is Ok);
    assert(asked(vs, nr, n)) by { assert forall|i: int| 0 <= i < 6 implies num_arg(#[trigger] vs[i + 1]) == Ok::<nat, Er>(n[i]) by {} }
    lemma_enters_sys(we, w, sym, b, v, pm);
    assert(crate::state::state_ok(c)) by { reveal(enters_leaf); }
    lemma_args_map(we, v, vs, c);
    match thm_piece_mmap(we.img, w, lay_leaf(we, 0, b, pm), sym, a, we.kn, v.l, heap_base() as int, n, tg, rt) {
        None => Err(Uk::Sys),
        Some((m1, bs, h)) => {
            let g = Got { m1, l1: v.l, bs, h };
            lemma_left_sys(we, w, b, v, pm, g, tg, rt);
            Ok(g)
        },
    }
}

/// Another call.
#[verifier::spinoff_prover]
proof fn lemma_does_other(w: Side, we: We, sym: u64, b: Bk, v: Vw, pm: Pt, nr: nat, tg: Tgt, rt: Ty) -> (r: Result<Got, Uk>)
    requires
        holds(we.img, sym, sys6_code()), enters_leaf(we, w, 0, b, v, pm), we.heap, pm.s.rip == wrap(we.base + sym), env_ok(w.z.e), pm.s.gpr[4] + 16 <= u64::MAX, mapped(pm.s, pm.s.gpr[4], 16),
        args_in(we, v, tg.vs, nr, sys6_call(pm.s)), nr != es::nr_exit(), sent_plain(pm.c.mem, nr, nums_of(tg.vs)),
        nr != es::nr_mmap(),
        forall|i: int| 0 <= i < 7 ==> #[trigger] num_arg(tg.vs[i]) is Ok,
    ensures match r { Ok(g) => does(w, we, 0, Leaf::Syscall, v, pm, tg, rt, g) && num_got(g), Err(u) => halts(w, Leaf::Syscall, pm, tg, rt, u) },
{
    hide(holds);
    hide(enters_leaf);
    hide(env_ok);
    hide(num_arg);
    hide(leaf);
    hide(mem_rep);
    hide(at_asm);
    hide(tied);
    hide(crate::ef_realloc::clear);
    hide(lone);
    hide(es::scall);
    hide(es::named);
    hide(args_ok);
    hide(sent_plain);
    hide(stirred);
    let (a, c, vs) = (mid_of(pm), sys6_call(pm.s), tg.vs);
    let n = nums_of(vs);
    assert(num_arg(vs[0]) is Ok);
    assert(asked(vs, nr, n)) by { assert forall|i: int| 0 <= i < 6 implies num_arg(#[trigger] vs[i + 1]) == Ok::<nat, Er>(n[i]) by {} }
    lemma_enters_sys(we, w, sym, b, v, pm);
    assert(crate::state::state_ok(c)) by { reveal(enters_leaf); }
    if es::scall(a.mem, nr, n) is None || !es::named(a.mem, nr, n, vs) {
        lemma_undefined(w, a, tg, rt, nr, n);
        return Err(Uk::Sys);
    }
    lemma_args(we, v, pm.s, vs, nr, c);
    match thm_piece_sys(we.img, w, lay_leaf(we, 0, b, pm), sym, a, we.kn, v.l, heap_base() as int, nr, n, tg, rt) {
        None => Err(Uk::Sys),
        Some((m1, bs, h)) => {
            let g = Got { m1, l1: v.l, bs, h };
            lemma_left_sys(we, w, b, v, pm, g, tg, rt);
            Ok(g)
        },
    }
}

/// **`rt_sys6`**, but for `exit_group`, which has a wrapper of its own.
#[verifier::spinoff_prover]
pub proof fn thm_does_sys(w: Side, we: We, sym: u64, b: Bk, v: Vw, pm: Pt, nr: nat, tg: Tgt, rt: Ty) -> (r: Result<Got, Uk>)
    requires
        holds(we.img, sym, sys6_code()), enters_leaf(we, w, 0, b, v, pm), we.heap, pm.s.rip == wrap(we.base + sym), env_ok(w.z.e), pm.s.gpr[4] + 16 <= u64::MAX, mapped(pm.s, pm.s.gpr[4], 16),
        args_in(we, v, tg.vs, nr, sys6_call(pm.s)), nr != es::nr_exit(), sent_plain(pm.c.mem, nr, nums_of(tg.vs)),
    ensures match r { Ok(g) => does(w, we, 0, Leaf::Syscall, v, pm, tg, rt, g) && num_got(g), Err(u) => halts(w, Leaf::Syscall, pm, tg, rt, u) },
{
    hide(enters_leaf);
    hide(num_arg);
    hide(leaf);
    hide(es::scall);
    hide(es::named);
    if exists|i: int| 0 <= i < 7 && #[trigger] num_arg(tg.vs[i]) is Err {
        lemma_sys_no_value(w, pm.c.mem, pm.c.io, tg, rt);
        Err(Uk::Invalid)
    } else if nr == es::nr_mmap() { lemma_does_mmap(w, we, sym, b, v, pm, nr, tg, rt) } else { lemma_does_other(w, we, sym, b, v, pm, nr, tg, rt) }
}

/// `mmap` has numbers only.
proof fn lemma_args_map(we: We, v: Vw, vs: Seq<EV>, c: MState)
    requires args_in(we, v, vs, es::nr_mmap(), c), crate::state::state_ok(c), forall|i: int| 0 <= i < 7 ==> #[trigger] num_arg(vs[i]) is Ok,
    ensures args_ok(we.kn, v.mem, v.l, es::nr_mmap(), nums_of(vs), c),
{
    hide(num_arg);
    let nr = es::nr_mmap();
    assert forall|k: int| 0 <= k < 6 implies #[trigger] arg_ok(we.kn, v.mem, v.l, nr, nums_of(vs), c, k) by { assert(num_arg(vs[k + 1]) is Ok); assert(arg_in(we, v, vs, nr, c, k)); }
}

} // verus!
