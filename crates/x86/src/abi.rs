//! How a MIR call and a machine call correspond (docs/x86/design.md §7): the memory and registers that represent the
//! arguments of `ctmir::sem` at entry and its result at return. The pass modes are derived from the dump's types and
//! layouts (`abi_pass`), the bytes of values in `abi_val`; the registers are the x86-64 psABI's (§3.2.3).
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
#[cfg(verus_keep_ghost)]
use crate::elf::*;
use crate::elf::Image;
use crate::mem::MemTab;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::Ctx;
use ctcore::sem::{Frame, Val};
use ctmir::mir::MirCrate;
use ctmir::sem::CallPolicy;
#[cfg(verus_keep_ghost)]
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use vstd::prelude::*;

verus! {

/// What is checked: the executable, where its byte routines are (`mem`), the crate dump and the policy its MIR runs under.
pub struct World { pub img: Image, pub mem: MemTab, pub m: MirCrate, pub cp: CallPolicy }

/// Every address a run's leakage may depend on besides the MIR trace: the load base, the FS base, the entry's return
/// address, `rsp` and the `stk` stack bytes below it, the address and length words of each argument, and the argument words above the return address.
pub struct Layout { pub base: u64, pub fs: u64, pub ret: u64, pub rsp: u64, pub stk: u64,
    pub ptrs: Seq<Seq<u64>>, pub args: Seq<u64> }

/// The end of what the caller passed on the stack: the return address and the argument words.
/// The argument words, of which the terms have one variable each; 0 for one that there is not.
pub open spec fn arg_word(lay: Layout, k: int) -> u64 { if 0 <= k < lay.args.len() { lay.args[k] } else { 0 } }

pub open spec fn high(lay: Layout) -> int { lay.rsp + 8 + 8 * lay.args.len() }

pub open spec fn ctx_of(img: Image, lay: Layout) -> Ctx {
    Ctx { fs: lay.fs, code: code_of(img, lay.base) }
}

/// A psABI return from a function entered in `s` (x86-64 psABI §3.2.1-3.2.2): to the address at `[rsp]`, `rsp` 8 higher,
/// DF clear, rbx, rbp and r12-r15 as they were.
pub open spec fn sysv_ret(s: MState, s2: MState) -> bool {
    &&& s2.rip == le_bytes(s.mem, s.gpr[4], 8)
    &&& s2.gpr[4] == wrap(s.gpr[4] + 8)
    &&& !s2.df
    &&& s2.gpr[3] == s.gpr[3] && s2.gpr[5] == s.gpr[5]
    &&& forall|j: int| 12 <= j < 16 ==> #[trigger] s2.gpr[j] == s.gpr[j]
}

/// `[a, a + n)` meets no segment of `img` loaded at `base`.
pub open spec fn off_image(img: Image, base: u64, a: int, n: int) -> bool {
    forall|k: int| 0 <= k < img.segs@.len() ==> disjoint(a, n, base + (#[trigger] img.segs@[k]).vaddr, img.segs@[k].memsz as int)
}

/// The entry's stack: `stk` bytes for the callee below `rsp`, the return address, `st` bytes of stack arguments; it
/// does not wrap, is mapped, writable but for the return address, off the image, and `rsp + 8` is a multiple of 16 (psABI
/// §3.2.2).
pub open spec fn stack_ok(img: Image, lay: Layout, st: nat, s: MState) -> bool {
    &&& lay.stk <= lay.rsp
    &&& lay.rsp + 8 + st <= u64::MAX
    &&& lay.rsp % 16 == 8
    &&& writable(s, (lay.rsp - lay.stk) as u64, lay.stk as nat)
    &&& mapped(s, (lay.rsp - lay.stk) as u64, (lay.stk + 8 + st) as nat)
    &&& writable(s, (lay.rsp + 8) as u64, st)
    &&& off_image(img, lay.base, lay.rsp - lay.stk, (lay.stk + 8 + st) as int)
}

/// Owned region `k` is writable, off the image and the stack, and meets no other owned region.
pub open spec fn owned_ok(w: World, b: Body, lay: Layout, st: nat, s: MState, k: int) -> bool {
    excl(w.m, b, lay.ptrs, k) matches Some((a, n)) ==> {
        &&& n > 0 ==> {
            &&& forall|i: int| 0 <= i < n ==> s.wr.contains(#[trigger] wrap(a + i))
            &&& disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + st) as int)
            &&& off_image(w.img, lay.base, a, n)
            &&& clear(w.m, b, lay.ptrs, a, n, k)
        }
    }
}

/// What a shared reference may point to: not the stack of this call, nothing the callee may write.
pub open spec fn shared_ok(w: World, b: Body, lay: Layout, st: nat) -> spec_fn(int, int) -> bool {
    |a: int, n: int| disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + st) as int) && clear(w.m, b, lay.ptrs, a, n, -1)
}

/// Parameter `j` (local `1 + j`, value `v`, pointee `slot` if `&mut`) is where its pass mode puts it, and
/// `lay.ptrs[j]` holds its address and length words.
pub open spec fn arg_rep(w: World, b: Body, lay: Layout, v: Val, slot: Val, j: nat, s: MState) -> bool {
    let t = strip_pat(w.m, b.locals@[j + 1int].ty);
    let md = pass_mode(w.m, t)->Some_0;
    let at = arg_places(w.m, b, j);
    let w0 = if at.len() > 0 { word(s, at[0]) } else { 0 };
    let w1 = if at.len() > 1 { word(s, at[1]) } else { 0 };
    let ok = shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1);
    if is_mut_ref(w.m, t) {
        // the region itself is checked by `owned_ok`
        &&& md == Mode::One(8) || md == Mode::Two(8, 8, 8)
        &&& lay.ptrs[j as int] == (if md == Mode::One(8) { seq![w0] } else { seq![w0, w1] })
        &&& pointee_repr(w.m, rigid(w.m, t)->Some_0->Ref_1, slot, w0 as int, w1 as nat, s.mem, |a: int, n: int| true, ok)
    } else if md == Mode::Indirect {
        &&& lay.ptrs[j as int] == seq![w0]
        &&& size_of(w.m, t, tfuel(w.m)) matches Some(z)
        &&& align_of(w.m, t, tfuel(w.m)) matches Some(al)
        &&& pointee_ok(s.mem, |a: int, n: int| true, w0 as int, z as int, al as int)
        &&& repr(w.m, t, v, mem_rd(s.mem, w0 as int), 0, s.mem, ok)
    } else {
        &&& lay.ptrs[j as int] == (if !(rigid(w.m, t) matches Some(RigidTy::Ref(_, _, _))) { seq![] }
            else if md == Mode::One(8) { seq![w0] } else { seq![w0, w1] })
        &&& md != Mode::Ignore ==> repr(w.m, t, v, value_rd(md, w0, w1), 0, s.mem, ok)
        &&& extended(w.m, t, w0, w1)
    }
}

/// The hidden result pointer, in rdi (psABI §3.2.3), is aligned, mapped and recorded at `lay.ptrs[arg_count]`, which is
/// empty for a result in registers.
pub open spec fn ret_area(w: World, b: Body, lay: Layout, s: MState) -> bool {
    let t = b.locals@[0].ty;
    if ret_mode(w.m, t) == Some(Mode::Indirect) {
        &&& lay.ptrs[b.arg_count as int] == seq![s.gpr[7]]
        &&& size_of(w.m, t, tfuel(w.m)) matches Some(z)
        &&& align_of(w.m, t, tfuel(w.m)) matches Some(al)
        &&& pointee_ok(s.mem, |a: int, n: int| true, s.gpr[7] as int, z as int, al as int)
    } else {
        lay.ptrs[b.arg_count as int] == Seq::<u64>::empty()
    }
}

/// `s` is an entry of `insts[i]`, at symbol value `sym`, on arguments `args` with the pointees `slots`: `loaded`, `rip`
/// at the symbol, the return address at `[rsp]`, DF clear, the stack (`stack_ok`, P-OS 2), each argument represented
/// where its pass mode puts it, and the regions the callee may write (`excl`: `&mut` pointees, indirect copies, the
/// result area) disjoint from each other, from every shared pointee, the stack and the image. `lay.ptrs` has one entry
/// per parameter and one more for the result area.
pub open spec fn entry_rel(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, slots: Seq<Val>, s: MState) -> bool {
    inst_body(w.m, i) matches Some(b) && {
        let st = cursor(w.m, b, b.arg_count as nat).1;
        &&& b.spread_arg is None
        &&& b.arg_count < b.locals@.len()
        &&& args.len() == b.arg_count && slots.len() == b.arg_count
        &&& lay.ptrs.len() == b.arg_count + 1
        &&& ret_mode(w.m, b.locals@[0].ty) is Some
        &&& forall|j: int| 0 <= j < b.arg_count ==> pass_mode(w.m, (#[trigger] b.locals@[j + 1]).ty) is Some
        &&& state_ok(s)
        &&& loaded(w.img, lay.base, s)
        &&& s.rip == wrap(lay.base + sym)
        &&& lay.rsp == s.gpr[4]
        &&& lay.ret == le_bytes(s.mem, s.gpr[4], 8)
        &&& !s.df
        &&& stack_ok(w.img, lay, st, s)
        &&& forall|j: int| 0 <= j < b.arg_count ==> arg_rep(w, b, lay, #[trigger] args[j], slots[j], j as nat, s)
        &&& ret_area(w, b, lay, s)
        &&& forall|k: int| 0 <= k <= b.arg_count ==> #[trigger] owned_ok(w, b, lay, st, s, k)
    }
}

/// The result `v` is in rax (and rdx), or in the area whose address is returned in rax (psABI §3.2.3).
pub open spec fn ret_rep(w: World, b: Body, lay: Layout, v: Val, s2: MState, ok: spec_fn(int, int) -> bool) -> bool {
    let t = b.locals@[0].ty;
    ret_mode(w.m, t) matches Some(md) && (match md {
        Mode::Ignore => true,
        Mode::Indirect => {
            let a = lay.ptrs[b.arg_count as int][0];
            s2.gpr[0] == a && repr(w.m, t, v, mem_rd(s2.mem, a as int), 0, s2.mem, ok)
        },
        _ => repr(w.m, t, v, value_rd(md, s2.gpr[0], s2.gpr[2]), 0, s2.mem, ok),
    })
}

/// `a` is not the callee's to change: outside its stack below `rsp`, its stack arguments, and `excl`.
pub open spec fn kept(w: World, b: Body, lay: Layout, a: u64) -> bool {
    &&& !(lay.rsp - lay.stk <= a < lay.rsp)
    &&& !(lay.rsp + 8 <= a < lay.rsp + 8 + cursor(w.m, b, b.arg_count as nat).1)
    &&& forall|k: int| 0 <= k <= b.arg_count && (#[trigger] excl(w.m, b, lay.ptrs, k)) is Some ==> {
        let (lo, n) = excl(w.m, b, lay.ptrs, k)->Some_0;
        !(lo <= a < lo + n)
    }
}

/// `s2` is a return from the entry `s` whose MIR run ended in `fr`: local 0 represented where the return's pass mode puts
/// it, each `&mut` pointee holding its slot's final value, the psABI's callee-saved registers restored, the same memory
/// mapped and writable, and every `kept` byte unchanged. For functions that neither allocate nor write what an argument
/// only leads to; the others are `eff`'s.
pub open spec fn exit_rel(w: World, i: nat, lay: Layout, fr: Frame, s: MState, s2: MState) -> bool {
    inst_body(w.m, i) matches Some(b) && {
        // a returned or stored reference must not point into the frame that is gone
        let ok = |a: int, n: int| disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + cursor(w.m, b, b.arg_count as nat).1) as int);
        &&& b.arg_count < b.locals@.len()
        &&& fr.locals.len() > 0 && fr.slots.len() == b.arg_count
        &&& sysv_ret(s, s2)
        &&& s2.mem.dom() == s.mem.dom() && s2.wr == s.wr
        &&& ret_rep(w, b, lay, fr.locals[0], s2, ok)
        &&& forall|j: int| 0 <= j < b.arg_count && is_mut_ref(w.m, (#[trigger] b.locals@[j + 1]).ty)
            ==> pointee_repr(w.m, rigid(w.m, strip_pat(w.m, b.locals@[j + 1].ty))->Some_0->Ref_1, fr.slots[j],
                lay.ptrs[j][0] as int, lay.ptrs[j][1] as nat, s2.mem, |a: int, n: int| true, ok)
        &&& forall|a: u64| #[trigger] s.mem.dom().contains(a) && kept(w, b, lay, a) ==> s2.mem[a] == s.mem[a]
    }
}

} // verus!
