//! A root's entry (docs/design/ct-asm.md §7, §10): the ABI rustc gives the root instance (`abi_of`, from ct-dump's
//! FnAbi and mangled name, proposal P1), the seed derived from it and ctmir's declared labels (`seed_of`), and the
//! entry hypotheses H1-H6 (`entry_ok`) and public agreement (`pub_eq`) the theorem quantifies over. Only the public
//! parts of a seed carry soundness; everything a seed does not name is secret.
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, loaded};
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::seed_abi::abi_is;
#[cfg(verus_keep_ghost)]
use crate::seed_core::seed_is;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::policy::Policy;
use vstd::prelude::*;

verus! {

/// rustc's `PassMode` for one argument or the return, sizes in bytes (rustc_target `abi::call`). `Pair` is a
/// ScalarPair in two registers (a slice's pointer and length); `Indirect` is by pointer (sret for the return).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ArgAbi { Ignore, Direct { size: u64 }, Pair { a: u64, b: u64 }, Indirect { size: u64 } }

/// rustc's FnAbi of a root instance and its mangled symbol name, as ct-dump delivers them.
pub struct FnAbi { pub args: Vec<ArgAbi>, pub ret: ArgAbi, pub symbol: Vec<u8> }

/// The FnAbi ct-dump gives instance `i` of `m` (`seed_abi::abi_is`: rustc's FnAbi in §7's pass modes, and the
/// mangled name; unique up to views, `seed_abi::lemma_abi_of`), if any; `seed_abi::abi_for` computes it.
pub open spec fn abi_of(m: MirCrate, i: nat) -> Option<FnAbi> {
    if i < m.insts@.len() && exists|f: FnAbi| #[trigger] abi_is(m.insts@[i as int], f) {
        Some(choose|f: FnAbi| abi_is(m.insts@[i as int], f))
    } else {
        None
    }
}

/// Where an entry value sits: a register, or an 8-byte stack slot at `rsp + off` (`off >= 8`).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Loc { Reg(Gpr), Stack(u64) }

/// A view's length: fixed (a `&T` of known size) or the value at a location (a slice's length word).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ViewLen { Fixed(u64), At(Loc) }

/// A pointer argument's referent `[ptr, ptr + len)`: secret iff the parameter is declared secret, writable iff
/// `&mut` or the sret pointer.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct ArgView { pub ptr: Loc, pub len: ViewLen, pub secret: bool, pub writable: bool }

/// A root's seed: the public scalar arguments' locations with their public low bytes, the views, and the number
/// of 8-byte stack argument slots above the return address.
pub struct Seed { pub pub_bytes: Vec<(Loc, u8)>, pub views: Vec<ArgView>, pub stack_args: u64 }

/// The seed of root `insts[i]` (CTASM-R12): psABI integer registers in pass-mode order over `abi`, a view per
/// reference argument, secret iff `ctmir::pipeline::declared(m, pol, i)` marks it; `None` for any pass mode or
/// argument type outside §7's set.
pub open spec fn seed_of(m: MirCrate, pol: Policy, i: nat, abi: FnAbi) -> Option<Seed> {
    if exists|s: Seed| #[trigger] seed_is(m, pol, i, abi, s) { Some(choose|s: Seed| seed_is(m, pol, i, abi, s)) } else { None }
}

pub open spec fn rsp(s: MState) -> u64 { s.gpr[4] }

pub open spec fn wrap(x: int) -> u64 { (x % 0x1_0000_0000_0000_0000) as u64 }

/// The little-endian u64 at `a`, or `None` if a byte is unmapped.
pub open spec fn read64(s: MState, a: u64) -> Option<u64> {
    if forall|k: int| 0 <= k < 8 ==> s.mem.dom().contains(#[trigger] wrap(a + k)) {
        Some((s.mem[wrap(a + 0)] + 0x100 * s.mem[wrap(a + 1)] + 0x1_0000 * s.mem[wrap(a + 2)]
            + 0x100_0000 * s.mem[wrap(a + 3)] + 0x1_0000_0000 * s.mem[wrap(a + 4)]
            + 0x100_0000_0000 * s.mem[wrap(a + 5)] + 0x1_0000_0000_0000 * s.mem[wrap(a + 6)]
            + 0x100_0000_0000_0000 * s.mem[wrap(a + 7)]) as u64)
    } else {
        None
    }
}

pub open spec fn loc_val(s: MState, l: Loc) -> Option<u64> {
    match l { Loc::Reg(r) => Some(s.gpr[gpr_index(r) as int]), Loc::Stack(o) => read64(s, wrap(rsp(s) + o)) }
}

/// A view's base and length in `s`.
pub open spec fn view_at(s: MState, v: ArgView) -> Option<(u64, nat)> {
    match (loc_val(s, v.ptr), v.len) {
        (Some(p), ViewLen::Fixed(n)) => Some((p, n as nat)),
        (Some(p), ViewLen::At(l)) => match loc_val(s, l) { Some(n) => Some((p, n as nat)), None => None },
        _ => None,
    }
}

pub open spec fn in_range(a: int, lo: int, len: nat) -> bool { lo <= a < lo + len }

/// `a` is an address of view `v` in `s` (none if it does not resolve).
pub open spec fn in_view(s: MState, v: ArgView, a: u64) -> bool {
    match view_at(s, v) { Some((p, n)) => in_range(a as int, p as int, n), None => false }
}

/// `a` is in the stack the run may use: `[rsp - d, rsp + 8 + 8 * stack_args)`.
pub open spec fn in_stack(s: MState, seed: Seed, d: nat, a: u64) -> bool {
    in_range(a as int, rsp(s) - d, (d + 8 + 8 * seed.stack_args) as nat)
}

/// `a` is one of the image's addresses at base `b`, the ones `loaded` fixes.
pub open spec fn in_image(img: Image, b: u64, a: u64) -> bool { covers(img, b, a as int) }

/// H1-H6 (§10) for an entry state `s` of the root at symbol value `sym`, load base `b`, return address `ret`,
/// stack depth `d`.
pub open spec fn entry_ok(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState) -> bool {
    let vs = seed.views@;
    &&& s.gpr.len() == 16 && s.xmm.len() == 16
    // H4: the image as loaded at b
    &&& loaded(img, b, s.mem, s.wr)
    // H1: entry point, alignment, return address
    &&& s.rip == wrap(b + sym)
    &&& (rsp(s) + 8) % 16 == 0
    &&& read64(s, rsp(s)) == Some(ret)
    &&& in_image(img, b, ret)
    // H2: a mapped, writable stack, apart from the image
    &&& forall|a: u64| #[trigger] in_stack(s, seed, d, a) ==> s.mem.dom().contains(a) && s.wr.contains(a) && !in_image(img, b, a)
    // H3: views resolve and are mapped, writable ones writable; views are apart from the stack, and writable ones
    // apart from the image and every other view
    &&& forall|k: int| 0 <= k < vs.len() ==> #[trigger] view_at(s, vs[k]) is Some
    &&& forall|k: int, a: u64| 0 <= k < vs.len() && #[trigger] in_view(s, vs[k], a) ==> {
        &&& s.mem.dom().contains(a) && (vs[k].writable ==> s.wr.contains(a))
        &&& !in_stack(s, seed, d, a)
        &&& vs[k].writable ==> !in_image(img, b, a)
        &&& forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable ==> !#[trigger] in_view(s, vs[j], a)
    }
}

/// H5: two entry states agree on every public input (§10): rip, rsp and the return address; each public scalar's
/// low bytes; every view's pointer and length; every public view's bytes; the image's bytes.
pub open spec fn pub_eq(img: Image, b: u64, seed: Seed, s1: MState, s2: MState) -> bool {
    let vs = seed.views@;
    let pb = seed.pub_bytes@;
    &&& s1.rip == s2.rip && rsp(s1) == rsp(s2) && read64(s1, rsp(s1)) == read64(s2, rsp(s2))
    &&& forall|k: int| 0 <= k < pb.len() ==> {
        let (l, n) = #[trigger] pb[k];
        loc_val(s1, l) is Some && loc_val(s2, l) is Some
            && (loc_val(s1, l)->Some_0 as int) % pow256(n as nat) == (loc_val(s2, l)->Some_0 as int) % pow256(n as nat)
    }
    &&& forall|k: int| 0 <= k < vs.len() ==> #[trigger] view_at(s1, vs[k]) == view_at(s2, vs[k])
    &&& forall|k: int, a: u64| 0 <= k < vs.len() && !vs[k].secret && #[trigger] in_view(s1, vs[k], a) ==> s1.mem[a] == s2.mem[a]
    &&& forall|a: u64| #[trigger] in_image(img, b, a) ==> s1.mem[a] == s2.mem[a]
}

pub open spec fn pow256(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 256 * pow256((n - 1) as nat) }
}

} // verus!
