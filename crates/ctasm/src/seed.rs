//! A root's entry (docs/design/ct-asm.md §7, §10): the ABI rustc gives the root instance (`abi_of`, from ct-dump's
//! FnAbi and mangled name, proposal P1), the seed derived from it and ctmir's declared labels (`seed_of`), and the
//! entry hypotheses H1-H6 (`entry_ok`) and public agreement (`pub_eq`) the theorem quantifies over. Only the public
//! parts of a seed carry soundness; everything a seed does not name is secret.
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, img_w, loaded};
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
/// ScalarPair in two registers (a slice's pointer and length); `Indirect` is by pointer (sret for the return). `Cast`
/// is a return only (COORD-CT15): a small aggregate of `size <= 16` bytes cast to integer registers (rax, then rdx;
/// `seed_abi::ret_abi`), which, like `Direct` and `Pair`, takes no argument word.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ArgAbi { Ignore, Direct { size: u64 }, Pair { a: u64, b: u64 }, Indirect { size: u64 }, Cast { size: u64 } }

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

/// A view's length: fixed (a `&T` of known size), or `At(l, z)`: the element count at location `l` (a slice's length
/// word) times the element size `z >= 1` (a `&[T]` of `size_of::<T>() == z`, a `&str` or `&[u8]` at `z == 1`; Rust
/// keeps `count * z <= isize::MAX`, and the stride of a slice is its element's size).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ViewLen { Fixed(u64), At(Loc, u64) }

/// A pointer argument's referent `[ptr, ptr + len)`: secret iff the parameter is declared secret, writable iff
/// `&mut` or the sret pointer.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct ArgView { pub ptr: Loc, pub len: ViewLen, pub secret: bool, pub writable: bool }

/// A root's seed: the public scalar arguments' locations with their public low bytes, the views, and the number
/// of 8-byte stack argument slots above the return address.
/// `term_ar` holds, per dumped instance of the root's crate, its mangled name and argument words
/// (`seed_core::term_rows`): what a terminal call hands over (`theorem::ctx_of`).
pub struct Seed { pub pub_bytes: Vec<(Loc, u8)>, pub views: Vec<ArgView>, pub stack_args: u64, pub term_ar: Vec<(Vec<u8>, u64)> }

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
        (Some(p), ViewLen::At(l, z)) => match loc_val(s, l) {
            Some(n) => if z >= 1 { Some((p, n as nat * z as nat)) } else { None },
            None => None,
        },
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

/// `a` is a read-only image address at base `b`: covered and not writable once loaded. Only these bytes are the ELF's
/// at every entry; a writable one (`.data`, `.bss`) holds whatever the process stored there.
pub open spec fn in_image_ro(img: Image, b: u64, a: u64) -> bool { in_image(img, b, a) && !img_w(img, b, a as int) }

/// The lower canonical half: every user address is below 2^47.
pub open spec fn user_top() -> int { 0x8000_0000_0000 }

/// H1-H6 (§10) for an entry state `s` of the root at symbol value `sym`, load base `b`, return address `ret`,
/// stack depth `d`. Two clauses are consequences of existing premises, not new ones (ruling 2026-12-13):
/// - every mapped address lies in the lower canonical half (< 2^47): the CPU's canonical addressing (P-CPU) and the
///   narrowed OS role, whose user mappings live there. `lemma_view_no_wrap` and `lemma_stack_no_wrap` derive from it
///   that no view and no stack range wraps 2^64;
/// - the load bias is a multiple of 4096: page-granular mapping (CPU paging) and the OS role's loading of the ELF
///   (P-OS 2). `lemma_base_align16` derives the 16-byte alignment the aligned SSE rule reads.
/// H2 states its stack by offsets from `rsp` (`wrap(rsp + o)`), so a stack that would reach below address 0 is not
/// mapped rather than vacuously so.
pub open spec fn entry_ok(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState) -> bool {
    let vs = seed.views@;
    &&& s.gpr.len() == 16 && s.xmm.len() == 16
    // canonical user addresses (P-CPU, the OS role)
    &&& forall|a: u64| #[trigger] s.mem.dom().contains(a) ==> (a as int) < user_top()
    // H4: the image as loaded at b, a page-granular bias (P-OS 2)
    &&& loaded(img, b, s.mem, s.wr)
    &&& b % 4096 == 0
    // H1: entry point, alignment, return address
    &&& s.rip == wrap(b + sym)
    &&& (rsp(s) + 8) % 16 == 0
    &&& read64(s, rsp(s)) == Some(ret)
    &&& in_image(img, b, ret)
    // H2: a mapped, writable stack, apart from the image
    &&& forall|a: u64| #[trigger] in_stack(s, seed, d, a) ==> s.mem.dom().contains(a) && s.wr.contains(a) && !in_image(img, b, a)
    &&& forall|o: int| -(d as int) <= o < 8 + 8 * seed.stack_args ==> s.mem.dom().contains(#[trigger] wrap(rsp(s) + o))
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
/// low bytes; every view's pointer and length; every public view's bytes; the image's read-only bytes (a writable
/// image byte is secret: code outside the root may have stored anything there).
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
    &&& forall|a: u64| #[trigger] in_image_ro(img, b, a) ==> s1.mem[a] == s2.mem[a]
}

pub open spec fn pow256(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 256 * pow256((n - 1) as nat) }
}


// ---- consequences of the canonical half and the page-granular bias ----

/// E1: a view does not wrap 2^64; a non-empty one ends at or below 2^47.
pub proof fn lemma_view_no_wrap(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState, k: int)
    requires entry_ok(img, b, sym, ret, seed, d, s), 0 <= k < seed.views@.len(),
    ensures
        view_at(s, seed.views@[k]) matches Some((p, n)) && p as int + n <= 0x1_0000_0000_0000_0000
            && (n > 0 ==> p as int + n <= user_top()),
{
    let vs = seed.views@;
    assert(view_at(s, vs[k]) is Some);
    let (p, n) = view_at(s, vs[k])->Some_0;
    if n > 0 {
        assert(in_view(s, vs[k], p));
        assert(s.mem.dom().contains(p));
        if p as int + n > user_top() {
            let a = user_top() as u64;
            assert(in_view(s, vs[k], a));
            assert(s.mem.dom().contains(a));
        }
    }
}

/// E2: the stack range `[rsp - d, rsp + 8 + 8 * stack_args)` does not wrap: it starts at or above 0 and ends at or
/// below 2^47.
pub proof fn lemma_stack_no_wrap(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState)
    requires entry_ok(img, b, sym, ret, seed, d, s),
    ensures d <= rsp(s), rsp(s) + 8 + 8 * seed.stack_args <= user_top(),
{
    lemma_stack_range(s.mem.dom(), rsp(s), d, seed.stack_args as nat);
}

/// E2 on the two clauses it reads: offsets `-d..8 + 8 * sa` from `r` are mapped, and every mapped address is below 2^47.
pub proof fn lemma_stack_range(dom: Set<u64>, r: u64, d: nat, sa: nat)
    requires
        forall|a: u64| #[trigger] dom.contains(a) ==> (a as int) < user_top(),
        forall|o: int| -(d as int) <= o < 8 + 8 * sa ==> dom.contains(#[trigger] wrap(r + o)),
    ensures d <= r, r + 8 + 8 * sa <= user_top(),
{
    assert(wrap(r + 0) == r);
    assert(dom.contains(wrap(r + 0)));
    if (r as int) < d {
        let o = -(r as int + 1);
        assert(wrap(r + o) == 0xffff_ffff_ffff_ffffu64);
        assert(dom.contains(wrap(r + o)));
    }
    if r + 8 + 8 * sa > user_top() {
        let o = user_top() - r;
        assert(wrap(r + o) == user_top() as u64);
        assert(dom.contains(wrap(r + o)));
    }
}

/// E3: the load base is 16-byte aligned.
pub proof fn lemma_base_align16(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState)
    requires entry_ok(img, b, sym, ret, seed, d, s),
    ensures b % 16 == 0,
{
    vstd::arithmetic::div_mod::lemma_mod_mod(b as int, 16, 256);
}

/// The image lies in the canonical half (what `seed_wit::img_low` asks of a witness's layout, at a lower bound).
pub proof fn lemma_image_low(img: Image, b: u64, sym: u64, ret: u64, seed: Seed, d: nat, s: MState, a: u64)
    requires entry_ok(img, b, sym, ret, seed, d, s), in_image(img, b, a),
    ensures (a as int) < user_top(),
{
    assert(s.mem.dom().contains(a));
}

} // verus!
