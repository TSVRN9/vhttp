//! Where rustc 1.98.1 puts a Rust-ABI function's parameters and result on x86-64 (docs/x86/design.md §7.2). The dump
//! carries no `FnAbi`, so the mode is derived from the type and layout, transcribing `ArgAbi::new`
//! (rustc_target/src/callconv/mod.rs) and `FnAbi::adjust_for_rust_abi` (same file; x86-64 has no arch-specific step).
//! How LLVM places each mode in registers and on the stack was read off the pinned compiler's output (psABI §3.2.3).
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use ctmir::json::Json;
#[cfg(verus_keep_ghost)]
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use vstd::prelude::*;

verus! {

/// `Ignore`; one integer register of `n` bytes (`Direct` scalar or `Cast` aggregate); an `i128` (`Wide`); the two
/// scalars of a `Pair` (`n0` bytes at offset 0, `n1` at `off1`); or `Indirect`, a pointer to a copy the callee owns.
pub enum Mode { Ignore, One(nat), Wide, Two(nat, nat, nat), Indirect }

pub open spec fn scalar_mode(n: nat) -> Option<Mode> {
    if n <= 8 { Some(Mode::One(n)) } else if n == 16 { Some(Mode::Wide) } else { None }
}

/// The second scalar of a pair starts at the first's size rounded up to its own alignment (rustc_abi
/// `LayoutCalculator`; a primitive's alignment is its size).
pub open spec fn pair_off(n0: nat, n1: nat) -> nat {
    if n1 == 0 || n0 % n1 == 0 { n0 } else { (n0 + n1 - n0 % n1) as nat }
}

/// The mode of a parameter of type `t`; `None` refuses it (floats, pairs holding an `i128`, unsized or unknown types).
pub open spec fn pass_mode(m: MirCrate, t: Ty) -> Option<Mode> {
    let t = strip_pat(m, t);
    match size_of(m, t, tfuel(m)) {
        None => None,
        Some(z) => if z == 0 { Some(Mode::Ignore) } else {
            match rigid(m, t) {
                None => None,
                Some(r) => match int_of(r) {
                    Some(it) => scalar_mode(ibytes(it)),
                    None => match r {
                        RigidTy::Ref(_, _, _) => Some(if z == 16 { Mode::Two(8, 8, 8) } else { Mode::One(8) }),
                        // arrays always have the `Memory` representation: cast if pointer-sized, else indirect
                        RigidTy::Array(_, _) => Some(if z <= 8 { Mode::One(z) } else { Mode::Indirect }),
                        _ => match layout(m, t) { Some(l) => abi_mode(l.abi, z), None => None },
                    },
                },
            }
        },
    }
}

/// By the layout's `ValueAbi`: `Scalar`, `ScalarPair`, `Memory` (serialized `Aggregate`) or `Vector` (indirect:
/// `simd_types_indirect`).
pub open spec fn abi_mode(abi: Json, size: nat) -> Option<Mode> {
    if jget(abi, b"Scalar"@) is Some {
        match prim_size(jget(abi, b"Scalar"@)->Some_0) { Some(n) => scalar_mode(n), None => None }
    } else if jget(abi, b"ScalarPair"@) is Some {
        match jget(abi, b"ScalarPair"@)->Some_0 {
            Json::Arr(v) => if v@.len() == 2 {
                match (prim_size(v@[0]), prim_size(v@[1])) {
                    (Some(n0), Some(n1)) => if n0 <= 8 && n1 <= 8 { Some(Mode::Two(n0, pair_off(n0, n1), n1)) } else { None },
                    _ => None,
                }
            } else { None },
            _ => None,
        }
    } else if jget(abi, b"Aggregate"@) matches Some(a) && jget(a, b"sized"@) == Some(Json::Bool(true)) {
        Some(if size <= 8 { Mode::One(size) } else { Mode::Indirect })
    } else if jget(abi, b"Vector"@) is Some {
        Some(Mode::Indirect)
    } else {
        None
    }
}

pub open spec fn is_vector(m: MirCrate, t: Ty) -> bool {
    layout(m, strip_pat(m, t)) matches Some(l) && jget(l.abi, b"Vector"@) is Some
}

/// The return mode: as for a parameter, but any non-vector result above two pointers is indirect.
pub open spec fn ret_mode(m: MirCrate, t: Ty) -> Option<Mode> {
    if size_of(m, t, tfuel(m)) matches Some(z) && z > 16 && !is_vector(m, t) { Some(Mode::Indirect) } else { pass_mode(m, t) }
}

// ---- what the caller extends ----

/// rustc's `Scalar::is_bool` (rustc_abi/src/lib.rs), read off the dump: an unsigned byte whose valid values are 0 and 1, so a
/// `bool`, a struct around one, or the tag of an enum with two variants.
pub open spec fn flag_scalar(s: Json) -> bool {
    jget(s, b"Initialized"@) matches Some(x) && jget(x, b"valid_range"@) matches Some(r) && jget(x, b"value"@) matches Some(v)
        && jget(v, b"Int"@) matches Some(i) && (jget(i, b"length"@) matches Some(Json::Str(l)) && l@ == b"I8"@)
        && jget(i, b"signed"@) == Some(Json::Bool(false))
        && jget(r, b"start"@) == Some(Json::Num(false, 0)) && jget(r, b"end"@) == Some(Json::Num(false, 1))
}

/// Which of a parameter's two words rustc marks `zeroext` (`arg_attrs_for_rust_scalar`, rustc_ty_utils/src/abi.rs). No other Rust-ABI
/// argument is extended on x86-64: a `u8` or `u16` leaves the bits above it open.
pub open spec fn ext_words(m: MirCrate, t: Ty) -> (bool, bool) {
    let t = strip_pat(m, t);
    match rigid(m, t) {
        Some(RigidTy::Bool) => (true, false),
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Adt(_, _)) => match layout(m, t) {
            Some(l) => match (jget(l.abi, b"Scalar"@), jget(l.abi, b"ScalarPair"@)) {
                (Some(s), _) => (flag_scalar(s), false),
                (None, Some(Json::Arr(v))) => if v@.len() == 2 { (flag_scalar(v@[0]), flag_scalar(v@[1])) } else { (false, false) },
                _ => (false, false),
            },
            None => (false, false),
        },
        _ => (false, false),
    }
}

/// Bits 8 to 31 of the word are clear. LLVM's callee may read them of a `zeroext` argument; bits 32 to 63 stay open.
pub open spec fn zext8(w: u64) -> bool { w as nat % 0x1_0000_0000 < 0x100 }

/// **The caller's side of `zeroext`.** The psABI does not promise it. It is a clause of `abi::entry_rel`, so a CALL row has to prove it of
/// the words it passes (a caller that does not extend is refused), and only then may the callee's row use it.
pub open spec fn extended(m: MirCrate, t: Ty, w0: u64, w1: u64) -> bool {
    (ext_words(m, t).0 ==> zext8(w0)) && (ext_words(m, t).1 ==> zext8(w1))
}

// ---- registers and stack ----

/// A general register, or 8 bytes at `rsp + 8 + o` of the entry.
pub enum ArgAt { Reg(int), Stk(nat) }

/// rdi, rsi, rdx, rcx, r8, r9 (psABI §3.2.3).
pub open spec fn arg_reg(r: nat) -> int {
    if r == 0 { 7 } else if r == 1 { 6 } else if r == 2 { 2 } else if r == 3 { 1 } else if r == 4 { 8 } else { 9 }
}

/// One eightbyte after `r` registers and `st` stack bytes are used.
pub open spec fn place1(r: nat, st: nat) -> (ArgAt, nat, nat) {
    if r < 6 { (ArgAt::Reg(arg_reg(r)), r + 1, st) } else { (ArgAt::Stk(st), r, st + 8) }
}

/// The places of one parameter and the registers and stack bytes used after it. A pair is two separate scalars, so it
/// may straddle r9 and the stack; an `i128` takes two registers or a 16-aligned stack pair, leaving a lone register free.
pub open spec fn place(md: Mode, r: nat, st: nat) -> (Seq<ArgAt>, nat, nat) {
    match md {
        Mode::Ignore => (seq![], r, st),
        Mode::One(_) | Mode::Indirect => {
            let (p, r1, s1) = place1(r, st);
            (seq![p], r1, s1)
        },
        Mode::Wide => if r + 2 <= 6 {
            (seq![ArgAt::Reg(arg_reg(r)), ArgAt::Reg(arg_reg(r + 1))], r + 2, st)
        } else {
            let a = if st % 16 == 0 { st } else { st + 8 };
            (seq![ArgAt::Stk(a), ArgAt::Stk(a + 8)], r, a + 16)
        },
        Mode::Two(_, _, _) => {
            let (p0, r1, s1) = place1(r, st);
            let (p1, r2, s2) = place1(r1, s1);
            (seq![p0, p1], r2, s2)
        },
    }
}

/// Registers and stack bytes used before parameter `j`; an indirect result's pointer takes rdi first.
pub open spec fn cursor(m: MirCrate, b: Body, j: nat) -> (nat, nat)
    decreases j,
{
    if j == 0 {
        (if ret_mode(m, b.locals@[0].ty) == Some(Mode::Indirect) { 1nat } else { 0nat }, 0)
    } else {
        let (r, st) = cursor(m, b, (j - 1) as nat);
        let x = place(pass_mode(m, b.locals@[j as int].ty)->Some_0, r, st);
        (x.1, x.2)
    }
}

pub open spec fn arg_places(m: MirCrate, b: Body, j: nat) -> Seq<ArgAt> {
    let (r, st) = cursor(m, b, j);
    place(pass_mode(m, b.locals@[j + 1int].ty)->Some_0, r, st).0
}

/// The eightbyte a place holds in `s`.
pub open spec fn word(s: MState, p: ArgAt) -> u64 {
    match p {
        ArgAt::Reg(g) => s.gpr[g],
        ArgAt::Stk(o) => le_bytes(s.mem, wrap(s.gpr[4] + 8 + o), 8) as u64,
    }
}

/// Byte `i` of a register.
pub open spec fn byte_of(w: u64, i: int) -> u8
    decreases i,
{
    if i <= 0 { (w % 256) as u8 } else { byte_of(w / 256, i - 1) }
}

/// The bytes of a value held in registers: `w0` from offset 0 and, past its `n0` bytes, `w1` from `off1`. Bytes of a
/// register above the value's are never read, so they are unconstrained.
pub open spec fn reg_rd(n0: nat, w0: u64, off1: nat, w1: u64) -> spec_fn(int) -> u8 {
    |i: int| if i < n0 { byte_of(w0, i) } else { byte_of(w1, i - off1) }
}

pub open spec fn value_rd(md: Mode, w0: u64, w1: u64) -> spec_fn(int) -> u8 {
    match md {
        Mode::One(n) => reg_rd(n, w0, n, 0),
        Mode::Wide => reg_rd(8, w0, 8, w1),
        Mode::Two(n0, off1, _) => reg_rd(n0, w0, off1, w1),
        _ => reg_rd(0, 0, 0, 0),
    }
}

// ---- the regions the callee owns ----

/// The length of the elements behind a `&mut` parameter's address word `len` (slices), or of the sized pointee.
pub open spec fn mut_len(m: MirCrate, t: Ty, len: u64) -> int {
    let p = strip_pat(m, rigid(m, t)->Some_0->Ref_1);
    match rigid(m, p) {
        Some(RigidTy::Slice(e)) => len * size_of(m, e, tfuel(m))->Some_0,
        Some(RigidTy::Str) => len as int,
        _ => size_of(m, p, tfuel(m))->Some_0 as int,
    }
}

/// Region `k` the callee may write, from the address words `ptrs` alone: the pointee of `&mut` parameter `k`, the copy
/// of indirect parameter `k`, or (`k == arg_count`) an indirect result's area.
pub open spec fn excl(m: MirCrate, b: Body, ptrs: Seq<Seq<u64>>, k: int) -> Option<(int, int)> {
    if 0 <= k < b.arg_count {
        let t = strip_pat(m, b.locals@[k + 1].ty);
        if is_mut_ref(m, t) {
            Some((ptrs[k][0] as int, mut_len(m, t, ptrs[k][1])))
        } else if pass_mode(m, t) == Some(Mode::Indirect) {
            Some((ptrs[k][0] as int, size_of(m, t, tfuel(m))->Some_0 as int))
        } else {
            None
        }
    } else if k == b.arg_count && ret_mode(m, b.locals@[0].ty) == Some(Mode::Indirect) {
        Some((ptrs[k][0] as int, size_of(m, b.locals@[0].ty, tfuel(m))->Some_0 as int))
    } else {
        None
    }
}

pub open spec fn disjoint(a: int, n: int, c: int, z: int) -> bool { n <= 0 || z <= 0 || a + n <= c || c + z <= a }

/// `[a, a + n)` meets no region the callee may write, other than region `skip`.
pub open spec fn clear(m: MirCrate, b: Body, ptrs: Seq<Seq<u64>>, a: int, n: int, skip: int) -> bool {
    forall|k: int| 0 <= k <= b.arg_count && k != skip && (#[trigger] excl(m, b, ptrs, k)) is Some
        ==> disjoint(a, n, excl(m, b, ptrs, k)->Some_0.0, excl(m, b, ptrs, k)->Some_0.1)
}

} // verus!
