//! The calls `sem_eff` answers without a body: compiler intrinsics (trusted: `core::intrinsics`' documentation), the
//! allocator's entry points, and the system call. Everything else runs its own MIR.
//!
//! The program is one thread, so an atomic operation is the plain one and a fence is nothing.
#[cfg(verus_keep_ghost)]
use crate::json::Json;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, in_range, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, ival, trunc};
#[allow(unused_imports)]
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// What a leaf call does: its result's bytes, memory and the exchanges; or the process ends (`exit_group`).
pub enum LRes { Val(Mem, Io, Seq<AB>), Exit(Io), Err(Er) }

// ------------------------------------------------------------------ which calls

/// The leaves, by meaning.
pub enum Leaf {
    Swap, SizeOf, AlignOf, Inhabited, ZeroValid, WriteBytes, Copy, PtrDist, ArithOffset, SatAdd, SatSub, Ctpop, Cttz, Bswap,
    ExactDiv, Known, Nop, RawEq, Load, Store, Xchg, Cxchg, Xsub, Alloc, AllocZ, Realloc, Dealloc, Syscall,
    Ctlz, Select, Cmp, Exit,
}

/// `core::intrinsics`, by name.
pub open spec fn intrinsic(p: Seq<u8>) -> Option<Leaf> {
    if p == b"::intrinsics::typed_swap_nonoverlapping"@ { Some(Leaf::Swap) }
    else if p == b"::intrinsics::size_of_val"@ { Some(Leaf::SizeOf) }
    else if p == b"::intrinsics::align_of_val"@ { Some(Leaf::AlignOf) }
    else if p == b"::intrinsics::assert_inhabited"@ { Some(Leaf::Inhabited) }
    else if p == b"::intrinsics::assert_zero_valid"@ { Some(Leaf::ZeroValid) }
    else if p == b"::intrinsics::write_bytes"@ { Some(Leaf::WriteBytes) }
    else if p == b"::intrinsics::copy"@ { Some(Leaf::Copy) }
    else if p == b"::intrinsics::ptr_offset_from_unsigned"@ { Some(Leaf::PtrDist) }
    else if p == b"::intrinsics::arith_offset"@ { Some(Leaf::ArithOffset) }
    else if p == b"::intrinsics::saturating_add"@ { Some(Leaf::SatAdd) }
    else if p == b"::intrinsics::saturating_sub"@ { Some(Leaf::SatSub) }
    else if p == b"::intrinsics::ctpop"@ { Some(Leaf::Ctpop) }
    else if p == b"::intrinsics::cttz_nonzero"@ { Some(Leaf::Cttz) }
    else if p == b"::intrinsics::ctlz"@ { Some(Leaf::Ctlz) }
    else if p == b"::intrinsics::select_unpredictable"@ { Some(Leaf::Select) }
    else if p == b"::intrinsics::bswap"@ { Some(Leaf::Bswap) }
    else if p == b"::intrinsics::exact_div"@ { Some(Leaf::ExactDiv) }
    else if p == b"::intrinsics::is_val_statically_known"@ { Some(Leaf::Known) }
    else if p == b"::intrinsics::cold_path"@ || p == b"::intrinsics::atomic_fence"@ { Some(Leaf::Nop) }
    else if p == b"::intrinsics::raw_eq"@ { Some(Leaf::RawEq) }
    else if p == b"::intrinsics::compare_bytes"@ { Some(Leaf::Cmp) }
    else if p == b"::intrinsics::atomic_load"@ { Some(Leaf::Load) }
    else if p == b"::intrinsics::atomic_store"@ { Some(Leaf::Store) }
    else if p == b"::intrinsics::atomic_xchg"@ { Some(Leaf::Xchg) }
    else if p == b"::intrinsics::atomic_cxchg"@ || p == b"::intrinsics::atomic_cxchgweak"@ { Some(Leaf::Cxchg) }
    else if p == b"::intrinsics::atomic_xsub"@ { Some(Leaf::Xsub) }
    else { None }
}

/// The wrapper of the SYSCALL instruction (`crates/rt`, proved on its bytes in `x86::rt_sys`): number and six arguments, all
/// `u64`, to rax.
pub open spec fn sys_key() -> Seq<u8> { b"os_static::glue::rt_sys6"@ }

/// The wrapper of `exit_group`, which does not return.
pub open spec fn exit_key() -> Seq<u8> { b"os_static::glue::rt_exit"@ }

/// The functions declared without a body, by key: the allocator's symbols, the PAUSE of `spin_loop`, and the two
/// wrappers of the SYSCALL instruction.
pub open spec fn extern_leaf(k: Seq<u8>) -> Option<Leaf> {
    if k == b"alloc::alloc::__rust_alloc"@ { Some(Leaf::Alloc) }
    else if k == b"alloc::alloc::__rust_alloc_zeroed"@ { Some(Leaf::AllocZ) }
    else if k == b"alloc::alloc::__rust_realloc"@ { Some(Leaf::Realloc) }
    else if k == b"alloc::alloc::__rust_dealloc"@ { Some(Leaf::Dealloc) }
    else if k == b"alloc::alloc::__rust_no_alloc_shim_is_unstable_v2"@ || k == b"core::core_arch::x86::sse2::pause"@ { Some(Leaf::Nop) }
    else if k == sys_key() { Some(Leaf::Syscall) }
    else if k == exit_key() { Some(Leaf::Exit) }
    else { None }
}

pub open spec fn leaf_of(x: Inst) -> Option<Leaf> {
    match x.kind {
        InstanceKind::Intrinsic => if x.krate@ == b"core"@ { intrinsic(x.path@) } else { None },
        InstanceKind::Item => if x.body is None { extern_leaf(x.key@) } else { None },
        _ => None,
    }
}

// ------------------------------------------------------------------ arguments

pub open spec fn unit_ok(mem: Mem, io: Io) -> LRes { LRes::Val(mem, io, seq![]) }

pub open spec fn ptr_arg(v: EV) -> Result<PV, Er> { match split_ptr(v.bs) { Ok((p, _)) => Ok(p), Err(r) => Err(r) } }

/// An integer argument as a number.
pub open spec fn num_arg(v: EV) -> Result<nat, Er> { match dec(v.bs) { Some(n) => Ok(n), None => Err(Er::Ub(Uk::Invalid)) } }

/// The first type argument.
pub open spec fn ty_arg(g: Option<GenericArgs>) -> Option<Ty> {
    match g { Some(g) => ty_arg_in(g), None => None }
}

pub open spec fn ty_arg_in(g: GenericArgs) -> Option<Ty> {
    match crate::sem::find(g.0@, |x: GenericArgKind| x is Type) { Some(k) => match g.0@[k as int] { GenericArgKind::Type(t) => Some(t), _ => None }, None => None }
}

pub open spec fn at_ty(p: PV, t: Ty) -> Pl { Pl { p, meta: None, ty: t, var: None, bad: false } }

// ------------------------------------------------------------------ memory intrinsics

/// `ptr::copy`, or with `apart_only` `copy_nonoverlapping`: `n` values of type `t`, as untyped bytes.
pub open spec fn copy_mem(m: MirCrate, e: EEnv, mem: Mem, t: Ty, src: PV, dst: PV, n: nat, apart_only: bool) -> Result<Mem, Er> {
    match szal(m, t) {
        Some((z, al)) => if apart_only && n * z > 0 && !crate::sem_heap::apart(src.addr, n * z, dst.addr, n * z) { Err(Er::Ub(Uk::Alias)) } else {
            match load(e.strict, mem, src, n * z, al) { Ok(bs) => store(e.strict, mem, dst, bs, al), Err(r) => Err(r) }
        },
        None => Err(Er::Unsup),
    }
}

pub open spec fn swap(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV) -> Result<Mem, Er> {
    match (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        (Ok(x), Ok(y)) => if x.bs.len() > 0 && !crate::sem_heap::apart(p.addr, x.bs.len(), q.addr, x.bs.len()) { Err(Er::Ub(Uk::Alias)) } else {
            match set(m, e, mem, at_ty(p, t), y.bs) { Ok(m1) => set(m, e, m1, at_ty(q, t), x.bs), Err(r) => Err(r) }
        },
        (Err(r), _) => Err(r),
        (_, Err(r)) => Err(r),
    }
}

/// `t` has a value, as far as its layout and fields say.
pub open spec fn inhabited(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    fuel > 0 && match (rigid(m, t), layout(m, t)) {
        (Some(r), Some(l)) => !(r is Never) && !(l.variants is Empty) && match r {
            RigidTy::Array(x, _) => arr_len(m, t) == Some(0nat) || inhabited(m, x, (fuel - 1) as nat),
            RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> inhabited(m, #[trigger] ts@[k], (fuel - 1) as nat),
            RigidTy::Adt(_, _) => match adt_row(m, t) {
                Some(a) => a.kind is Struct ==> forall|k: int, i: int| 0 <= k < a.variants@.len() && 0 <= i < a.variants@[k].fields@.len()
                    ==> inhabited(m, #[trigger] a.variants@[k].fields@[i], (fuel - 1) as nat),
                None => false,
            },
            _ => true,
        },
        _ => false,
    }
}

// ------------------------------------------------------------------ integer intrinsics

/// The number of ones in the low `n` bits.
pub open spec fn ones(v: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { v % 2 + ones(v / 2, (n - 1) as nat) }
}

/// The number of trailing zeros in the low `n` bits.
pub open spec fn zeros(v: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 || v % 2 == 1 { 0 } else { 1 + zeros(v / 2, (n - 1) as nat) }
}

/// The number of leading zeros in the low `n` bits: `n` for 0.
pub open spec fn leads(v: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 || (v / vstd::arithmetic::power2::pow2((n - 1) as nat)) % 2 == 1 { 0 } else { 1 + leads(v, (n - 1) as nat) }
}

/// The least and greatest value of `it`.
pub open spec fn clamp(it: CTy, x: int) -> u128 {
    if in_range(it, x) { trunc(it, x) } else if x < 0 { if ctcore::sem::signed(it) { trunc(it, -(vstd::arithmetic::power2::pow2((bits(it) - 1) as nat) as int)) } else { 0 } }
    else { trunc(it, vstd::arithmetic::power2::pow2(if ctcore::sem::signed(it) { (bits(it) - 1) as nat } else { bits(it) }) - 1) }
}

/// The integer intrinsics on one type.
pub open spec fn int_leaf(m: MirCrate, l: Leaf, vs: Seq<EV>) -> Result<Seq<AB>, Er> {
    if vs.len() == 0 { Err(Er::Unsup) } else {
        match (prim(m, vs[0].ty), int_val(vs[0].bs), if vs.len() == 2 { int_val(vs[1].bs) } else { Ok(0u128) }) {
            (Some(it), Ok(a), Ok(c)) => match l {
                Leaf::SatAdd => Ok(enc_int(it, clamp(it, ival(it, a) + ival(it, c)))),
                Leaf::SatSub => Ok(enc_int(it, clamp(it, ival(it, a) - ival(it, c)))),
                Leaf::Ctpop => Ok(enc(ones(a as nat, bits(it)), 4, None)),
                Leaf::Ctlz => Ok(enc(leads(a as nat, bits(it)), 4, None)),
                Leaf::Cttz => if a == 0 { Err(Er::Ub(Uk::Arith)) } else { Ok(enc(zeros(a as nat, bits(it)), 4, None)) },
                Leaf::Bswap => Ok(vs[0].bs.reverse()),
                Leaf::ExactDiv => {
                    let (x, y) = (ival(it, a), ival(it, c));
                    if y == 0 || !in_range(it, x / y) || x % y != 0 { Err(Er::Ub(Uk::Arith)) } else { Ok(enc_int(it, trunc(it, x / y))) }
                },
                _ => Err(Er::Unsup),
            },
            (Some(_), Err(r), _) => Err(r),
            (Some(_), _, Err(r)) => Err(r),
            _ => Err(Er::Unsup),
        }
    }
}

// ------------------------------------------------------------------ pointer intrinsics

/// `(p - q) / size_of::<T>()`: both in one object, `p` not before `q`, a whole number of values.
pub open spec fn ptr_dist(m: MirCrate, mem: Mem, t: Ty, p: PV, q: PV) -> Result<Seq<AB>, Er> {
    match szal(m, t) {
        Some((z, _)) => if z == 0 { Err(Er::Panic) } else if p.addr == q.addr { Ok(enc(0, 8, None)) } else {
            match (target(mem, p, 0), target(mem, q, 0)) {
                (Some((i, _)), Some((j, _))) => if i == j && q.addr <= p.addr && (p.addr - q.addr) % z as int == 0 { Ok(enc(((p.addr - q.addr) / z as int) as nat, 8, None)) } else { Err(Er::Ub(Uk::Arith)) },
                _ => Err(Er::Ub(Uk::Pointer)),
            }
        },
        None => Err(Er::Unsup),
    }
}

/// `wrapping_offset`: the address modulo `2^64`, the provenance kept.
pub open spec fn arith_offset(m: MirCrate, t: Ty, p: PV, i: u128) -> Result<Seq<AB>, Er> {
    match szal(m, t) {
        Some((z, _)) => Ok(enc_pv(PV { addr: ((p.addr + ival(CTy::Isize, i) * z) % 0x1_0000_0000_0000_0000) as nat, prov: p.prov })),
        None => Err(Er::Unsup),
    }
}

/// Whether two values' bytes are equal; uninitialised bytes and pointers have no answer.
pub open spec fn raw_eq(x: Seq<AB>, y: Seq<AB>) -> Result<Seq<AB>, Er> {
    if (forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]) is By && x[i]->By_1 is None) && (forall|i: int| 0 <= i < y.len() ==> (#[trigger] y[i]) is By && y[i]->By_1 is None) {
        Ok(enc(if x == y { 1 } else { 0 }, 1, None))
    } else { Err(Er::Ub(Uk::Invalid)) }
}

/// The first difference from `i` on, as a sign: `x` against `y` as unsigned bytes.
pub open spec fn cmp_bs(x: Seq<u8>, y: Seq<u8>, i: nat) -> int
    decreases x.len() - i,
{
    if i >= x.len() || i >= y.len() { 0 } else if x[i as int] < y[i as int] { -1 } else if x[i as int] > y[i as int] { 1 } else { cmp_bs(x, y, i + 1) }
}

pub open spec fn plain_bs(x: Seq<AB>) -> bool { forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]) is By && x[i]->By_1 is None }

pub open spec fn nums(x: Seq<AB>) -> Seq<u8> { Seq::new(x.len(), |i: int| x[i]->By_0) }

/// `compare_bytes` of two ranges' bytes: the environment's number, if its sign as an `i32` is the comparison's.
pub open spec fn cmp_res(e: EEnv, x: Seq<AB>, y: Seq<AB>) -> Result<Seq<AB>, Er> {
    if plain_bs(x) && plain_bs(y) {
        let (c, s) = ((e.cmp)(nums(x), nums(y)), cmp_bs(nums(x), nums(y), 0));
        if c < 0x1_0000_0000 && (c == 0 <==> s == 0) && (c >= 0x8000_0000 <==> s < 0) { Ok(enc(c, 4, None)) } else { Err(Er::Env) }
    } else { Err(Er::Ub(Uk::Invalid)) }
}

/// `compare_bytes(p, q, n)`.
pub open spec fn cmp_mem(e: EEnv, mem: Mem, p: EV, q: EV, n: EV) -> Result<Seq<AB>, Er> {
    match (ptr_arg(p), ptr_arg(q), num_arg(n)) {
        (Ok(p), Ok(q), Ok(n)) => match (load(e.strict, mem, p, n, 1), load(e.strict, mem, q, n, 1)) { (Ok(x), Ok(y)) => cmp_res(e, x, y), (Err(r), _) => Err(r), (_, Err(r)) => Err(r) },
        (Err(r), _, _) => Err(r),
        (_, Err(r), _) => Err(r),
        (_, _, Err(r)) => Err(r),
    }
}

// ------------------------------------------------------------------ atomics

/// `atomic_cxchg`: the old value and whether it was replaced, laid out as the result type `(T, bool)`. The comparison is
/// of the integers or addresses held.
pub open spec fn cxchg(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty) -> Result<(Mem, Seq<AB>), Er> {
    match (get(m, e, mem, at_ty(p, t)), szal(m, rt), layout(m, rt)) {
        (Ok(x), Some((n, _)), Some(l)) => match (dec(x.bs), dec(old.bs), offs_of(l.fields)) {
            (Some(a), Some(c), Some(os)) => match (build(os, seq![x, EV { ty: t, bs: enc(if a == c { 1 } else { 0 }, 1, None) }], n, 2),
                if a == c { set(m, e, mem, at_ty(p, t), new.bs) } else { Ok(mem) }) {
                (Ok(bs), Ok(m1)) => if os.len() == 2 { Ok((m1, bs)) } else { Err(Er::Unsup) },
                (Err(r), _) => Err(r),
                (_, Err(r)) => Err(r),
            },
            (_, _, None) => Err(Er::Unsup),
            _ => Err(Er::Ub(Uk::Invalid)),
        },
        (Err(r), _, _) => Err(r),
        _ => Err(Er::Unsup),
    }
}

// ------------------------------------------------------------------ the allocator

/// A request refused, recorded as a dead object of no bytes: so no two questions to `EEnv::heap` in a run are the same, and a refusal says
/// nothing of the next request.
pub open spec fn refused(mem: Mem) -> Mem {
    Mem { objs: mem.objs.push(Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Heap, wr: false, bytes: seq![] }), ..mem }
}

/// `alloc::alloc(n, al)`, whose bytes are `fill`: null when the environment has no block to give. A request of no bytes is
/// undefined (`GlobalAlloc::alloc`, "Safety").
pub open spec fn heap_alloc(e: EEnv, mem: Mem, n: nat, al: nat, fill: Seq<AB>) -> Result<(Mem, PV), Er> {
    if n == 0 || al == 0 { Err(Er::Ub(Uk::Alloc)) } else {
        match (e.heap)(mshape(mem), n, al) {
            Some(a) => match new_obj(mem, Some(a), n, al, OKind::Heap, fill) {
                Ok((id, m1)) => Ok((m1, obj_pv(a, id))),
                Err(r) => Err(r),
            },
            None => Ok((refused(mem), word(0))),
        }
    }
}

/// The heap block `p` points to the start of, allocated with this size and alignment.
pub open spec fn block_of(e: EEnv, mem: Mem, p: PV, n: nat, al: nat) -> Result<nat, Er> {
    match target(mem, p, n) {
        Some((id, off)) => {
            let o = mem.objs[id as int];
            if o.kind is Heap && off == 0 && o.size == n && o.align == al { if e.strict && since_of(p) is Some { Err(Er::Ub(Uk::Alias)) } else { Ok(id) } }
            else { Err(Er::Ub(Uk::Alloc)) }
        },
        None => Err(Er::Ub(Uk::Alloc)),
    }
}

pub open spec fn dealloc(e: EEnv, mem: Mem, p: PV, n: nat, al: nat) -> Result<Mem, Er> {
    match block_of(e, mem, p, n, al) { Ok(id) => Ok(kill(mem, id)), Err(r) => Err(r) }
}

/// `realloc`: a new block, which may be where the old one was, with as much of the old one's bytes as fits. On failure the
/// old block stays.
pub open spec fn realloc(e: EEnv, mem: Mem, p: PV, n: nat, al: nat, n2: nat) -> Result<(Mem, PV), Er> {
    match block_of(e, mem, p, n, al) {
        Ok(id) => {
            let old = mem.objs[id as int].bytes;
            match heap_alloc(e, kill(mem, id), n2, al, Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un })) {
                Ok((m1, q)) => if q.addr == 0 { Ok((refused(mem), q)) } else { Ok((m1, q)) },
                Err(r) => Err(r),
            }
        },
        Err(r) => Err(r),
    }
}

// ------------------------------------------------------------------ dispatch

pub open spec fn mem_res(r: Result<Mem, Er>, io: Io) -> LRes { match r { Ok(m1) => unit_ok(m1, io), Err(x) => LRes::Err(x) } }

pub open spec fn val_res(mem: Mem, r: Result<Seq<AB>, Er>, io: Io) -> LRes { match r { Ok(bs) => LRes::Val(mem, io, bs), Err(x) => LRes::Err(x) } }

pub open spec fn ptr_res(r: Result<(Mem, PV), Er>, io: Io) -> LRes { match r { Ok((m1, p)) => LRes::Val(m1, io, enc_pv(p)), Err(x) => LRes::Err(x) } }

pub open spec fn nargs_of(l: Leaf) -> nat {
    match l {
        Leaf::Inhabited | Leaf::ZeroValid | Leaf::Nop => 0,
        Leaf::SizeOf | Leaf::AlignOf | Leaf::Ctpop | Leaf::Cttz | Leaf::Bswap | Leaf::Ctlz | Leaf::Known | Leaf::Load | Leaf::Exit => 1,
        Leaf::Swap | Leaf::PtrDist | Leaf::ArithOffset | Leaf::SatAdd | Leaf::SatSub | Leaf::ExactDiv | Leaf::RawEq | Leaf::Store | Leaf::Xchg | Leaf::Xsub
        | Leaf::Alloc | Leaf::AllocZ => 2,
        Leaf::WriteBytes | Leaf::Copy | Leaf::Cxchg | Leaf::Dealloc | Leaf::Select | Leaf::Cmp => 3,
        Leaf::Realloc => 4,
        Leaf::Syscall => 7,
    }
}

/// `select_unpredictable(b, x, y)`: `x` if `b`, else `y`.
pub open spec fn select(b: EV, x: EV, y: EV) -> Result<Seq<AB>, Er> { match int_val(b.bs) { Ok(c) => Ok(if c != 0 { x.bs } else { y.bs }), Err(r) => Err(r) } }

/// Calls whose first argument is a pointer to the type argument `t`.
pub open spec fn ptr_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty) -> LRes {
    match l {
        Leaf::Swap => match ptr_arg(vs[1]) { Ok(q) => mem_res(swap(m, e, mem, t, p, q), io), Err(r) => LRes::Err(r) },
        Leaf::WriteBytes => match (int_val(vs[1].bs), num_arg(vs[2]), szal(m, t)) {
            (Ok(b), Ok(n), Some((z, al))) => mem_res(store(e.strict, mem, p, Seq::new(n * z, |_i: int| AB::By(b as u8, None)), al), io),
            (Err(r), _, _) => LRes::Err(r),
            (_, Err(r), _) => LRes::Err(r),
            _ => LRes::Err(Er::Unsup),
        },
        Leaf::Copy => match (ptr_arg(vs[1]), num_arg(vs[2])) {
            (Ok(q), Ok(n)) => mem_res(copy_mem(m, e, mem, t, p, q, n, false), io),
            (Err(r), _) => LRes::Err(r),
            (_, Err(r)) => LRes::Err(r),
        },
        Leaf::PtrDist => match ptr_arg(vs[1]) { Ok(q) => val_res(mem, ptr_dist(m, mem, t, p, q), io), Err(r) => LRes::Err(r) },
        Leaf::ArithOffset => match int_val(vs[1].bs) { Ok(i) => val_res(mem, arith_offset(m, t, p, i), io), Err(r) => LRes::Err(r) },
        Leaf::RawEq => match (ptr_arg(vs[1]), szal(m, t)) {
            (Ok(q), Some((z, al))) => match (load(e.strict, mem, p, z, al), load(e.strict, mem, q, z, al)) {
                (Ok(x), Ok(y)) => val_res(mem, raw_eq(x, y), io),
                (Err(r), _) => LRes::Err(r),
                (_, Err(r)) => LRes::Err(r),
            },
            (Err(r), _) => LRes::Err(r),
            _ => LRes::Err(Er::Unsup),
        },
        Leaf::Load => match get(m, e, mem, at_ty(p, t)) { Ok(v) => LRes::Val(mem, io, v.bs), Err(r) => LRes::Err(r) },
        Leaf::Store => mem_res(set(m, e, mem, at_ty(p, t), vs[1].bs), io),
        Leaf::Xchg => match (get(m, e, mem, at_ty(p, t)), set(m, e, mem, at_ty(p, t), vs[1].bs)) {
            (Ok(v), Ok(m1)) => LRes::Val(m1, io, v.bs),
            (Err(r), _) => LRes::Err(r),
            (_, Err(r)) => LRes::Err(r),
        },
        Leaf::Cxchg => match cxchg(m, e, mem, t, p, vs[1], vs[2], rt) { Ok((m1, bs)) => LRes::Val(m1, io, bs), Err(r) => LRes::Err(r) },
        Leaf::Xsub => match (prim(m, t), get(m, e, mem, at_ty(p, t))) {
            (Some(it), Ok(v)) => match (int_val(v.bs), int_val(vs[1].bs)) {
                (Ok(a), Ok(c)) => match set(m, e, mem, at_ty(p, t), enc_int(it, trunc(it, a - c))) { Ok(m1) => LRes::Val(m1, io, v.bs), Err(r) => LRes::Err(r) },
                (Err(r), _) => LRes::Err(r),
                (_, Err(r)) => LRes::Err(r),
            },
            (_, Err(r)) => LRes::Err(r),
            _ => LRes::Err(Er::Unsup),
        },
        _ => LRes::Err(Er::Unsup),
    }
}

/// The allocator's calls, on sizes and alignments as numbers (`core::ptr::Alignment` is its value as a `usize`).
pub open spec fn heap_leaf(e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>) -> LRes {
    match l {
        Leaf::Alloc | Leaf::AllocZ => match (num_arg(vs[0]), num_arg(vs[1])) {
            (Ok(n), Ok(al)) => ptr_res(heap_alloc(e, mem, n, al, if l is Alloc { blank(n) } else { Seq::new(n, |_i: int| AB::By(0, None)) }), io),
            (Err(r), _) => LRes::Err(r),
            (_, Err(r)) => LRes::Err(r),
        },
        Leaf::Dealloc => match (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2])) {
            (Ok(p), Ok(n), Ok(al)) => mem_res(dealloc(e, mem, p, n, al), io),
            (Err(r), _, _) => LRes::Err(r),
            (_, Err(r), _) => LRes::Err(r),
            (_, _, Err(r)) => LRes::Err(r),
        },
        Leaf::Realloc => match (ptr_arg(vs[0]), num_arg(vs[1]), num_arg(vs[2]), num_arg(vs[3])) {
            (Ok(p), Ok(n), Ok(al), Ok(n2)) => ptr_res(realloc(e, mem, p, n, al, n2), io),
            (Err(r), _, _, _) => LRes::Err(r),
            (_, Err(r), _, _) => LRes::Err(r),
            (_, _, Err(r), _) => LRes::Err(r),
            (_, _, _, Err(r)) => LRes::Err(r),
        },
        _ => LRes::Err(Er::Unsup),
    }
}

/// **A leaf call** with type arguments `g`, on `vs`, for a result of type `rt`.
pub open spec fn leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty) -> LRes {
    if l is Nop { unit_ok(mem, io) } else if vs.len() != nargs_of(l) { LRes::Err(Er::Unsup) } else {
        match l {
            Leaf::Syscall => crate::sem_eff_sys::sys_leaf(e, mem, io, vs),
            Leaf::Exit => crate::sem_eff_sys::exit_leaf(e, io, vs[0]),
            Leaf::Cmp => val_res(mem, cmp_mem(e, mem, vs[0], vs[1], vs[2]), io),
            Leaf::Alloc | Leaf::AllocZ | Leaf::Dealloc | Leaf::Realloc => heap_leaf(e, mem, io, l, vs),
            Leaf::SatAdd | Leaf::SatSub | Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz | Leaf::Bswap | Leaf::ExactDiv => val_res(mem, int_leaf(m, l, vs), io),
            Leaf::Select => val_res(mem, select(vs[0], vs[1], vs[2]), io),
            Leaf::Known => LRes::Val(mem, io, enc(0, 1, None)),
            _ => match ty_arg(g) {
                None => LRes::Err(Er::Unsup),
                Some(t) => match l {
                    Leaf::Inhabited => if inhabited(m, t, tfuel(m)) { unit_ok(mem, io) } else { LRes::Err(Er::Panic) },
                    Leaf::ZeroValid => match szal(m, t) {
                        Some((n, _)) => match tnorm(m, t, Seq::new(n, |_i: int| AB::By(0, None))) {
                            Ok(_) => unit_ok(mem, io),
                            Err(Er::Ub(_)) => LRes::Err(Er::Panic),
                            Err(r) => LRes::Err(r),
                        },
                        None => LRes::Err(Er::Unsup),
                    },
                    Leaf::SizeOf | Leaf::AlignOf => match split_ptr(vs[0].bs) {
                        Ok((_, d)) => match dsz(m, mem, t, d, tfuel(m)) {
                            Ok((n, al)) => LRes::Val(mem, io, enc(if l is SizeOf { n } else { al }, 8, None)),
                            Err(r) => LRes::Err(r),
                        },
                        Err(r) => LRes::Err(r),
                    },
                    _ => match ptr_arg(vs[0]) { Ok(p) => ptr_leaf(m, e, mem, io, l, t, p, vs, rt), Err(r) => LRes::Err(r) },
                },
            },
        }
    }
}

} // verus!
