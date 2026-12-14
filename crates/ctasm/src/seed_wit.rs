//! Non-vacuity of the entry hypotheses (CT-ASM plan A9): for a seed of the shape `seed_core::seed_wf` fixes and an
//! image that `loaded` places low in the address space, some state meets H1-H6 (`seed::entry_ok`). Nothing is assumed
//! of the root: the stack, the views and the return address are placed by construction, apart from the image and from
//! each other. `pipeline::root_ok` needs this (`theorem::entry_sat`) so that `ct_asm` is never vacuous.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, covers, loaded, mem_byte, seg_hit, seg_idx, Image};
#[cfg(verus_keep_ghost)]
use crate::seed::*;
#[cfg(verus_keep_ghost)]
use crate::seed_core::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Flags, MState};
#[cfg(verus_keep_ghost)]
use crate::theorem::entry_sat;
use vstd::prelude::*;

verus! {

/// The image's addresses are below 2^45 (the stack and the views sit above, all in the canonical half, `seed::user_top`).
pub open spec fn img_low(img: Image, b: u64) -> bool {
    forall|k: int| 0 <= k < img.segs@.len() ==> #[trigger] img.segs@[k].vaddr as int + img.segs@[k].memsz as int + b as int <= 0x2000_0000_0000
}

pub proof fn lemma_seg_idx_lt(img: Image, b: u64, a: int, n: nat)
    requires img_low(img, b), seg_idx(img, b, a, n) >= 0,
    ensures a < 0x2000_0000_0000,
    decreases n,
{
    if n > 0 {
        if n <= img.segs@.len() && seg_hit(img, b, (n - 1) as int, a) {
            assert(img.segs@[(n - 1) as int].vaddr as int + img.segs@[(n - 1) as int].memsz as int + b as int <= 0x2000_0000_0000);
        } else {
            lemma_seg_idx_lt(img, b, a, (n - 1) as nat);
        }
    }
}

pub proof fn lemma_covers_lt(img: Image, b: u64, a: int)
    requires img_low(img, b), covers(img, b, a),
    ensures a < 0x2000_0000_0000,
{
    lemma_seg_idx_lt(img, b, a, img.segs@.len());
}

/// A u64 is the sum of its eight little-endian bytes (`byte_of`), each weighted by its place.
pub proof fn lemma_bytes_sum(v: u64)
    ensures v as int == byte_of(v as int, 0) + 0x100 * byte_of(v as int, 1) + 0x1_0000 * byte_of(v as int, 2)
        + 0x100_0000 * byte_of(v as int, 3) + 0x1_0000_0000 * byte_of(v as int, 4) + 0x100_0000_0000 * byte_of(v as int, 5)
        + 0x1_0000_0000_0000 * byte_of(v as int, 6) + 0x100_0000_0000_0000 * byte_of(v as int, 7),
{
    reveal_with_fuel(pow256, 9);
    assert(v == (v % 0x100) + ((v / 0x100) % 0x100) * 0x100 + ((v / 0x1_0000) % 0x100) * 0x1_0000
        + ((v / 0x100_0000) % 0x100) * 0x100_0000 + ((v / 0x1_0000_0000) % 0x100) * 0x1_0000_0000
        + ((v / 0x100_0000_0000) % 0x100) * 0x100_0000_0000 + ((v / 0x1_0000_0000_0000) % 0x100) * 0x1_0000_0000_0000
        + ((v / 0x100_0000_0000_0000) % 0x100) * 0x100_0000_0000_0000) by (bit_vector);
}


// ---- the state

/// The value the state gives the pointer of view `k` (`k < 64`): view `k` sits at `2^46 + k * 2^40`, apart from every
/// other view, the stack (below 2^46) and the image (below 2^45), and below 2^47.
pub open spec fn ptr_val(k: int) -> u64 { (0x4000_0000_0000 + k * 0x100_0000_0000) as u64 }

/// `rsp` at entry: `2^45 + 2^42 + 8`, so `rsp + 8` is 16-aligned.
pub open spec fn rsp0() -> u64 { 0x2400_0000_0008 }

/// What the state holds at location `l`: the base of the view whose pointer it is, else 0 (a length word is 0).
pub open spec fn locv(vs: Seq<ArgView>, l: Loc) -> u64 {
    if exists|k: int| 0 <= k < vs.len() && #[trigger] vs[k].ptr == l {
        ptr_val(choose|k: int| 0 <= k < vs.len() && vs[k].ptr == l)
    } else { 0 }
}

pub open spec fn gpr_of(i: nat) -> Gpr {
    if i == 0 { Gpr::Rax } else if i == 1 { Gpr::Rcx } else if i == 2 { Gpr::Rdx } else if i == 3 { Gpr::Rbx }
    else if i == 4 { Gpr::Rsp } else if i == 5 { Gpr::Rbp } else if i == 6 { Gpr::Rsi } else if i == 7 { Gpr::Rdi }
    else if i == 8 { Gpr::R8 } else if i == 9 { Gpr::R9 } else if i == 10 { Gpr::R10 } else if i == 11 { Gpr::R11 }
    else if i == 12 { Gpr::R12 } else if i == 13 { Gpr::R13 } else if i == 14 { Gpr::R14 } else { Gpr::R15 }
}

/// The 8-byte slot at `rsp + o` (`o` a multiple of 8): the return address at 0, else the argument word.
pub open spec fn slot(vs: Seq<ArgView>, ret: u64, o: int) -> u64 {
    if o == 0 { ret } else { locv(vs, Loc::Stack(o as u64)) }
}

pub open spec fn st_byte(vs: Seq<ArgView>, sa: nat, ret: u64, mem0: Map<u64, u8>, a: u64) -> u8 {
    if rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * sa {
        let t = a as int - rsp0() as int;
        byte_of(slot(vs, ret, (t / 8) * 8) as int, t % 8)
    } else if mem0.dom().contains(a) { mem0[a] } else { 0 }
}

/// The addresses `lo <= a < hi` (a finite set, so it can be a state's domain).
pub open spec fn urange(lo: int, hi: int) -> Set<u64> {
    Set::<int>::range(lo, hi).map_by(|x: int| x as u64, |a: u64| a as int)
}

pub proof fn lemma_urange(lo: int, hi: int, a: u64)
    requires 0 <= lo, hi <= 0x1_0000_0000_0000_0000,
    ensures urange(lo, hi).contains(a) <==> lo <= a as int && (a as int) < hi,
{
    broadcast use vstd::set_lib::range_set_properties;
    broadcast use Set::lemma_map_by_contains;
    assert(((a as int) as u64) == a);
}

/// A view's length in bytes (a length word is 0 in the state).
pub open spec fn vlen(v: ArgView) -> int { match v.len { ViewLen::Fixed(n) => n as int, ViewLen::At(_, _) => 0 } }

/// The addresses of views `0..k`.
pub open spec fn vdom(vs: Seq<ArgView>, k: nat) -> Set<u64>
    decreases k,
{
    if k == 0 || k > vs.len() { Set::empty() } else {
        vdom(vs, (k - 1) as nat).union(urange(ptr_val(k - 1) as int, ptr_val(k - 1) as int + vlen(vs[k - 1])))
    }
}

pub proof fn lemma_vdom(vs: Seq<ArgView>, sa: nat, k: nat, a: u64)
    requires seed_wf(vs, sa), k <= vs.len(),
    ensures vdom(vs, k).contains(a) <==> exists|j: int| 0 <= j < k && ptr_val(j) as int <= a as int && (a as int) < ptr_val(j) as int + vlen(vs[j]),
    decreases k,
{
    if k > 0 {
        lemma_vdom(vs, sa, (k - 1) as nat, a);
        assert(loc_ok(vs[k - 1].ptr, sa));
        assert(vlen(vs[k - 1]) < 0x100_0000_0000);
        assert(ptr_val(k - 1) as int == 0x4000_0000_0000 + (k - 1) * 0x100_0000_0000);
        lemma_urange(ptr_val(k - 1) as int, ptr_val(k - 1) as int + vlen(vs[k - 1]), a);
    }
}

/// The entry state: the image as `mem0`/`w0` have it, the stack and the views mapped and writable, the return address
/// and the argument words on the stack, the pointers in their registers.
#[verifier::opaque]
pub open spec fn st_of(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64) -> MState {
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    let reg = urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa).union(vdom(vs, vs.len()));
    MState {
        rip: wrap(b + sym),
        gpr: Seq::new(16, |i: int| if i == 4 { rsp0() } else { locv(vs, Loc::Reg(gpr_of(i as nat))) }),
        xmm: Seq::new(16, |i: int| 0u128),
        flags: Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None },
        mem: Map::new(mem0.dom().union(reg), |a: u64| st_byte(vs, sa, ret, mem0, a)),
        wr: w0.union(reg),
    }
}

pub proof fn lemma_gpr_of(r: Gpr)
    ensures gpr_of(gpr_index(r)) == r, gpr_index(r) < 16, r != Gpr::Rsp ==> gpr_index(r) != 4,
{}

pub proof fn lemma_locv_ptr(vs: Seq<ArgView>, sa: nat, k: int)
    requires seed_wf(vs, sa), 0 <= k < vs.len(),
    ensures locv(vs, vs[k].ptr) == ptr_val(k),
{
    assert(exists|j: int| 0 <= j < vs.len() && #[trigger] vs[j].ptr == vs[k].ptr);
    let j = choose|j: int| 0 <= j < vs.len() && vs[j].ptr == vs[k].ptr;
    assert(j == k);
}

pub proof fn lemma_locv_len(vs: Seq<ArgView>, sa: nat, k: int)
    requires seed_wf(vs, sa), 0 <= k < vs.len(), vs[k].len is At,
    ensures locv(vs, vs[k].len->At_0) == 0,
{
    assert(!exists|j: int| 0 <= j < vs.len() && #[trigger] vs[j].ptr == vs[k].len->At_0) by {
        if exists|j: int| 0 <= j < vs.len() && #[trigger] vs[j].ptr == vs[k].len->At_0 {
            let j = choose|j: int| 0 <= j < vs.len() && vs[j].ptr == vs[k].len->At_0;
            assert(vs[k].len->At_0 != vs[j].ptr);
        }
    }
}

/// Byte `j` of the slot at `rsp0 + o` is that byte of its value.
#[verifier::spinoff_prover]
pub proof fn lemma_st_byte_slot(vs: Seq<ArgView>, sa: nat, ret: u64, mem0: Map<u64, u8>, o: int, j: int)
    requires o % 8 == 0, 0 <= o <= 8 * sa, sa < 0x10_0000, 0 <= j < 8,
    ensures st_byte(vs, sa, ret, mem0, wrap(rsp0() as int + o + j)) == byte_of(slot(vs, ret, o) as int, j),
{
    let q = o / 8;
    assert(o == 8 * q);
    let x = wrap(rsp0() as int + o + j);
    assert(x as int == rsp0() as int + o + j);
    let t = x as int - rsp0() as int;
    assert(t == 8 * q + j);
    assert((8 * q + j) / 8 == q) by (nonlinear_arith) requires 0 <= j < 8;
    assert((8 * q + j) % 8 == j) by (nonlinear_arith) requires 0 <= j < 8;
    assert((t / 8) * 8 == o);
    assert(t % 8 == j);
}

pub proof fn lemma_mem_byte(vs: Seq<ArgView>, sa: nat, ret: u64, mem0: Map<u64, u8>, s: MState, x: u64)
    requires s.mem == Map::<u64, u8>::new(s.mem.dom(), |a: u64| st_byte(vs, sa, ret, mem0, a)), s.mem.dom().contains(x),
    ensures s.mem[x] == st_byte(vs, sa, ret, mem0, x),
{}

/// A slot of the stack region reads back as its value.
#[verifier::spinoff_prover]
pub proof fn lemma_read_slot(vs: Seq<ArgView>, sa: nat, ret: u64, mem0: Map<u64, u8>, s: MState, o: int)
    requires
        s.mem == Map::<u64, u8>::new(s.mem.dom(), |a: u64| st_byte(vs, sa, ret, mem0, a)),
        forall|a: u64| rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * sa ==> s.mem.dom().contains(a),
        o % 8 == 0, 0 <= o <= 8 * sa, sa < 0x10_0000,
    ensures read64(s, (rsp0() as int + o) as u64) == Some(slot(vs, ret, o)),
{
    let a = (rsp0() as int + o) as u64;
    let v = slot(vs, ret, o);
    lemma_bytes_sum(v);
    assert forall|j: int| 0 <= j < 8 implies s.mem.dom().contains(#[trigger] wrap(a + j)) by {
        lemma_read_slot_byte(vs, sa, ret, mem0, s, o, j);
    }
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 0);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 1);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 2);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 3);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 4);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 5);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 6);
    lemma_read_slot_byte(vs, sa, ret, mem0, s, o, 7);
}

/// Byte `j` of a stack slot is mapped and holds byte `j` of the slot's value.
#[verifier::spinoff_prover]
pub proof fn lemma_read_slot_byte(vs: Seq<ArgView>, sa: nat, ret: u64, mem0: Map<u64, u8>, s: MState, o: int, j: int)
    requires
        s.mem == Map::<u64, u8>::new(s.mem.dom(), |a: u64| st_byte(vs, sa, ret, mem0, a)),
        forall|a: u64| rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * sa ==> s.mem.dom().contains(a),
        o % 8 == 0, 0 <= o <= 8 * sa, sa < 0x10_0000, 0 <= j < 8,
    ensures ({
        let a = (rsp0() as int + o) as u64;
        &&& s.mem.dom().contains(wrap(a + j))
        &&& s.mem[wrap(a + j)] == byte_of(slot(vs, ret, o) as int, j)
    }),
{
    let a = (rsp0() as int + o) as u64;
    assert(a as int == rsp0() as int + o);
    assert(wrap(a + j) as int == a as int + j);
    lemma_mem_byte(vs, sa, ret, mem0, s, wrap(a + j));
    lemma_st_byte_slot(vs, sa, ret, mem0, o, j);
    assert(wrap(a + j) == wrap(rsp0() as int + o + j));
}

pub open spec fn wit_req(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, seed: Seed, d: nat, ret: u64) -> bool {
    &&& loaded(img, b, mem0, w0) && img_low(img, b) && in_image(img, b, ret)
    &&& seed_wf(seed.views@, seed.stack_args as nat) && d < 0x100_0000_0000
    &&& seed.views@.len() < 64 && b % 4096 == 0
    &&& forall|a: u64| #[trigger] mem0.dom().contains(a) ==> (a as int) < 0x2000_0000_0000
}

/// What `st_of` is, field by field (the only place it is unfolded).
pub proof fn lemma_st_def(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    ensures ({
        let vs = seed.views@;
        let sa = seed.stack_args as nat;
        let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
        let reg = urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa).union(vdom(vs, vs.len()));
        &&& s.rip == wrap(b + sym) && s.gpr.len() == 16 && s.xmm.len() == 16
        &&& s.gpr[4] == rsp0()
        &&& forall|i: int| 0 <= i < 16 && i != 4 ==> #[trigger] s.gpr[i] == locv(vs, Loc::Reg(gpr_of(i as nat)))
        &&& s.mem.dom() == mem0.dom().union(reg)
        &&& s.mem == Map::<u64, u8>::new(s.mem.dom(), |a: u64| st_byte(vs, sa, ret, mem0, a))
        &&& s.wr == w0.union(reg)
    }),
{
    reveal(st_of);
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    assert(s.gpr[4] == rsp0());
    assert forall|i: int| 0 <= i < 16 && i != 4 implies #[trigger] s.gpr[i] == locv(vs, Loc::Reg(gpr_of(i as nat))) by {}
}

pub open spec fn stk(sa: nat, d: nat) -> Set<u64> { urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa) }

/// The stack region is mapped.
pub proof fn lemma_stack_mapped(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures ({
        let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
        let sa = seed.stack_args as nat;
        &&& forall|a: u64| #[trigger] in_stack(s, seed, d, a) ==> s.mem.dom().contains(a) && s.wr.contains(a) && !in_image(img, b, a)
        &&& forall|a: u64| rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * sa ==> s.mem.dom().contains(a)
    }),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    let sa = seed.stack_args as nat;
    assert forall|a: u64| rsp(s) as int - d <= a as int && (a as int) < rsp(s) as int + 8 + 8 * sa implies
        s.mem.dom().contains(a) && s.wr.contains(a) && !in_image(img, b, a) by {
        lemma_urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa, a);
        if covers(img, b, a as int) { lemma_covers_lt(img, b, a as int); }
    }
    assert forall|a: u64| rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * sa implies s.mem.dom().contains(a) by {
        lemma_urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa, a);
    }
}

/// A register location holds `locv`.
#[verifier::spinoff_prover]
pub proof fn lemma_loc_val_reg(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64, r: Gpr)
    requires r != Gpr::Rsp,
    ensures loc_val(st_of(img, b, mem0, w0, sym, seed, d, ret), Loc::Reg(r)) == Some(locv(seed.views@, Loc::Reg(r))),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    lemma_gpr_of(r);
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    let i = gpr_index(r) as int;
    assert(0 <= i < 16 && i != 4);
    assert(s.gpr[i] == locv(seed.views@, Loc::Reg(gpr_of(i as nat))));
}

/// The stack region is in the state's domain.
#[verifier::spinoff_prover]
pub proof fn lemma_stack_dom(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires seed.stack_args < 0x10_0000, d < 0x100_0000_0000,
    ensures forall|a: u64| rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * seed.stack_args as nat
        ==> st_of(img, b, mem0, w0, sym, seed, d, ret).mem.dom().contains(a),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    let sa = seed.stack_args as nat;
    assert forall|a: u64| rsp0() <= a && (a as int) < rsp0() as int + 8 + 8 * sa implies
        st_of(img, b, mem0, w0, sym, seed, d, ret).mem.dom().contains(a) by {
        lemma_urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa, a);
    }
}

/// A stack slot location holds `locv`.
#[verifier::spinoff_prover]
pub proof fn lemma_loc_val_stack(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64, o: u64)
    requires seed.stack_args < 0x10_0000, d < 0x100_0000_0000, loc_ok(Loc::Stack(o), seed.stack_args as nat),
    ensures loc_val(st_of(img, b, mem0, w0, sym, seed, d, ret), Loc::Stack(o)) == Some(locv(seed.views@, Loc::Stack(o))),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    lemma_stack_dom(img, b, mem0, w0, sym, seed, d, ret);
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    let sa = seed.stack_args as nat;
    assert(o as int % 8 == 0 && 8 <= o && (o as int) < 8 + 8 * sa);
    let q = o as int / 8;
    assert(o as int == 8 * q);
    assert(o as int <= 8 * sa) by (nonlinear_arith) requires o as int == 8 * q, (o as int) < 8 + 8 * sa;
    assert(sa < 0x10_0000);
    lemma_read_slot(seed.views@, sa, ret, mem0, s, o as int);
    assert(rsp(s) == rsp0());
    assert(rsp0() as int + (o as int) < 0x1_0000_0000_0000_0000);
    assert(wrap(rsp(s) + o as int) == (rsp0() as int + o as int) as u64);
    assert(slot(seed.views@, ret, o as int) == locv(seed.views@, Loc::Stack(o)));
}

/// `l` (a location of the seed) holds `locv` in the entry state.
pub proof fn lemma_loc_val(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64, l: Loc)
    requires wit_req(img, b, mem0, w0, seed, d, ret), loc_ok(l, seed.stack_args as nat),
    ensures loc_val(st_of(img, b, mem0, w0, sym, seed, d, ret), l) == Some(locv(seed.views@, l)),
{
    match l {
        Loc::Reg(r) => lemma_loc_val_reg(img, b, mem0, w0, sym, seed, d, ret, r),
        Loc::Stack(o) => lemma_loc_val_stack(img, b, mem0, w0, sym, seed, d, ret, o),
    }
}

/// Every view resolves to its base and length.
pub proof fn lemma_views_at(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures ({
        let vs = seed.views@;
        let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
        forall|k: int| 0 <= k < vs.len() ==> view_at(s, #[trigger] vs[k]) == Some((ptr_val(k), vlen(vs[k]) as nat))
    }),
{
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    assert forall|k: int| 0 <= k < vs.len() implies view_at(s, #[trigger] vs[k]) == Some((ptr_val(k), vlen(vs[k]) as nat)) by {
        assert(loc_ok(vs[k].ptr, sa));
        lemma_loc_val(img, b, mem0, w0, sym, seed, d, ret, vs[k].ptr);
        lemma_locv_ptr(vs, sa, k);
        if let ViewLen::At(l, _) = vs[k].len {
            lemma_loc_val(img, b, mem0, w0, sym, seed, d, ret, l);
            lemma_locv_len(vs, sa, k);
        }
    }
}

/// A view's addresses, as integers.
pub proof fn lemma_in_view(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64, k: int, a: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret), 0 <= k < seed.views@.len(),
    ensures in_view(st_of(img, b, mem0, w0, sym, seed, d, ret), seed.views@[k], a)
        <==> ptr_val(k) as int <= a as int && (a as int) < ptr_val(k) as int + vlen(seed.views@[k]),
{
    lemma_views_at(img, b, mem0, w0, sym, seed, d, ret);
}

pub proof fn lemma_view_bounds(vs: Seq<ArgView>, sa: nat, k: int)
    requires seed_wf(vs, sa), 0 <= k < vs.len(), vs.len() < 64,
    ensures
        vlen(vs[k]) < 0x100_0000_0000, vlen(vs[k]) >= 0,
        ptr_val(k) as int == 0x4000_0000_0000 + k * 0x100_0000_0000,
        ptr_val(k) as int + vlen(vs[k]) <= 0x8000_0000_0000,
{
    assert(loc_ok(vs[k].ptr, sa));
}

/// One view address: mapped, writable, off the stack and the image.
#[verifier::spinoff_prover]
pub proof fn lemma_view_addr(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64, k: int, a: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret), 0 <= k < seed.views@.len(), in_view(st_of(img, b, mem0, w0, sym, seed, d, ret), seed.views@[k], a),
    ensures ({
        let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
        &&& s.mem.dom().contains(a) && s.wr.contains(a)
        &&& !in_stack(s, seed, d, a) && !in_image(img, b, a)
    }),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    lemma_view_bounds(vs, sa, k);
    lemma_in_view(img, b, mem0, w0, sym, seed, d, ret, k, a);
    lemma_vdom(vs, sa, vs.len(), a);
    assert(vdom(vs, vs.len()).contains(a));
    assert(rsp(s) == rsp0());
    if covers(img, b, a as int) { lemma_covers_lt(img, b, a as int); }
}

/// Two views are apart.
#[verifier::spinoff_prover]
pub proof fn lemma_view_pair(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64, k: int, j: int, a: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret), 0 <= k < seed.views@.len(), 0 <= j < seed.views@.len(), j != k,
        in_view(st_of(img, b, mem0, w0, sym, seed, d, ret), seed.views@[k], a),
    ensures !in_view(st_of(img, b, mem0, w0, sym, seed, d, ret), seed.views@[j], a),
{
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    lemma_view_bounds(vs, sa, k);
    lemma_view_bounds(vs, sa, j);
    lemma_in_view(img, b, mem0, w0, sym, seed, d, ret, k, a);
    lemma_in_view(img, b, mem0, w0, sym, seed, d, ret, j, a);
}

/// H3's second half: a view's addresses are mapped, writable ones writable, apart from the stack, the image and every
/// other view.
pub proof fn lemma_views_apart(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures ({
        let vs = seed.views@;
        let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
        forall|k: int, a: u64| 0 <= k < vs.len() && #[trigger] in_view(s, vs[k], a) ==> {
            &&& s.mem.dom().contains(a) && (vs[k].writable ==> s.wr.contains(a))
            &&& !in_stack(s, seed, d, a)
            &&& vs[k].writable ==> !in_image(img, b, a)
            &&& forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable ==> !#[trigger] in_view(s, vs[j], a)
        }
    }),
{
    let vs = seed.views@;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    assert forall|k: int, a: u64| 0 <= k < vs.len() && #[trigger] in_view(s, vs[k], a) implies {
        &&& s.mem.dom().contains(a) && (vs[k].writable ==> s.wr.contains(a))
        &&& !in_stack(s, seed, d, a)
        &&& vs[k].writable ==> !in_image(img, b, a)
        &&& forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable ==> !#[trigger] in_view(s, vs[j], a)
    } by {
        lemma_view_addr(img, b, mem0, w0, sym, seed, d, ret, k, a);
        assert forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable implies !#[trigger] in_view(s, vs[j], a) by {
            lemma_view_pair(img, b, mem0, w0, sym, seed, d, ret, k, j, a);
        }
    }
}

/// H4: the image is as `loaded` has it.
pub proof fn lemma_state_loaded(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures loaded(img, b, st_of(img, b, mem0, w0, sym, seed, d, ret).mem, st_of(img, b, mem0, w0, sym, seed, d, ret).wr),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    assert forall|a: u64| #[trigger] covers(img, b, a as int) implies {
        &&& s.mem.dom().contains(a)
        &&& mem_byte(img, b, a as int, img.rels@.len()) matches Some(v) ==> s.mem[a] == v
        &&& s.wr.contains(a) <==> (img.segs@[seg_idx(img, b, a as int, img.segs@.len())].w
            && !((b as int + img.relro_lo as int) <= (a as int) && (a as int) < (b as int + img.relro_hi as int)))
    } by {
        lemma_covers_lt(img, b, a as int);
        lemma_urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa, a);
        lemma_vdom(vs, sa, vs.len(), a);
    }
}

/// Every address of the entry state is in the canonical half.
#[verifier::spinoff_prover]
pub proof fn lemma_st_canonical(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures forall|a: u64| #[trigger] st_of(img, b, mem0, w0, sym, seed, d, ret).mem.dom().contains(a) ==> (a as int) < user_top(),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    assert forall|a: u64| #[trigger] s.mem.dom().contains(a) implies (a as int) < user_top() by {
        lemma_urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa, a);
        lemma_vdom(vs, sa, vs.len(), a);
        if vdom(vs, vs.len()).contains(a) {
            let j = choose|j: int| 0 <= j < vs.len() && ptr_val(j) as int <= a as int && (a as int) < ptr_val(j) as int + vlen(vs[j]);
            lemma_view_bounds(vs, sa, j);
        }
    }
}

/// The stack, by offsets from `rsp`, is mapped.
#[verifier::spinoff_prover]
pub proof fn lemma_st_stack_wrap(img: Image, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, sym: u64, seed: Seed, d: nat, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures ({
        let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
        forall|o: int| -(d as int) <= o < 8 + 8 * seed.stack_args ==> s.mem.dom().contains(#[trigger] wrap(rsp(s) + o))
    }),
{
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    let sa = seed.stack_args as nat;
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    assert forall|o: int| -(d as int) <= o < 8 + 8 * seed.stack_args implies s.mem.dom().contains(#[trigger] wrap(rsp(s) + o)) by {
        assert(wrap(rsp(s) + o) as int == rsp0() as int + o);
        lemma_urange(rsp0() as int - d, rsp0() as int + 8 + 8 * sa, wrap(rsp(s) + o));
    }
}

/// Some state meets H1-H6 (`seed::entry_ok`), so `theorem::entry_sat` holds and `ct_asm` is not vacuous on a root whose
/// seed is well formed. `mem0`, `w0` are the image's bytes and writable set at base `b` (`loaded`), the image lies
/// below 2^45 with every byte of `mem0` there, the bias page-aligned, and `ret` is an image address.
pub proof fn lemma_entry_sat_witness(img: Image, sym: u64, seed: Seed, d: nat, b: u64, mem0: Map<u64, u8>, w0: Set<u64>, ret: u64)
    requires wit_req(img, b, mem0, w0, seed, d, ret),
    ensures entry_sat(img, sym, seed, d),
{
    let vs = seed.views@;
    let sa = seed.stack_args as nat;
    lemma_st_def(img, b, mem0, w0, sym, seed, d, ret);
    lemma_stack_mapped(img, b, mem0, w0, sym, seed, d, ret);
    lemma_views_at(img, b, mem0, w0, sym, seed, d, ret);
    lemma_views_apart(img, b, mem0, w0, sym, seed, d, ret);
    lemma_state_loaded(img, b, mem0, w0, sym, seed, d, ret);
    lemma_st_canonical(img, b, mem0, w0, sym, seed, d, ret);
    lemma_st_stack_wrap(img, b, mem0, w0, sym, seed, d, ret);
    let s = st_of(img, b, mem0, w0, sym, seed, d, ret);
    lemma_read_slot(vs, sa, ret, mem0, s, 0);
    assert(rsp(s) == rsp0());
    assert(entry_ok(img, b, sym, ret, seed, d, s));
}

/// Spec sanity (plan A9 step 1): the seed of `fn f(d: &[u8], peer: &[u8])` with `d` secret has no public scalars and
/// the views `{rdi, At rsi, secret}`, `{rdx, At rcx, public}`; with an sret return the sret view comes first and the
/// words shift by one; a public `u32` is one public scalar of width 4; a slice's `Pair` against a sized-reference kind
/// is refused (a `Cast` mode never reaches here: `abi_of` is `None` for it).
#[verifier::spinoff_prover]
pub proof fn witness_seed_core()
{
    reveal_with_fuel(go, 4);
    let pair = ArgAbi::Pair { a: 8, b: 8 };
    let v0 = ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: true, writable: false };
    let v1 = ArgView { ptr: Loc::Reg(Gpr::Rdx), len: ViewLen::At(Loc::Reg(Gpr::Rcx), 1), secret: false, writable: false };
    let k = PKind::RefElems { elem_size: 1, mutable: false };
    let r = seed_core(seq![pair, pair], ArgAbi::Ignore, seq![k, k], seq![true, false]);
    assert(r == Some((Seq::<(Loc, u8)>::empty(), seq![v0, v1], 0nat))) by {
        assert(loc_n(0) == Loc::Reg(Gpr::Rdi) && loc_n(1) == Loc::Reg(Gpr::Rsi) && loc_n(2) == Loc::Reg(Gpr::Rdx) && loc_n(3) == Loc::Reg(Gpr::Rcx));
        assert(r is Some);
        assert(r->Some_0.1 =~= seq![v0, v1]);
        assert(r->Some_0.0 =~= Seq::<(Loc, u8)>::empty());
    }
    // sret first
    let rs = seed_core(seq![pair], ArgAbi::Indirect { size: 32 }, seq![k], seq![false]);
    let sret = ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::Fixed(32), secret: true, writable: true };
    let w = ArgView { ptr: Loc::Reg(Gpr::Rsi), len: ViewLen::At(Loc::Reg(Gpr::Rdx), 1), secret: false, writable: false };
    assert(rs is Some);
    assert(rs->Some_0.1 =~= seq![sret, w]);
    // a public u32, a secret u64
    let rp = seed_core(seq![ArgAbi::Direct { size: 4 }, ArgAbi::Direct { size: 8 }], ArgAbi::Direct { size: 8 }, seq![PKind::Plain, PKind::Plain], seq![false, true]);
    assert(rp is Some);
    assert(rp->Some_0.0 =~= seq![(Loc::Reg(Gpr::Rdi), 4u8)]);
    assert(rp->Some_0.1.len() == 0);
    // a slice's pair against a sized reference is refused
    assert(seed_core(seq![pair], ArgAbi::Ignore, seq![PKind::RefSized { size: 4, mutable: false }], seq![false]) is None);
}

} // verus!
