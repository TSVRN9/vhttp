//! Non-vacuity of `abi::entry_rel` and `exit_rel` on a hand-made `fn(u64, &[u8]) -> bool`, and the register and stack
//! placements read off rustc 1.98.1's output (`#[inline(never)]` functions, `-C opt-level=3`).
#[cfg(verus_keep_ghost)]
use crate::abi::*;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, Val};
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::{pointee, wt_args};
use ctmir::json::Json;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// Types: 0 `bool`, 1 `u64`, 2 `&[u8]`, 3 `[u8]`, 4 `u8`. One instance with locals `bool, u64, &[u8]`.
pub open spec fn wit_mir(m: MirCrate) -> bool {
    &&& m.tys@.len() == 5
    &&& m.tys@[0] == TyRow { id: 0, kind: TyKind::RigidTy(RigidTy::Bool) }
    &&& m.tys@[1] == TyRow { id: 1, kind: TyKind::RigidTy(RigidTy::Uint(UintTy::U64)) }
    &&& m.tys@[2] == TyRow { id: 2, kind: TyKind::RigidTy(RigidTy::Ref(Json::Null, 3, Mutability::Not)) }
    &&& m.tys@[3] == TyRow { id: 3, kind: TyKind::RigidTy(RigidTy::Slice(4)) }
    &&& m.tys@[4] == TyRow { id: 4, kind: TyKind::RigidTy(RigidTy::Uint(UintTy::U8)) }
    &&& m.insts@.len() == 1 && m.insts@[0].kind is Item && (m.insts@[0].body matches Some(b) && b.arg_count == 2
        && b.spread_arg is None && b.locals@.len() == 3 && b.locals@[0].ty == 0 && b.locals@[1].ty == 1 && b.locals@[2].ty == 2)
}

pub open spec fn zeros(lo: int, n: nat) -> Map<u64, u8>
    decreases n,
{
    if n == 0 { Map::empty() } else { zeros(lo, (n - 1) as nat).insert((lo + n - 1) as u64, 0u8) }
}

proof fn lemma_zeros(lo: int, n: nat)
    requires 0 <= lo, lo + n <= u64::MAX,
    ensures
        forall|a: u64| #[trigger] zeros(lo, n).dom().contains(a) <==> lo <= a < lo + n,
        forall|a: u64| lo <= a < lo + n ==> #[trigger] zeros(lo, n)[a] == 0u8,
    decreases n,
{
    if n > 0 {
        lemma_zeros(lo, (n - 1) as nat);
        let prev = zeros(lo, (n - 1) as nat);
        let top = (lo + n - 1) as u64;
        assert forall|a: u64| #[trigger] zeros(lo, n).dom().contains(a) <==> lo <= a < lo + n by {
            assert(zeros(lo, n) == prev.insert(top, 0u8));
            assert(prev.dom().contains(a) <==> lo <= a < lo + n - 1);
        }
        assert forall|a: u64| lo <= a < lo + n implies #[trigger] zeros(lo, n)[a] == 0u8 by {
            assert(zeros(lo, n) == prev.insert(top, 0u8));
            if a != top { assert(prev[a] == 0u8); }
        }
    }
}

proof fn lemma_wit_tys(m: MirCrate)
    requires wit_mir(m),
    ensures
        rigid(m, 0) == Some(RigidTy::Bool), rigid(m, 1) == Some(RigidTy::Uint(UintTy::U64)),
        rigid(m, 2) == Some(RigidTy::Ref(Json::Null, 3, Mutability::Not)), rigid(m, 3) == Some(RigidTy::Slice(4)),
        rigid(m, 4) == Some(RigidTy::Uint(UintTy::U8)),
        tfuel(m) == 6,
{
    reveal_with_fuel(find_from, 6);
}

// ---- the call `(7, &[0, 0])`: two bytes at 0x1000, the stack [0x8000, 0x8010) with rsp = 0x8008 ----

pub open spec fn wit_elems() -> Seq<Val> { seq![Val::Int(0), Val::Int(0)] }
pub open spec fn wit_args() -> Seq<Val> { seq![Val::Int(7), Val::Shr(Box::new(Val::Arr(wit_elems())))] }
pub open spec fn wit_slots() -> Seq<Val> { seq![Val::Unit, Val::Unit] }
pub open spec fn wit_mem() -> Map<u64, u8> { zeros(0x1000, 2).union_prefer_right(zeros(0x8000, 16)) }

pub open spec fn wit_gpr() -> Seq<u64> {
    Seq::new(16, |i: int| if i == 7 { 7u64 } else if i == 6 { 0x1000u64 } else if i == 2 { 2u64 }
        else if i == 4 { 0x8008u64 } else { 0u64 })
}

pub open spec fn wit_state() -> MState {
    MState { rip: 0x100, gpr: wit_gpr(), xmm: Seq::new(16, |i: int| 0u128), flags: arbitrary(), mem: wit_mem(),
        wr: Set::<u64>::range(0x8000, 0x8008), df: false, doitm: Doitm::Nop }
}

pub open spec fn wit_lay() -> Layout {
    Layout { base: 0, fs: 0, ret: le_bytes(wit_mem(), 0x8008, 8) as u64, rsp: 0x8008, stk: 8,
        ptrs: seq![seq![], seq![0x1000u64, 2u64], seq![]], args: seq![] }
}

proof fn lemma_wit_mem()
    ensures
        forall|a: u64| #[trigger] wit_mem().dom().contains(a) <==> (0x1000 <= a < 0x1002 || 0x8000 <= a < 0x8010),
        wit_mem()[0x1000u64] == 0u8, wit_mem()[0x1001u64] == 0u8,
{
    lemma_zeros(0x1000, 2);
    lemma_zeros(0x8000, 16);
    assert(zeros(0x1000, 2)[0x1000u64] == 0u8 && zeros(0x1000, 2)[0x1001u64] == 0u8);
    assert(!zeros(0x8000, 16).dom().contains(0x1000u64) && !zeros(0x8000, 16).dom().contains(0x1001u64));
    assert(zeros(0x1000, 2).dom().contains(0x1000u64) && zeros(0x1000, 2).dom().contains(0x1001u64));
}

/// Pass modes and placements: the `u64` in rdi, the slice in rsi and rdx, nothing owned by the callee.
proof fn lemma_wit_modes(m: MirCrate, b: Body)
    requires wit_mir(m), m.insts@[0].body == Some(b),
    ensures
        pass_mode(m, 1) == Some(Mode::One(8)), pass_mode(m, 2) == Some(Mode::Two(8, 8, 8)),
        ret_mode(m, 0) == Some(Mode::One(1)),
        cursor(m, b, 2) == (3nat, 0nat),
        arg_places(m, b, 0) == seq![ArgAt::Reg(7)],
        arg_places(m, b, 1) == seq![ArgAt::Reg(6), ArgAt::Reg(2)],
        !is_mut_ref(m, 1), !is_mut_ref(m, 2),
        forall|k: int| 0 <= k <= 2 ==> (#[trigger] excl(m, b, wit_lay().ptrs, k)) is None,
{
    lemma_wit_tys(m);
    reveal_with_fuel(cursor, 4);
    assert(size_of(m, 0, 6) == Some(1nat) && size_of(m, 1, 6) == Some(8nat) && size_of(m, 2, 6) == Some(16nat));
    assert(pass_mode(m, 0) == Some(Mode::One(1)) && pass_mode(m, 1) == Some(Mode::One(8)));
    assert(pass_mode(m, 2) == Some(Mode::Two(8, 8, 8)));
    assert(cursor(m, b, 0) == (0nat, 0nat));
    assert(cursor(m, b, 1) == (1nat, 0nat));
    assert(arg_places(m, b, 0) =~= seq![ArgAt::Reg(7)]);
    assert(arg_places(m, b, 1) =~= seq![ArgAt::Reg(6), ArgAt::Reg(2)]);
}

proof fn lemma_wit_u64(m: MirCrate, ok: spec_fn(int, int) -> bool)
    requires wit_mir(m),
    ensures repr(m, 1, Val::Int(7), value_rd(Mode::One(8), 7u64, 0), 0, wit_mem(), ok),
{
    lemma_wit_tys(m);
    lemma_wit_words();
    assert(bits(ctcore::syntax::IntTy::U64) == 64);
    assert(pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert(size_of(m, 1, 6) == Some(8nat));
}

proof fn lemma_wit_elem(m: MirCrate, ok: spec_fn(int, int) -> bool, i: int)
    requires wit_mir(m), 0 <= i < 2,
    ensures repr(m, 4, Val::Int(0), mem_rd(wit_mem(), 0x1000), i, wit_mem(), ok),
{
    lemma_wit_tys(m);
    lemma_wit_mem();
    reveal_with_fuel(rd_le, 2);
    let r = mem_rd(wit_mem(), 0x1000);
    assert(wrap(0x1000 + i) == (0x1000 + i) as u64);
    assert(r(i) == 0);
    assert(rd_le(r, i, 1) == 0);
    assert(bits(ctcore::syntax::IntTy::U8) == 8);
    assert(pow2(8) == 0x100) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert(size_of(m, 4, 6) == Some(1nat));
}

/// The words of the registers read back.
proof fn lemma_wit_words()
    ensures
        rd_le(value_rd(Mode::One(8), 7u64, 0), 0, 8) == 7,
        rd_le(value_rd(Mode::Two(8, 8, 8), 0x1000u64, 2u64), 0, 8) == 0x1000,
        rd_le(value_rd(Mode::Two(8, 8, 8), 0x1000u64, 2u64), 8, 8) == 2,
        rd_le(value_rd(Mode::One(1), 1u64, 0), 0, 1) == 1,
{
    assert(rd_le(value_rd(Mode::One(8), 7u64, 0), 0, 8) == 7) by (compute_only);
    assert(rd_le(value_rd(Mode::Two(8, 8, 8), 0x1000u64, 2u64), 0, 8) == 0x1000) by (compute_only);
    assert(rd_le(value_rd(Mode::Two(8, 8, 8), 0x1000u64, 2u64), 8, 8) == 2) by (compute_only);
    assert(rd_le(value_rd(Mode::One(1), 1u64, 0), 0, 1) == 1) by (compute_only);
}

proof fn lemma_wit_slice(m: MirCrate, ok: spec_fn(int, int) -> bool)
    requires wit_mir(m), ok(0x1000, 2),
    ensures repr(m, 2, wit_args()[1], value_rd(Mode::Two(8, 8, 8), 0x1000u64, 2u64), 0, wit_mem(), ok),
{
    lemma_wit_tys(m);
    lemma_wit_mem();
    lemma_wit_words();
    assert(size_of(m, 2, 6) == Some(16nat));
    assert(size_of(m, 4, 6) == Some(1nat) && align_of(m, 4, 6) == Some(1nat));
    assert forall|i: int| 0 <= i < 2 implies repr(m, 4, #[trigger] wit_elems()[i], mem_rd(wit_mem(), 0x1000), i * 1,
        wit_mem(), ok) by {
        lemma_wit_elem(m, ok, i);
    }
    assert(pointee_ok(wit_mem(), ok, 0x1000, 2, 1)) by {
        assert forall|k: int| 0 <= k < 2 implies wit_mem().dom().contains(#[trigger] wrap(0x1000 + k)) by {
            assert(wrap(0x1000 + k) == (0x1000 + k) as u64);
        }
    }
    assert(pointee_repr(m, 3, Val::Arr(wit_elems()), 0x1000, 2, wit_mem(), ok, ok));
}

proof fn lemma_wit_stack(w: World)
    requires w.img.segs@.len() == 0,
    ensures stack_ok(w.img, wit_lay(), 0, wit_state()),
{
    let s = wit_state();
    lemma_wit_mem();
    assert(mapped(s, 0x8000, 16)) by {
        assert forall|k: int| 0 <= k < 16 implies s.mem.dom().contains(#[trigger] wrap(0x8000 + k)) by {
            assert(wrap(0x8000 + k) == (0x8000 + k) as u64);
        }
    }
    assert(writable(s, 0x8000, 8)) by {
        assert forall|k: int| 0 <= k < 8 implies s.wr.contains(#[trigger] wrap(0x8000 + k)) by {
            assert(wrap(0x8000 + k) == (0x8000 + k) as u64);
        }
    }
    assert(writable(s, 0x8010, 0));
}

proof fn lemma_wit_rep0(w: World, b: Body)
    requires wit_mir(w.m), w.m.insts@[0].body == Some(b),
    ensures arg_rep(w, b, wit_lay(), wit_args()[0], wit_slots()[0], 0, wit_state()),
{
    hide(repr);
    hide(wit_mem);
    hide(pass_mode);
    hide(cursor);
    hide(arg_places);
    hide(excl);
    hide(ret_mode);
    let m = w.m;
    lemma_wit_tys(m);
    lemma_wit_modes(m, b);
    lemma_wit_u64(m, shared_ok(w, b, wit_lay(), 0));
}

proof fn lemma_wit_rep1(w: World, b: Body)
    requires wit_mir(w.m), w.m.insts@[0].body == Some(b),
    ensures arg_rep(w, b, wit_lay(), wit_args()[1], wit_slots()[1], 1, wit_state()),
{
    hide(repr);
    hide(wit_mem);
    hide(pass_mode);
    hide(cursor);
    hide(arg_places);
    hide(excl);
    hide(ret_mode);
    let m = w.m;
    lemma_wit_tys(m);
    lemma_wit_modes(m, b);
    let ok = shared_ok(w, b, wit_lay(), 0);
    assert(ok(0x1000, 2));
    lemma_wit_slice(m, ok);
}

proof fn lemma_wit_entry(w: World)
    requires wit_mir(w.m), w.img.segs@.len() == 0, w.img.rels@.len() == 0,
    ensures entry_rel(w, 0, 0x100, wit_lay(), wit_args(), wit_slots(), wit_state()),
{
    hide(arg_rep);
    hide(stack_ok);
    hide(wit_mem);
    hide(pass_mode);
    hide(cursor);
    hide(arg_places);
    hide(excl);
    hide(ret_mode);
    hide(size_of);
    let m = w.m;
    let b = m.insts@[0].body->Some_0;
    let (s, lay) = (wit_state(), wit_lay());
    lemma_wit_tys(m);
    lemma_wit_modes(m, b);
    lemma_wit_rep0(w, b);
    lemma_wit_rep1(w, b);
    lemma_wit_stack(w);
    crate::xops::lemma_le_bound(wit_mem(), 0x8008, 8);
    assert(pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert forall|k: int| 0 <= k <= 2 implies #[trigger] owned_ok(w, b, lay, 0, s, k) by {
        assert(excl(m, b, lay.ptrs, k) is None);
    }
}

proof fn lemma_wit_wt(m: MirCrate)
    requires wit_mir(m),
    ensures wt_args(m, 0, wit_args(), wit_slots()),
{
    lemma_wit_tys(m);
    reveal_with_fuel(ty_free, 4);
    reveal_with_fuel(wt_rec, 4);
    assert(!is_mut_ref(m, 1) && !is_mut_ref(m, 2));
    assert(bits(ctcore::syntax::IntTy::U64) == 64 && bits(ctcore::syntax::IntTy::U8) == 8);
    assert(pow2(64) == 0x1_0000_0000_0000_0000 && pow2(8) == 0x100) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert(wt_val(m, 1, wit_args()[0]));
    assert forall|i: int| 0 <= i < 2 implies wt_rec(m, 4, #[trigger] wit_elems()[i]) by {}
    assert(wt_rec(m, 3, Val::Arr(wit_elems())));
    assert(wt_val(m, 2, wit_args()[1]));
}

/// Returning `true` in `al` with `rsp` popped satisfies `exit_rel`.
proof fn witness_exit(w: World)
    requires wit_mir(w.m),
    ensures ({
        let s = wit_state();
        let fr = ctcore::sem::Frame { locals: seq![Val::Int(1)], slots: wit_slots() };
        let s2 = MState { rip: wit_lay().ret, gpr: s.gpr.update(0, 1u64).update(4, 0x8010u64), ..s };
        exit_rel(w, 0, wit_lay(), fr, s, s2)
    }),
{
    hide(wit_mem);
    hide(pass_mode);
    hide(cursor);
    hide(excl);
    let m = w.m;
    let b = m.insts@[0].body->Some_0;
    lemma_wit_tys(m);
    lemma_wit_modes(m, b);
    lemma_wit_words();
    crate::xops::lemma_le_bound(wit_mem(), 0x8008, 8);
    assert(pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    let s = wit_state();
    let s2 = MState { rip: wit_lay().ret, gpr: s.gpr.update(0, 1u64).update(4, 0x8010u64), ..s };
    assert(wrap(0x8008int + 8) == 0x8010u64);
    assert(sysv_ret(s, s2));
    assert(pow2(1) == 2) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert(bits(ctcore::syntax::IntTy::Bool) == 1);
    assert(size_of(m, 0, 6) == Some(1nat));
}

/// So the hypotheses of a row over this crate are satisfiable.
proof fn lemma_witness(w: World)
    requires wit_mir(w.m), w.img.segs@.len() == 0, w.img.rels@.len() == 0,
    ensures
        exists|lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState|
            #[trigger] entry_rel(w, 0, 0x100, lay, a, sl, s) && wt_args(w.m, 0, a, sl),
{
    lemma_wit_entry(w);
    lemma_wit_wt(w.m);
}
/// The crate above exists, so `entry_rel` is satisfiable, and `exit_rel` after it.
pub fn witness_entry() {
    let locals = vec![
        LocalDecl { ty: 0, span: 0, mutability: Mutability::Not },
        LocalDecl { ty: 1, span: 0, mutability: Mutability::Not },
        LocalDecl { ty: 2, span: 0, mutability: Mutability::Not },
    ];
    let body = Body { blocks: Vec::new(), locals, arg_count: 2, var_debug_info: Vec::new(), spread_arg: None, span: 0 };
    let inst = Inst { id: 0, def: 0, name: Vec::new(), key: Vec::new(), krate: Vec::new(), path: Vec::new(),
        parent_kind: None, kind: InstanceKind::Item, body: Some(body), fn_sig: None };
    let m = MirCrate {
        crate_name: Vec::new(), items: Vec::new(), insts: vec![inst], calls: Vec::new(), drops: Vec::new(),
        tys: vec![
            TyRow { id: 0, kind: TyKind::RigidTy(RigidTy::Bool) },
            TyRow { id: 1, kind: TyKind::RigidTy(RigidTy::Uint(UintTy::U64)) },
            TyRow { id: 2, kind: TyKind::RigidTy(RigidTy::Ref(Json::Null, 3, Mutability::Not)) },
            TyRow { id: 3, kind: TyKind::RigidTy(RigidTy::Slice(4)) },
            TyRow { id: 4, kind: TyKind::RigidTy(RigidTy::Uint(UintTy::U8)) },
        ],
        adts: Vec::new(), consts: Vec::new(), layouts: Vec::new(), allocs: Vec::new(), spans: Vec::new(),
    };
    let img = Image { fixed: false, segs: Vec::new(), syms: Vec::new(), rels: Vec::new(), relro_lo: 0, relro_hi: 0 };
    proof {
        let w = World { img, mem: arbitrary(), m, cp: arbitrary() };
        lemma_witness(w);
        witness_exit(w);
        witness_places();
    }
}

/// Placements seen in the compiler's output: a slice as the sixth and seventh eightbyte straddles r9 and `[rsp + 8]`; a
/// `u128` with one register left goes to `[rsp + 8]` and leaves r9 free; after one stack argument it starts at
/// `[rsp + 24]`.
proof fn witness_places() {
    assert(place(Mode::Two(8, 8, 8), 5, 0) == (seq![ArgAt::Reg(9), ArgAt::Stk(0)], 6nat, 8nat)) by (compute);
    assert(place(Mode::Wide, 5, 0) == (seq![ArgAt::Stk(0), ArgAt::Stk(8)], 5nat, 16nat)) by (compute);
    assert(place(Mode::Wide, 6, 8) == (seq![ArgAt::Stk(16), ArgAt::Stk(24)], 6nat, 32nat)) by (compute);
    assert(place(Mode::Wide, 1, 0) == (seq![ArgAt::Reg(6), ArgAt::Reg(2)], 3nat, 0nat)) by (compute);
    assert(pair_off(1, 4) == 4 && pair_off(8, 8) == 8 && pair_off(4, 4) == 4) by (compute);
}

} // verus!
