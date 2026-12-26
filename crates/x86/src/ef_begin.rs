//! **Where the simulation begins** (docs/x86/calls.md §2.1, E0): for every entry of `rt_start` that `_start` makes there is a first pair, `ef_sim::starts_at`. Its
//! MIR memory has the globals, the allocator's records and the locals of `rt_start`, one object in each stretch of 2^20 addresses from 2^57 on, but
//! for the records, which lie where the machine has them. Where in its stretch an object starts is the relation's to choose (`at`), for MIR and the
//! machine must agree modulo 4096.
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{firm, hale, in_slot, is_local, laid, lemma_slot_end, locs_of};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::is_block;
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::whole::*;
#[cfg(verus_keep_ghost)]
use crate::elf::{code_of, loaded};
use crate::elf::Image;
use crate::mem_run::Fix;
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::boot_ret;
use crate::step::Ctx;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::is_mut_ref;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{lemma_cap, lemma_enc, lemma_enc_pv};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::apart;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_prim, x_rigid, x_szal, Cx};
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

pub spec const BASE: nat = 0x200_0000_0000_0000;

pub spec const SLOT: nat = 0x10_0000;

/// The most objects beside the blocks of the heap: the globals, and the locals of every activation.
pub spec const MOST: nat = 0x100_0000_0000;

/// Object `k` starts at `at(k)` in its stretch.
pub open spec fn slot(at: spec_fn(nat) -> nat, k: nat) -> nat { BASE + k * SLOT + at(k) }

/// An object of `n` bytes, aligned to `al`, fits in stretch `k`.
pub open spec fn fits_slot(at: spec_fn(nat) -> nat, k: nat, n: nat, al: nat) -> bool { al > 0 && slot(at, k) % al == 0 && at(k) + n <= SLOT }

/// Every object starts in the first 4096 addresses of its stretch, aligned: `at(k)` may be the address the machine has it at, modulo 4096.
pub open spec fn seats(m: MirCrate, b: Body, at: spec_fn(nat) -> nat) -> bool {
    &&& forall|k: nat| #[trigger] at(k) < 4096
    &&& forall|k: nat| k < m.allocs@.len() ==> (#[trigger] glob_sz(m, k) matches Some((_, al)) ==> al > 0 && at(k) % al == 0)
    &&& forall|j: int| 0 <= j < b.locals@.len() ==> (szal(m, (#[trigger] b.locals@[j]).ty) matches Some((_, al)) ==> al > 0 && at(first(m) + j as nat) % al == 0)
}

/// An object that fits wherever `seats` puts it.
pub open spec fn small(n: nat, al: nat) -> bool { n <= 0x8_0000 && al > 0 && 4096nat % al == 0 }

/// **What the check of the body establishes**: `insts[i]` is of the form of `rt_start`, and its locals and the globals are of a size that fits.
pub open spec fn begin_ok(m: MirCrate, t: Boot, i: nat) -> bool {
    i < m.insts@.len() && (m.insts@[i as int].body matches Some(b) && takes_two(m, i, b) && 0 < t.recs < 0x4000_0000_0000
        && (forall|k: nat| k < m.allocs@.len() ==> (#[trigger] glob_sz(m, k) matches Some((n, al)) ==> small(n, al)))
        && (forall|j: int| 0 <= j < b.locals@.len() ==> (szal(m, (#[trigger] b.locals@[j]).ty) matches Some((n, al)) && small(n, al))))
}

/// The size and alignment of global `k`, if it is memory.
pub open spec fn glob_sz(m: MirCrate, k: nat) -> Option<(nat, nat)> {
    match m.allocs@[k as int].alloc { GlobalAlloc::Memory(a) => Some((a.bytes@.len(), a.align as nat)), _ => None }
}

/// The number of the first local.
pub open spec fn first(m: MirCrate) -> nat { m.allocs@.len() + 1 }

/// `at` leaves room for all globals and the locals of `b`.
pub open spec fn at_ok(m: MirCrate, b: Body, at: spec_fn(nat) -> nat) -> bool {
    &&& forall|k: nat| k < m.allocs@.len() ==> (#[trigger] glob_sz(m, k) matches Some((n, al)) ==> fits_slot(at, k, n, al))
    &&& forall|j: int| 0 <= j < b.locals@.len() ==> (szal(m, (#[trigger] b.locals@[j]).ty) matches Some((n, al)) && fits_slot(at, first(m) + j as nat, n, al))
}

/// `insts[i]` takes the records' address and the mode, as `rt_start` does.
pub open spec fn takes_two(m: MirCrate, i: nat, b: Body) -> bool {
    &&& i < m.insts@.len() && (m.insts@[i as int].kind is Item || m.insts@[i as int].kind is Shim) && m.insts@[i as int].body == Some(b)
    &&& b.arg_count == 2 && b.locals@.len() >= 3 && b.spread_arg is None && first(m) + b.locals@.len() <= MOST
    &&& rigid_raw(m, b.locals@[1].ty) && szal(m, b.locals@[1].ty) == Some((8nat, 8nat))
    &&& prim(m, b.locals@[2].ty) == Some(CTy::U64) && szal(m, b.locals@[2].ty) == Some((8nat, 8nat))
}

pub open spec fn rigid_raw(m: MirCrate, t: Ty) -> bool { ctmir::sem::rigid(m, t) matches Some(r) && r is RawPtr }

/// The arguments: the records' address and the mode.
pub open spec fn vs0(m: MirCrate, b: Body, recs: nat, mode: u64) -> Seq<EV> {
    seq![EV { ty: b.locals@[1].ty, bs: enc_pv(obj_pv(recs, m.allocs@.len())) }, EV { ty: b.locals@[2].ty, bs: enc(mode as nat, 8, None) }]
}

/// Their bytes.
pub open spec fn args0(m: MirCrate, recs: nat, mode: u64) -> Seq<Seq<AB>> { seq![enc_pv(obj_pv(recs, m.allocs@.len())), enc(mode as nat, 8, None)] }

/// Local `j` at the start: an argument, or nothing yet.
pub open spec fn local0(m: MirCrate, b: Body, at: spec_fn(nat) -> nat, recs: nat, mode: u64, j: int) -> Obj {
    let (z, al) = szal(m, b.locals@[j].ty)->Some_0;
    Obj { addr: slot(at, first(m) + j as nat), size: z, align: al, live: true, kind: OKind::Stack, wr: true, bytes: init_bytes(args0(m, recs, mode), j as nat, z) }
}

/// `main_mem` and the first `n` locals.
pub open spec fn mem0(m: MirCrate, b: Body, e: EEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64, n: nat) -> Mem {
    let g = main_mem(m, e, recs);
    Mem { objs: g.objs + Seq::new(n, |j: int| local0(m, b, at, recs, mode, j)), ..g }
}

/// **The first configuration.**
pub open spec fn cfg0(m: MirCrate, i: nat, b: Body, e: EEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64) -> Cfg {
    let n = b.locals@.len();
    Cfg {
        mem: mem0(m, b, e, at, recs, mode, n),
        stk: seq![EFr { inst: i, bb: 0, locs: Seq::new(n, |j: int| first(m) + j as nat), muts: muts_of(m, b, vs0(m, b, recs, mode)), dest: None, next: None }],
        io: seq![],
    }
}

/// The addresses settled at the start.
pub open spec fn ch0(m: MirCrate, b: Body, at: spec_fn(nat) -> nat) -> Ch { Ch { ob: Seq::new(first(m) + b.locals@.len(), |k: int| Some(slot(at, k as nat))), mp: seq![], nu: Map::empty() } }

/// `fx` places the globals so.
pub open spec fn fx_at(m: MirCrate, fx: Fx, at: spec_fn(nat) -> nat) -> bool { forall|k: nat| k < m.allocs@.len() ==> #[trigger] (fx.glob)(k) == slot(at, k) }

/// An environment that places the globals and functions as `fx` does.
pub open spec fn env_fx(fx: Fx) -> EEnv {
    EEnv { io: |_i, _c| arbitrary(), map: |_s, _n| arbitrary(), heap: |_s, _n, _a| None, stack: |_s, _n, _a| None, glob: fx.glob, func: fx.func, cmp: fx.cmp, strict: false, num: Some(|_m, _p| arbitrary()) }
}

/// **The first pair.**
pub open spec fn first_pt(m: MirCrate, fx: Fx, t: Boot, i: nat, x: Start, at: spec_fn(nat) -> nat) -> Pt {
    let b = m.insts@[i as int].body->Some_0;
    Pt { ch: ch0(m, b, at), c: cfg0(m, i, b, env_fx(fx), at, (x.base + t.recs) as nat, x.s.gpr[6]), s: x.s, k: 0 }
}

/// The two runs from `x.s`.
pub open spec fn side(m: MirCrate, fx: Fx, kn: Known, img: Image, t: Boot, x: Start) -> Side {
    Side { m, fx, kn, z: Fix { ctx: Ctx { fs: x.fs, code: code_of(img, x.base) }, e: x.e, ret: boot_ret(t, x.base), rsp0: x.s.gpr[4], sp: 0, at: 0, bs: seq![] } }
}

/// `inv` goes on for ever or to an end both sides agree on, and holds at the start with the objects at `at`.
pub open spec fn steps(m: MirCrate, img: Image, t: Boot, i: nat, x: Start, fx: Fx, kn: Known, inv: spec_fn(Pt) -> bool, at: spec_fn(nat) -> nat) -> bool {
    &&& seats(m, m.insts@[i as int].body->Some_0, at) && fx_at(m, fx, at) && honest_fx(fx)
    &&& closed(side(m, fx, kn, img, t, x), inv) && inv(first_pt(m, fx, t, i, x, at))
}

/// **What the check of the pieces is to give**: from every entry of `rt_start` the pieces go on or end.
pub open spec fn stepped(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat) -> bool {
    forall|x: Start| #[trigger] at_main(img, t, stk, x) ==> exists|fx: Fx, kn: Known, inv: spec_fn(Pt) -> bool, at: spec_fn(nat) -> nat| #[trigger] steps(m, img, t, i, x, fx, kn, inv, at)
}

// ---- the proof ----

/// The globals do not depend on more than `fx`.
pub proof fn lemma_same_globals(m: MirCrate, e: EEnv, d: EEnv, recs: nat)
    requires e.glob == d.glob, e.func == d.func,
    ensures main_mem(m, e, recs) == main_mem(m, d, recs),
{
    assert forall|a: Allocation, i: nat| #[trigger] abyte(m, e, a, i) == abyte(m, d, a, i) by {}
    assert forall|k: int| 0 <= k < m.allocs@.len() implies #[trigger] glob_obj(m, e, k as nat) == glob_obj(m, d, k as nat) by {
        if let GlobalAlloc::Memory(a) = m.allocs@[k].alloc {
            assert forall|i: nat| i < a.bytes@.len() && alloc_ok(m, e, a) implies (#[trigger] abyte(m, d, a, i)) is Some by { assert(abyte(m, e, a, i) is Some); }
            assert forall|i: nat| i < a.bytes@.len() && alloc_ok(m, d, a) implies (#[trigger] abyte(m, e, a, i)) is Some by { assert(abyte(m, d, a, i) is Some); }
            if alloc_ok(m, e, a) { assert(alloc_bytes(m, e, a)->Ok_0 =~= alloc_bytes(m, d, a)->Ok_0); }
        }
    }
    assert(glob_mem(m, e).objs =~= glob_mem(m, d).objs);
}

/// Where the live objects of `mem0` are: the records low, all others each in its stretch.
spec fn placed(m: MirCrate, mem: Mem, at: spec_fn(nat) -> nat, recs: nat) -> bool {
    forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] mem.objs[k]).live ==>
        if k == m.allocs@.len() { mem.objs[k].addr == recs && mem.objs[k].size == 4096 && mem.objs[k].align == 8 }
        else { mem.objs[k].addr == slot(at, k as nat) && fits_slot(at, k as nat, mem.objs[k].size, mem.objs[k].align) }
}

/// Two objects in two stretches, or one in a stretch and one below all, are apart.
proof fn lemma_slots(at: spec_fn(nat) -> nat, j: nat, k: nat, n: nat, z: nat)
    requires j != k, at(j) + n <= SLOT, at(k) + z <= SLOT,
    ensures apart(slot(at, j), n, slot(at, k), z),
{
    if j < k { assert((j + 1) * SLOT <= k * SLOT) by (nonlinear_arith) requires j < k; } else { assert((k + 1) * SLOT <= j * SLOT) by (nonlinear_arith) requires k < j; }
    assert((j + 1) * SLOT == j * SLOT + SLOT && (k + 1) * SLOT == k * SLOT + SLOT) by (nonlinear_arith);
}

/// There is room in a stretch without a live object.
proof fn lemma_slot_room(m: MirCrate, mem: Mem, at: spec_fn(nat) -> nat, recs: nat, k: nat, n: nat, al: nat)
    requires
        placed(m, mem, at, recs), recs + 4096 <= BASE, k < MOST, fits_slot(at, k, n, al), k < mem.objs.len() ==> !mem.objs[k as int].live,
    ensures room(mem, slot(at, k), n, al),
{
    assert(k * SLOT + SLOT <= MOST * SLOT) by (nonlinear_arith) requires k + 1 <= MOST;
    assert(MOST * SLOT == 0x1000_0000_0000_0000) by (compute);
    assert forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live && mem.objs[q].size > 0 && n > 0
        implies apart(slot(at, k), n, mem.objs[q].addr, mem.objs[q].size) by {
        if q != m.allocs@.len() { lemma_slots(at, k, q as nat, n, mem.objs[q].size); }
    }
}

proof fn lemma_main_placed(m: MirCrate, e: EEnv, b: Body, at: spec_fn(nat) -> nat, recs: nat)
    requires at_ok(m, b, at), forall|k: nat| k < m.allocs@.len() ==> #[trigger] (e.glob)(k) == slot(at, k),
    ensures placed(m, main_mem(m, e, recs), at, recs),
{
    let mem = main_mem(m, e, recs);
    assert forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] mem.objs[k]).live && k != m.allocs@.len() implies
        mem.objs[k].addr == slot(at, k as nat) && fits_slot(at, k as nat, mem.objs[k].size, mem.objs[k].align) by {
        assert(mem.objs[k] == glob_obj(m, e, k as nat));
        assert(glob_sz(m, k as nat) is Some);
        assert((e.glob)(k as nat) == slot(at, k as nat));
    }
}

proof fn lemma_main_apart(m: MirCrate, e: EEnv, b: Body, at: spec_fn(nat) -> nat, recs: nat)
    requires
        at_ok(m, b, at), forall|k: nat| k < m.allocs@.len() ==> #[trigger] (e.glob)(k) == slot(at, k), first(m) <= MOST,
        recs > 0, recs % 8 == 0, recs + 4096 <= BASE,
    ensures mem_apart(main_mem(m, e, recs)),
{
    let mem = main_mem(m, e, recs);
    lemma_main_placed(m, e, b, at, recs);
    assert forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] mem.objs[k]).live implies
        room(Mem { objs: mem.objs.update(k, Obj { live: false, ..mem.objs[k] }), ..mem }, mem.objs[k].addr, mem.objs[k].size, mem.objs[k].align) by {
        let r = Mem { objs: mem.objs.update(k, Obj { live: false, ..mem.objs[k] }), ..mem };
        assert(placed(m, r, at, recs)) by {
            assert forall|q: int| 0 <= q < r.objs.len() && (#[trigger] r.objs[q]).live implies q != k && r.objs[q] == mem.objs[q] by {}
        }
        if k == m.allocs@.len() {
            assert forall|q: int| 0 <= q < r.objs.len() && (#[trigger] r.objs[q]).live && r.objs[q].size > 0 implies apart(recs, 4096, r.objs[q].addr, r.objs[q].size) by {
                assert(r.objs[q] == mem.objs[q]);
            }
        } else { lemma_slot_room(m, r, at, recs, k as nat, mem.objs[k].size, mem.objs[k].align); }
    }
}

/// The locals get their places.
proof fn lemma_locals(m: MirCrate, i: nat, b: Body, fx: Fx, e: EEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64, n: nat)
    requires
        takes_two(m, i, b), at_ok(m, b, at), fx_at(m, fx, at), follows(fx, e, ch0(m, b, at), seq![]), recs + 4096 <= BASE, n <= b.locals@.len(),
    ensures
        new_locals(m, e, main_mem(m, e, recs), b, args0(m, recs, mode), n) == Ok::<(Mem, Seq<nat>), Er>((mem0(m, b, e, at, recs, mode, n), Seq::new(n, |j: int| first(m) + j as nat))),
        placed(m, mem0(m, b, e, at, recs, mode, n), at, recs),
    decreases n,
{
    let g = main_mem(m, e, recs);
    if n == 0 {
        assert(mem0(m, b, e, at, recs, mode, 0).objs =~= g.objs);
        assert(Seq::new(0, |j: int| first(m) + j as nat) =~= seq![]);
        lemma_main_placed(m, e, b, at, recs);
    } else {
        let k = (n - 1) as nat;
        lemma_locals(m, i, b, fx, e, at, recs, mode, k);
        let (m1, m2) = (mem0(m, b, e, at, recs, mode, k), mem0(m, b, e, at, recs, mode, n));
        let (z, al) = szal(m, b.locals@[k as int].ty)->Some_0;
        let id = first(m) + k;
        assert(m1.objs.len() == id);
        assert(mshape(m1).len() == id);
        assert((e.stack)(mshape(m1), z, al) == Some(slot(at, id)));
        lemma_slot_room(m, m1, at, recs, id, z, al);
        let bs = init_bytes(args0(m, recs, mode), k, z);
        assert(bs.len() == z) by { lemma_enc(mode as nat, 8, None); lemma_enc(recs, 8, obj_pv(recs, m.allocs@.len()).prov); }
        assert(m2.objs =~= m1.objs.push(local0(m, b, at, recs, mode, k as int)));
        assert(Seq::new(n, |j: int| first(m) + j as nat) =~= Seq::new(k, |j: int| first(m) + j as nat).push(id));
        assert forall|q: int| 0 <= q < m2.objs.len() && (#[trigger] m2.objs[q]).live implies
            if q == m.allocs@.len() { m2.objs[q].addr == recs && m2.objs[q].size == 4096 && m2.objs[q].align == 8 }
            else { m2.objs[q].addr == slot(at, q as nat) && fits_slot(at, q as nat, m2.objs[q].size, m2.objs[q].align) } by {
            if q < id { assert(m2.objs[q] == m1.objs[q]); }
        }
    }
}

/// The arguments are values of their types.
proof fn lemma_args(m: MirCrate, i: nat, b: Body, recs: nat, mode: u64)
    requires takes_two(m, i, b), recs + 4096 <= BASE,
    ensures param_bytes(m, b, vs0(m, b, recs, mode), 2) == Ok::<Seq<Seq<AB>>, Er>(args0(m, recs, mode)),
{
    reveal_with_fuel(param_bytes, 3);
    lemma_cap();
    let (vs, p) = (vs0(m, b, recs, mode), obj_pv(recs, m.allocs@.len()));
    lemma_enc_pv(p);
    lemma_enc(mode as nat, 8, None);
    assert(part(enc_pv(p), 0, 8) =~= enc_pv(p));
    assert(tnorm(m, vs[0].ty, vs[0].bs) == Ok::<Seq<AB>, Er>(vs[0].bs));
    assert(tnorm(m, vs[1].ty, vs[1].bs) == Ok::<Seq<AB>, Er>(vs[1].bs));
    assert(seq![].push(vs[0].bs).push(vs[1].bs) =~= args0(m, recs, mode));
}

#[verifier::spinoff_prover]
pub proof fn lemma_enter(m: MirCrate, i: nat, b: Body, fx: Fx, e: EEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64)
    requires takes_two(m, i, b), at_ok(m, b, at), fx_at(m, fx, at), follows(fx, e, ch0(m, b, at), seq![]), recs + 4096 <= BASE,
    ensures ({
        let n = b.locals@.len();
        enter(m, e, main_mem(m, e, recs), i, b, vs0(m, b, recs, mode), None, None) == Ok::<(Mem, EFr), Er>((mem0(m, b, e, at, recs, mode, n),
            EFr { inst: i, bb: 0, locs: Seq::new(n, |j: int| first(m) + j as nat), muts: muts_of(m, b, vs0(m, b, recs, mode)), dest: None, next: None }))
    }),
{
    hide(new_locals);
    hide(param_bytes);
    hide(muts_of);
    hide(mem0);
    hide(at_ok);
    hide(main_mem);
    lemma_args(m, i, b, recs, mode);
    lemma_locals(m, i, b, fx, e, at, recs, mode, b.locals@.len());
}

/// **The run of `rt_start` is one from `cfg0`**, in every environment that places its first objects so.
pub proof fn lemma_begin(m: MirCrate, i: nat, b: Body, fx: Fx, e: EEnv, d: EEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64, n: nat)
    requires
        takes_two(m, i, b), at_ok(m, b, at), fx_at(m, fx, at), follows(fx, e, ch0(m, b, at), seq![]), d.glob == fx.glob, d.func == fx.func,
        recs > 0, recs % 8 == 0, recs + 4096 <= BASE,
    ensures
        mem_apart(main_mem(m, e, recs)),
        main_out(m, i, e, recs, mode, n) == run(m, e, cfg0(m, i, b, d, at, recs, mode), n),
{
    hide(enter);
    hide(run);
    hide(at_ok);
    hide(main_mem);
    hide(mem_apart);
    lemma_same_globals(m, e, d, recs);
    lemma_main_apart(m, e, b, at, recs);
    lemma_enter(m, i, b, fx, e, at, recs, mode);
    assert(mem0(m, b, e, at, recs, mode, b.locals@.len()) == mem0(m, b, d, at, recs, mode, b.locals@.len()));
}

/// **The first memory is laid out** as `ef_frame` has it from there on: the globals and the records first, then the locals of `rt_start`.
pub proof fn thm_first_laid(m: MirCrate, i: nat, b: Body, fx: Fx, e: EEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64, l: Lie)
    requires
        takes_two(m, i, b), at_ok(m, b, at), fx_at(m, fx, at), e.glob == fx.glob, 0 < recs, recs + 4096 <= BASE, forall|k: nat| (#[trigger] (l.block)(k)) is None,
    ensures ({ let c = cfg0(m, i, b, e, at, recs, mode); laid(c.mem, l, first(m), locs_of(c.stk)) }),
{
    hide(muts_of);
    hide(main_mem);
    let (c, n) = (cfg0(m, i, b, e, at, recs, mode), b.locals@.len());
    let (g, all) = (main_mem(m, e, recs), Seq::new(n, |j: int| first(m) + j as nat));
    lemma_main_placed(m, e, b, at, recs);
    assert(g.objs.len() == first(m)) by { reveal(main_mem); }
    reveal_with_fuel(locs_of, 2);
    assert(c.stk.drop_last() =~= seq![]);
    assert(locs_of(c.stk) =~= all);
    assert(crate::ef_frame::once(all)) by { reveal(crate::ef_frame::once); }
    assert(forall|k: nat| !#[trigger] is_block(c.mem, l, k));
    assert forall|k: nat| k < c.mem.objs.len() && (#[trigger] c.mem.objs[k as int]).live implies
        if k < first(m) { in_slot(c.mem.objs[k as int], k) || c.mem.objs[k as int].addr + c.mem.objs[k as int].size <= BASE } else { exists|j: int| #[trigger] is_local(c.mem, first(m), all, k, j) } by {
        if k < first(m) { assert(c.mem.objs[k as int] == g.objs[k as int]); } else {
            let j = k - first(m);
            assert(c.mem.objs[k as int] == local0(m, b, at, recs, mode, j));
            assert(szal(m, b.locals@[j].ty) matches Some((n, al)) && fits_slot(at, first(m) + j as nat, n, al));
            assert(is_local(c.mem, first(m), all, k, j));
        }
    }
    assert(firm(c.mem)) by {
        reveal(firm);
        assert forall|k: int| 0 <= k < c.mem.objs.len() implies hale(#[trigger] c.mem.objs[k]) by {
            if k < first(m) { assert(c.mem.objs[k] == g.objs[k] && !(g.objs[k].kind is Stack)) by { reveal(main_mem); } if k != m.allocs@.len() && g.objs[k].live { lemma_slot_end(k as nat); } } else { assert(c.mem.objs[k] == local0(m, b, at, recs, mode, k - first(m))); lemma_slot_end(k as nat); }
        }
    }
}

proof fn lemma_seat(at: spec_fn(nat) -> nat, k: nat, n: nat, al: nat)
    requires at(k) < 4096, small(n, al), at(k) % al == 0,
    ensures fits_slot(at, k, n, al),
{
    let (c, d) = (4096int / al as int, at(k) as int / al as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(4096, al as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(at(k) as int, al as int);
    let v = 0x2000_0000_0000int + k * 0x100;
    assert(slot(at, k) == 4096 * v + at(k)) by (nonlinear_arith)
        requires slot(at, k) == 0x200_0000_0000_0000 + k * 0x10_0000 + at(k), v == 0x2000_0000_0000int + k * 0x100;
    assert(slot(at, k) == (c * v + d) * al) by (nonlinear_arith) requires slot(at, k) == 4096 * v + at(k), 4096 == al * c, at(k) == al * d;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(c * v + d, al as int);
}

pub proof fn lemma_seats(m: MirCrate, t: Boot, i: nat, at: spec_fn(nat) -> nat)
    requires begin_ok(m, t, i), seats(m, m.insts@[i as int].body->Some_0, at),
    ensures at_ok(m, m.insts@[i as int].body->Some_0, at),
{
    let b = m.insts@[i as int].body->Some_0;
    assert forall|k: nat| k < m.allocs@.len() implies (#[trigger] glob_sz(m, k) matches Some((n, al)) ==> fits_slot(at, k, n, al)) by {
        if let Some((n, al)) = glob_sz(m, k) { lemma_seat(at, k, n, al); }
    }
    assert forall|j: int| 0 <= j < b.locals@.len() implies (szal(m, (#[trigger] b.locals@[j]).ty) matches Some((n, al)) && fits_slot(at, first(m) + j as nat, n, al)) by {
        let (n, al) = szal(m, b.locals@[j].ty)->Some_0;
        lemma_seat(at, first(m) + j as nat, n, al);
    }
}

/// The globals and the records are apart.
#[verifier::spinoff_prover]
pub proof fn lemma_first_lone(m: MirCrate, e: EEnv, b: Body, at: spec_fn(nat) -> nat, recs: nat, mode: u64)
    requires at_ok(m, b, at), forall|k: nat| k < m.allocs@.len() ==> #[trigger] (e.glob)(k) == slot(at, k), recs + 4096 <= BASE,
    ensures crate::ef_one::lone_below(mem0(m, b, e, at, recs, mode, b.locals@.len()), first(m)),
{
    reveal(crate::ef_one::lone_below);
    let (g, mem, n) = (main_mem(m, e, recs), mem0(m, b, e, at, recs, mode, b.locals@.len()), m.allocs@.len());
    lemma_main_placed(m, e, b, at, recs);
    assert(g.objs.len() == first(m));
    assert forall|i: int, j: int| 0 <= i < first(m) && 0 <= j < first(m) && i != j implies #[trigger] crate::ef_one::apart_at(mem, i, j) by {
        assert(mem.objs[i] == g.objs[i] && mem.objs[j] == g.objs[j]);
        if g.objs[i].live && g.objs[j].live && i != n && j != n { lemma_slots(at, i as nat, j as nat, g.objs[i].size, g.objs[j].size); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_starts_at(m: MirCrate, img: Image, t: Boot, i: nat, stk: nat, x: Start, fx: Fx, kn: Known, at: spec_fn(nat) -> nat)
    requires
        begin_ok(m, t, i), at_main(img, t, stk, x), seats(m, m.insts@[i as int].body->Some_0, at), fx_at(m, fx, at), honest_fx(fx),
    ensures starts_at(side(m, fx, kn, img, t, x), img, t, i, x, first_pt(m, fx, t, i, x, at)),
{
    hide(loaded);
    hide(cfg0);
    hide(main_out);
    let (w, p0) = (side(m, fx, kn, img, t, x), first_pt(m, fx, t, i, x, at));
    let (b, recs) = (m.insts@[i as int].body->Some_0, (x.base + t.recs) as nat);
    lemma_seats(m, t, i, at);
    assert(p0.c.io.len() == 0) by { reveal(cfg0); }
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) implies mem_apart(main_mem(w.m, e, recs)) by {
        lemma_begin(m, i, b, fx, e, env_fx(fx), at, recs, x.s.gpr[6], 0);
    }
    assert forall|e: EEnv, n: nat| follows(w.fx, e, p0.ch, seq![]) implies #[trigger] main_out(w.m, i, e, recs, x.s.gpr[6], n) == run(w.m, e, p0.c, n) by {
        lemma_begin(m, i, b, fx, e, env_fx(fx), at, recs, x.s.gpr[6], n);
    }
}

/// **The simulation begins**: pieces from the first pair on are a simulation.
pub proof fn theorem_begin(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat)
    requires begin_ok(m, t, i), stepped(img, m, t, i, stk),
    ensures simulated(img, m, t, i, stk),
{
    hide(at_main);
    hide(starts_at);
    hide(seats);
    hide(begin_ok);
    assert forall|x: Start| #[trigger] at_main(img, t, stk, x) implies
        exists|w: Side, inv: spec_fn(Pt) -> bool, p0: Pt| #[trigger] simulates(w, inv, p0, img, t, i, x) && w.m == m by {
        let (fx, kn, inv, at) = choose|fx: Fx, kn: Known, inv: spec_fn(Pt) -> bool, at: spec_fn(nat) -> nat| #[trigger] steps(m, img, t, i, x, fx, kn, inv, at);
        lemma_starts_at(m, img, t, i, stk, x, fx, kn, at);
        assert(simulates(side(m, fx, kn, img, t, x), inv, first_pt(m, fx, t, i, x, at), img, t, i, x));
    }
}

// ---- the check ----

fn x_small(n: usize, al: u64) -> (r: bool)
    ensures r == small(n as nat, al as nat),
{
    n <= 0x8_0000 && al > 0 && 4096 % al == 0
}

/// **The check that `insts[i]` can begin.**
pub fn check_begin(c: &Cx, t: &Boot, i: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> begin_ok(*c.m, *t, i as nat),
{
    let m = c.m;
    if i >= m.insts.len() || t.recs == 0 || t.recs >= 0x4000_0000_0000 { return false; }
    let r = &m.insts[i];
    if !matches!(r.kind, InstanceKind::Item | InstanceKind::Shim) { return false; }
    let b = match &r.body { Some(b) => b, None => return false };
    if b.arg_count != 2 || b.locals.len() < 3 || b.spread_arg.is_some() || m.allocs.len() > 0x800_0000 || b.locals.len() > 0x7ff_ffff { return false; }
    if !matches!(x_rigid(c, b.locals[1].ty), Some(RigidTy::RawPtr(_, _))) || !matches!(x_szal(c, b.locals[1].ty), Some((8, 8))) { return false; }
    if !matches!(x_prim(c, b.locals[2].ty), Some(CTy::U64)) || !matches!(x_szal(c, b.locals[2].ty), Some((8, 8))) { return false; }
    let mut k: usize = 0;
    while k < m.allocs.len()
        invariant m == c.m, k <= m.allocs@.len(), forall|q: nat| q < k ==> (#[trigger] glob_sz(*m, q) matches Some((n, al)) ==> small(n, al)),
        decreases m.allocs.len() - k,
    {
        if let GlobalAlloc::Memory(a) = &m.allocs[k].alloc { if !x_small(a.bytes.len(), a.align) { return false; } }
        k += 1;
    }
    let mut j: usize = 0;
    while j < b.locals.len()
        invariant m == c.m, cx_ok(*c), j <= b.locals@.len(), forall|q: int| 0 <= q < j ==> (szal(*m, (#[trigger] b.locals@[q]).ty) matches Some((n, al)) && small(n, al)),
        decreases b.locals.len() - j,
    {
        match x_szal(c, b.locals[j].ty) { Some((n, al)) => if !x_small(n, al) { return false; }, None => return false }
        j += 1;
    }
    true
}

} // verus!
