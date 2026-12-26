//! **The globals at the start** (docs/x86/calls.md §2.1, E0): the image holds the constants of the MIR, so the relation on memory, `ef_frame::rel`, holds between the
//! memory `rt_start`'s body begins with and the machine's. `KTab` names the places: for a global that the code reads, each address the file has it at; for a
//! function that a global points to, its address. The table is not trusted: `check_known` compares every byte, and every pointer inside a global, with the file.
//!
//! The file must be one for fixed addresses and without relocations, and the globals of the table read-only. The one writable object a run begins with is
//! the allocator's records.
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
use crate::ef_begin::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{laid, locs_of, rel};
#[cfg(verus_keep_ghost)]
use crate::ef_go::{goal, Went};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::twins;
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::{down_by, page_at};
#[cfg(verus_keep_ghost)]
use crate::ef_tame::{good_from, lemma_tame_from, main_shuns, main_tame, met, or_bad, theorem_tame};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, *};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{file_byte, loaded, rel_byte, seg_hit, stays_w};
use crate::rt_boot::Boot;
#[cfg(verus_keep_ghost)]
use crate::rt_boot::{recs_zero, zero_at, RECS};
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::lemma_wrap_id;
use crate::whole::*;
use ctmir::mir::*;
#[allow(unused_imports)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{lemma_enc, lemma_enc_pv};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::init_bytes;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
use ctmir::sem_eff_xb::*;
use ctmir::sem_eff_xe::x_glob_mem;
use ctmir::sem_eff_xm::*;
use ctmir::sem_eff_xt::Cx;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
#[cfg(verus_keep_ghost)]
use ctmir::eval_run::st_ok;
use vstd::prelude::*;

verus! {

/// Global `k` is at `a`, for `(k, a)` of `copy`; the function `i` is at `a`, for `(i, a)` of `code`.
pub struct KTab { pub copy: Vec<(usize, u64)>, pub code: Vec<(InstanceDef, u64)> }

pub open spec fn known_of(t: KTab, recs: u64) -> Known {
    Known {
        recs,
        copy: ISet::new(|p: (nat, nat)| exists|j: int| 0 <= j < t.copy@.len() && (#[trigger] t.copy@[j]).0 == p.0 && t.copy@[j].1 == p.1),
        code: ISet::new(|p: (InstanceDef, nat)| exists|j: int| 0 <= j < t.code@.len() && (#[trigger] t.code@[j]).0 == p.0 && t.code@[j].1 == p.1),
    }
}

/// At the start the machine has the records, and no local: an argument is in a register.
pub open spec fn lie0(m: MirCrate, recs: nat) -> Lie {
    Lie { at: |k: nat| if k == m.allocs@.len() { Some(recs) } else { None }, block: |k: nat| None, heap: false }
}

/// Where the MIR side has the globals: what the check was run with.
pub open spec fn fx0(x: XEnv) -> Fx { Fx { glob: ev(x).glob, func: ev(x).func, cmp: ev(x).cmp } }

/// Where in its stretch each global starts: where the environment puts it.
pub open spec fn seat0(m: MirCrate, x: XEnv) -> spec_fn(nat) -> nat {
    |k: nat| if k < m.allocs@.len() && k < x.globs@.len() { (x.globs@[k as int] - (BASE + k * SLOT)) as nat } else { 0 }
}

/// The locals too, when `rt_start` is entered with `rsp`: local `j` where a page has the place `ps[j]` bytes below, which the machine may give it later (`ef_state::lies`).
pub open spec fn seat_at(m: MirCrate, x: XEnv, i: nat, ps: Seq<u64>, rsp: u64) -> spec_fn(nat) -> nat {
    let b = m.insts@[i as int].body->Some_0;
    |k: nat| if k < first(m) { seat0(m, x)(k) } else if k - first(m) < ps.len() && k - first(m) < b.locals@.len() { page_at(rsp, loc_al(m, b, k - first(m)), ps[k - first(m)]) } else { 0 }
}

pub open spec fn loc_al(m: MirCrate, b: Body, j: int) -> nat { match szal(m, b.locals@[j].ty) { Some((_, al)) => al, None => 0 } }

/// The same `n` bytes are at `a` and at `b` in the file.
pub open spec fn same_rom(img: Image, a: u64, b: u64, n: nat) -> bool { forall|s: MState, i: int| #[trigger] loaded(img, 0, s) && 0 <= i < n ==> #[trigger] s.mem[wrap(a + i)] == s.mem[wrap(b + i)] }

/// All copies of a global have the same bytes, those too that MIR has nothing in: `ef_seg::twins`.
pub open spec fn copies_same(img: Image, gm: Mem, cs: Seq<(usize, u64)>, n: int) -> bool {
    forall|j: int, h: int| 0 <= j < n && 0 <= h < n && (#[trigger] cs[j]).0 == (#[trigger] cs[h]).0 ==> same_rom(img, cs[j].1, cs[h].1, gm.objs[cs[j].0 as int].size)
}

/// However the image is loaded, `o` is at `a`, for good.
pub open spec fn in_rom(img: Image, kn: Known, mem: Mem, o: Obj, a: u64) -> bool {
    forall|s: MState, l: Lie| #[trigger] loaded(img, 0, s) ==> #[trigger] obj_rep(kn, mem, l, o, a as nat, s) && forall|i: int| 0 <= i < o.size ==> !s.wr.contains(#[trigger] wrap(a + i))
}

/// Global `k` begins in the first 4096 addresses of its stretch, aligned.
pub open spec fn seated_at(m: MirCrate, x: XEnv, k: nat) -> bool {
    BASE + k * SLOT <= x.globs@[k as int] < BASE + k * SLOT + 4096 && (glob_sz(m, k) matches Some((_, al)) ==> al > 0 && seat0(m, x)(k) % al == 0)
}

/// **What the check of the table establishes.**
pub open spec fn known_ok(img: Image, m: MirCrate, x: XEnv, t: KTab, recs: u64) -> bool {
    let gm = glob_mem(m, ev(x));
    &&& img.fixed && x.globs@.len() == m.allocs@.len() && forall|k: nat| k < m.allocs@.len() ==> #[trigger] seated_at(m, x, k)
    &&& forall|j: int| 0 <= j < t.copy@.len() ==> {
        let (k, a) = #[trigger] t.copy@[j];
        k < m.allocs@.len() && frozen(gm, k as nat) && gm.objs[k as int].live && in_rom(img, known_of(t, recs), gm, gm.objs[k as int], a)
    }
    &&& copies_same(img, gm, t.copy@, t.copy@.len() as int)
}

// ---- the first pair ----

/// The place in a page is as aligned as the address, up to a page.
proof fn lemma_in_page(a: nat, al: nat)
    requires al > 0, 4096nat % al == 0, a % al == 0,
    ensures (a % 4096) % al == 0,
{
    let k = 4096nat / al;
    assert(4096 == al * k) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(4096, al as int); }
    assert(k > 0) by (nonlinear_arith) requires 4096 == al * k;
    vstd::arithmetic::div_mod::lemma_mod_mod(a as int, al as int, k as int);
}

pub proof fn lemma_seat0(m: MirCrate, t: Boot, i: nat, x: XEnv, ps: Seq<u64>, rsp: u64)
    requires begin_ok(m, t, i), x.globs@.len() == m.allocs@.len(), forall|k: nat| k < m.allocs@.len() ==> #[trigger] seated_at(m, x, k),
    ensures seats(m, m.insts@[i as int].body->Some_0, seat_at(m, x, i, ps, rsp)), fx_at(m, fx0(x), seat_at(m, x, i, ps, rsp)), honest_fx(fx0(x)),
{
    let (b, at) = (m.insts@[i as int].body->Some_0, seat_at(m, x, i, ps, rsp));
    assert forall|k: nat| #[trigger] at(k) < 4096 by { if k < m.allocs@.len() { assert(seated_at(m, x, k)); } }
    assert forall|k: nat| k < m.allocs@.len() implies (#[trigger] glob_sz(m, k) matches Some((_, al)) ==> al > 0 && at(k) % al == 0) by { assert(seated_at(m, x, k)); }
    assert forall|j: int| 0 <= j < b.locals@.len() implies (szal(m, (#[trigger] b.locals@[j]).ty) matches Some((_, al)) ==> al > 0 && at(first(m) + j as nat) % al == 0) by {
        let (k, al) = (first(m) + j as nat, loc_al(m, b, j));
        assert(szal(m, b.locals@[j].ty) is Some && al > 0 && 4096nat % al == 0);
        assert(k >= first(m) && k - first(m) == j);
        assert(at(k) == if j < ps.len() { page_at(rsp, al, ps[j]) } else { 0 });
        if j < ps.len() && ps[j] > 0 && down_by(rsp, ps[j]) as nat % al == 0 { lemma_in_page(down_by(rsp, ps[j]) as nat, al); } else if j < ps.len() { assert(page_at(rsp, al, ps[j]) == 0); }
        vstd::arithmetic::div_mod::lemma_small_mod(0, al);
    }
    assert forall|k: nat| k < m.allocs@.len() implies #[trigger] (fx0(x).glob)(k) == slot(at, k) by { assert(seated_at(m, x, k)); }
}

/// The memory at the start: the globals, the records, the locals.
pub proof fn lemma_mem0(m: MirCrate, b: Body, x: XEnv, at: spec_fn(nat) -> nat, recs: nat, mode: u64)
    requires b.locals@.len() >= 3, szal(m, b.locals@[1].ty) == Some((8nat, 8nat)), szal(m, b.locals@[2].ty) == Some((8nat, 8nat)),
    ensures ({
        let (mem, gm) = (mem0(m, b, env_fx(fx0(x)), at, recs, mode, b.locals@.len()), glob_mem(m, ev(x)));
        let n = m.allocs@.len();
        &&& forall|k: int| 0 <= k < n ==> #[trigger] mem.objs[k] == gm.objs[k]
        &&& mem.objs.len() == n + 1 + b.locals@.len() && mem.maps.len() == 0 && whole_objs(mem)
        &&& mem.objs[n as int] == (Obj { addr: recs, size: 4096, align: 8, live: true, kind: OKind::Global, wr: true, bytes: Seq::new(4096, |_i: int| AB::By(0, None)) })
    }),
{
    let (e, d) = (env_fx(fx0(x)), ev(x));
    let (mem, g) = (mem0(m, b, e, at, recs, mode, b.locals@.len()), main_mem(m, e, recs));
    let n = m.allocs@.len();
    lemma_same_globals(m, e, d, recs);
    let h = main_mem(m, d, recs);
    assert(g == h);
    assert forall|k: int| 0 <= k < n implies #[trigger] mem.objs[k] == glob_mem(m, d).objs[k] by { assert(mem.objs[k] == h.objs[k]); }
    lemma_enc(mode as nat, 8, None);
    lemma_enc(recs, 8, obj_pv(recs, n).prov);
    assert forall|k: int| 0 <= k < mem.objs.len() implies (#[trigger] mem.objs[k]).bytes.len() == mem.objs[k].size by {
        if k < n { assert(mem.objs[k] == glob_obj(m, d, k as nat)); } else if k > n { assert(mem.objs[k] == local0(m, b, at, recs, mode, k - n - 1)); }
    }
}

/// What a pointer in a global stands for does not depend on the objects made after the globals.
proof fn lemma_ptr_same(kn: Known, m1: Mem, m2: Mem, l: Lie, p: PV, x: nat)
    requires m1.objs.len() <= m2.objs.len(), forall|k: int| 0 <= k < m1.objs.len() ==> #[trigger] m2.objs[k] == m1.objs[k], ptr_rep(kn, m1, l, p, x),
    ensures ptr_rep(kn, m2, l, p, x),
{
    if let Some(Prov::Obj { id, .. }) = p.prov { assert(m2.objs[id as int] == m1.objs[id as int]); }
}

proof fn lemma_obj_same(kn: Known, m1: Mem, m2: Mem, l: Lie, o: Obj, a: nat, s: MState)
    requires m1.objs.len() <= m2.objs.len(), forall|k: int| 0 <= k < m1.objs.len() ==> #[trigger] m2.objs[k] == m1.objs[k], obj_rep(kn, m1, l, o, a, s),
    ensures obj_rep(kn, m2, l, o, a, s),
{
    let rd = mem_rd(s.mem, a as int);
    assert forall|i: int| 0 <= i < o.bytes.len() implies #[trigger] byte_rep(kn, m2, l, o.bytes, o.addr, i, rd) by {
        assert(byte_rep(kn, m1, l, o.bytes, o.addr, i, rd));
        if let AB::By(_, Some(_)) = o.bytes[i] { if let Some(p) = word_at(o.bytes, o.addr, i) { lemma_ptr_same(kn, m1, m2, l, p, rd_le(rd, word_of(o.addr, i), 8)); } }
    }
}

/// The records.
proof fn lemma_recs(kn: Known, mem: Mem, l: Lie, o: Obj, recs: u64, s: MState)
    requires
        o == (Obj { addr: recs as nat, size: 4096, align: 8, live: true, kind: OKind::Global, wr: true, bytes: Seq::new(4096, |_i: int| AB::By(0, None)) }),
        recs_zero(s, recs as int), 0 < recs < 0x4000_0000_0000, recs % 8 == 0,
    ensures obj_rep(kn, mem, l, o, recs as nat, s), writable(s, recs, 4096),
{
    assert forall|k: int| 0 <= k < 4096 implies s.mem.dom().contains(#[trigger] wrap(recs + k)) && s.wr.contains(wrap(recs + k)) && s.mem[wrap(recs + k)] == 0 by {
        lemma_wrap_id((recs + k) as u64);
        assert(zero_at(s, (recs + k) as u64));
    }
    assert forall|x: u64| recs <= x < recs + 4096 implies #[trigger] full(s.mem.dom(), x) by {
        assert forall|y: u64| recs <= y < recs + 4096 implies #[trigger] s.mem.dom().contains(y) by { assert(zero_at(s, y)); }
        lemma_full_in(s.mem.dom(), recs, (recs + 4096) as u64, x);
    }
    let rd = mem_rd(s.mem, recs as int);
    assert forall|i: int| 0 <= i < 4096 implies #[trigger] byte_rep(kn, mem, l, o.bytes, o.addr, i, rd) by { assert(s.mem[wrap(recs + i)] == 0); }
}

/// **The machine's memory is the MIR's at the start**, as every piece is to find it and leave it.
#[verifier::spinoff_prover]
pub proof fn thm_first_rel(img: Image, m: MirCrate, c: XEnv, k: KTab, t: Boot, i: nat, stk: nat, ps: Seq<u64>, x: Start)
    requires begin_ok(m, t, i), known_ok(img, m, c, k, t.recs), at_main(img, t, stk, x),
    ensures ({
        let p = first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4]));
        rel(known_of(k, t.recs), p.c.mem, lie0(m, t.recs as nat), x.s, first(m), locs_of(p.c.stk)) && twins(known_of(k, t.recs), p.c.mem, x.s.mem)
    }),
{
    hide(loaded);
    let (b, at, fx, e) = (m.insts@[i as int].body->Some_0, seat_at(m, c, i, ps, x.s.gpr[4]), fx0(c), env_fx(fx0(c)));
    let (kn, l, recs) = (known_of(k, t.recs), lie0(m, t.recs as nat), t.recs as nat);
    assert(x.base == 0) by { reveal(loaded); }
    let (mem, gm, n) = (mem0(m, b, e, at, recs, x.s.gpr[6], b.locals@.len()), glob_mem(m, ev(c)), m.allocs@.len());
    lemma_seat0(m, t, i, c, ps, x.s.gpr[4]);
    lemma_seats(m, t, i, at);
    thm_first_laid(m, i, b, fx, e, at, recs, x.s.gpr[6], l);
    lemma_mem0(m, b, c, at, recs, x.s.gpr[6]);
    assert(twins(kn, mem, x.s.mem)) by {
        assert forall|j: nat, a: nat, d: nat, i: int| #![trigger kn.copy.contains((j, a)), kn.copy.contains((j, d)), wrap(a + i)]
            kn.copy.contains((j, a)) && kn.copy.contains((j, d)) && j < mem.objs.len() && 0 <= i < mem.objs[j as int].size implies x.s.mem[wrap(a + i)] == x.s.mem[wrap(d + i)] by {
            let q = choose|q: int| 0 <= q < k.copy@.len() && (#[trigger] k.copy@[q]).0 == j && k.copy@[q].1 == a;
            let h = choose|h: int| 0 <= h < k.copy@.len() && (#[trigger] k.copy@[h]).0 == j && k.copy@[h].1 == d;
            assert(same_rom(img, k.copy@[q].1, k.copy@[h].1, gm.objs[j as int].size));
            assert(mem.objs[j as int] == gm.objs[j as int]);
        }
    }
    lemma_recs(kn, mem, l, mem.objs[n as int], t.recs, x.s);
    assert forall|j: nat, a: nat| #[trigger] kn.copy.contains((j, a)) implies frozen(mem, j) && mem.objs[j as int].live && obj_rep(kn, mem, l, mem.objs[j as int], a, x.s)
        && forall|i: int| 0 <= i < mem.objs[j as int].size ==> !x.s.wr.contains(#[trigger] wrap(a + i)) by {
        let q = choose|q: int| 0 <= q < k.copy@.len() && (#[trigger] k.copy@[q]).0 == j && k.copy@[q].1 == a;
        let _ = k.copy@[q];
        assert(mem.objs[j as int] == gm.objs[j as int]);
        assert(obj_rep(kn, gm, l, gm.objs[j as int], a, x.s));
        lemma_obj_same(kn, gm, mem, l, gm.objs[j as int], a, x.s);
    }
    assert(mem_rep(kn, mem, l, x.s));
}

/// The relation `inv` that the pieces keep takes the run up from the start: it holds of every pair at the entry whose memories are related, and from each of
/// its pairs the runs go on to another, or end, or come to one that nothing is said of (`ef_tame`).
pub open spec fn taken_up(img: Image, m: MirCrate, c: XEnv, k: KTab, t: Boot, i: nat, stk: nat, ps: Seq<u64>, inv: spec_fn(Side, Pt) -> bool, bad: spec_fn(Cfg) -> bool) -> bool {
    forall|x: Start| #[trigger] at_main(img, t, stk, x) ==> {
        let (w, p) = (side(m, fx0(c), known_of(k, t.recs), img, t, x), first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4])));
        &&& forall|q: Pt| #[trigger] inv(w, q) ==> goal(w, or_bad(w, |q: Pt| inv(w, q), bad), q, Went { mir: false, mach: false })
        &&& rel(known_of(k, t.recs), p.c.mem, lie0(m, t.recs as nat), x.s, first(m), locs_of(p.c.stk)) && twins(known_of(k, t.recs), p.c.mem, x.s.mem) ==> inv(w, p)
    }
}

/// The run from the first pair is tame.
proof fn lemma_tame_first(img: Image, m: MirCrate, c: XEnv, k: KTab, t: Boot, i: nat, stk: nat, ps: Seq<u64>, x: Start, bad: spec_fn(Cfg) -> bool)
    requires begin_ok(m, t, i), known_ok(img, m, c, k, t.recs), at_main(img, t, stk, x), main_tame(m, i), main_shuns(m, i, bad),
    ensures ({ let p = first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4])); p.c.io.len() == 0 && good_from(side(m, fx0(c), known_of(k, t.recs), img, t, x), p, bad) }),
{
    let (b, fx, at) = (m.insts@[i as int].body->Some_0, fx0(c), seat_at(m, c, i, ps, x.s.gpr[4]));
    assert(x.base == 0) by { reveal(loaded); }
    lemma_seat0(m, t, i, c, ps, x.s.gpr[4]);
    lemma_seats(m, t, i, at);
    lemma_tame_from(side(m, fx, known_of(k, t.recs), img, t, x), m, i, b, at, t.recs as nat, x.s.gpr[6], first_pt(m, fx, t, i, x, at), bad);
}

/// The same from one entry.
#[verifier::spinoff_prover]
proof fn lemma_taken_at(img: Image, m: MirCrate, c: XEnv, k: KTab, t: Boot, i: nat, stk: nat, ps: Seq<u64>, x: Start, inv: spec_fn(Pt) -> bool, bad: spec_fn(Cfg) -> bool)
    requires
        begin_ok(m, t, i), known_ok(img, m, c, k, t.recs), at_main(img, t, stk, x), main_tame(m, i), main_shuns(m, i, bad), inv(first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4]))),
        forall|q: Pt| #[trigger] inv(q) ==> goal(side(m, fx0(c), known_of(k, t.recs), img, t, x), or_bad(side(m, fx0(c), known_of(k, t.recs), img, t, x), inv, bad), q, Went { mir: false, mach: false }),
    ensures ({
        let (w, p) = (side(m, fx0(c), known_of(k, t.recs), img, t, x), first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4])));
        steps(m, img, t, i, x, fx0(c), known_of(k, t.recs), met(w, inv, p), seat_at(m, c, i, ps, x.s.gpr[4]))
    }),
{
    hide(at_main);
    hide(begin_ok);
    hide(first_pt);
    hide(seats);
    hide(fx_at);
    hide(honest_fx);
    lemma_seat0(m, t, i, c, ps, x.s.gpr[4]);
    lemma_tame_first(img, m, c, k, t, i, stk, ps, x, bad);
    theorem_tame(side(m, fx0(c), known_of(k, t.recs), img, t, x), inv, first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4])), bad);
}

/// So all that `ef_begin::stepped` asks is such a relation, and that MIR's run is tame.
#[verifier::spinoff_prover]
proof fn lemma_taken_up(img: Image, m: MirCrate, c: XEnv, k: KTab, t: Boot, i: nat, stk: nat, ps: Seq<u64>, inv: spec_fn(Side, Pt) -> bool, bad: spec_fn(Cfg) -> bool)
    requires begin_ok(m, t, i), known_ok(img, m, c, k, t.recs), taken_up(img, m, c, k, t, i, stk, ps, inv, bad), main_tame(m, i), main_shuns(m, i, bad),
    ensures stepped(img, m, t, i, stk),
{
    hide(rel);
    hide(steps);
    assert forall|x: Start| #[trigger] at_main(img, t, stk, x) implies
        exists|fx: Fx, kn: Known, inv: spec_fn(Pt) -> bool, at: spec_fn(nat) -> nat| #[trigger] steps(m, img, t, i, x, fx, kn, inv, at) by {
        thm_first_rel(img, m, c, k, t, i, stk, ps, x);
        let (w, p) = (side(m, fx0(c), known_of(k, t.recs), img, t, x), first_pt(m, fx0(c), t, i, x, seat_at(m, c, i, ps, x.s.gpr[4])));
        lemma_taken_at(img, m, c, k, t, i, stk, ps, x, |q: Pt| inv(w, q), bad);
        assert(steps(m, img, t, i, x, fx0(c), known_of(k, t.recs), met(w, |q: Pt| inv(w, q), p), seat_at(m, c, i, ps, x.s.gpr[4])));
    }
}

// ---- the check ----

/// The file has the byte `v` at `a`, which nothing may write.
pub open spec fn rom(img: Image, a: u64, v: u8) -> bool {
    exists|k: int| 0 <= k < img.segs@.len() && !img.segs@[k].w && #[trigger] seg_hit(img.segs@[k], 0, a as int) && file_byte(img.segs@[k], 0, a as int) == v
}

fn rom_x(img: &Image, a: u64) -> (r: Option<u8>)
    ensures r matches Some(v) ==> rom(*img, a, v),
{
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if !g.w && g.vaddr <= a && a - g.vaddr < g.memsz {
            let o = a - g.vaddr;
            let v = if o < g.data.len() as u64 { g.data[o as usize] } else { 0 };
            proof { assert(seg_hit(img.segs@[k as int], 0, a as int)); }
            return Some(v);
        }
        k += 1;
    }
    None
}

proof fn lemma_rom(img: Image, a: u64, v: u8, s: MState)
    requires rom(img, a, v), loaded(img, 0, s), img.rels@.len() == 0,
    ensures s.mem.dom().contains(a), !s.wr.contains(a), s.mem[a] == v,
{
    let k = choose|k: int| 0 <= k < img.segs@.len() && !img.segs@[k].w && #[trigger] seg_hit(img.segs@[k], 0, a as int) && file_byte(img.segs@[k], 0, a as int) == v;
    assert(!stays_w(img, 0, img.segs@[k], a as int));
}

/// The words that `[a, a + n)` meets are read-only bytes of the file.
pub open spec fn rom_words(img: Image, a: u64, n: nat) -> bool { forall|x: u64, s: MState| #![trigger loaded(img, 0, s), full(s.mem.dom(), x)] a <= x < a + n && loaded(img, 0, s) ==> full(s.mem.dom(), x) }

pub open spec fn in_file(img: Image, z: u64) -> bool { exists|v: u8| #[trigger] rom(img, z, v) }

fn rom_words_x(img: &Image, a: u64, n: u64) -> (r: bool)
    requires img.rels@.len() == 0, a + n <= 0xffff_ffff_ffff_0000,
    ensures r ==> rom_words(*img, a, n as nat),
{
    // no bytes are anywhere
    if n == 0 { return true; }
    let (lo, hi) = (a - a % 8, a + n + 7 - (a + n + 7) % 8);
    let mut y = lo;
    while y < hi
        invariant img.rels@.len() == 0, lo <= y <= hi, hi <= 0xffff_ffff_ffff_0007, forall|z: u64| lo <= z < y ==> #[trigger] in_file(*img, z),
        decreases hi - y,
    {
        match rom_x(img, y) { Some(v) => { proof { assert(rom(*img, y, v)); assert(in_file(*img, y)); } }, None => return false }
        y += 1;
    }
    proof {
        assert forall|x: u64, s: MState| #![trigger loaded(*img, 0, s), full(s.mem.dom(), x)] a <= x < a + n && loaded(*img, 0, s) implies full(s.mem.dom(), x) by {
            assert forall|z: u64| lo <= z < hi implies #[trigger] s.mem.dom().contains(z) by { assert(in_file(*img, z)); let v = choose|v: u8| #[trigger] rom(*img, z, v); lemma_rom(*img, z, v, s); }
            lemma_full_in(s.mem.dom(), lo, hi, x);
        }
    }
    true
}

/// `n` bytes from `a + j` as a number.
pub open spec fn rom_le(img: Image, a: u64, j: int, n: nat, x: u64) -> bool { forall|s: MState| #[trigger] loaded(img, 0, s) ==> rd_le(mem_rd(s.mem, a as int), j, n) == x }

fn word_x(img: &Image, a: u64, j: usize) -> (r: Option<u64>)
    requires img.rels@.len() == 0,
    ensures r matches Some(x) ==> rom_le(*img, a, j as int, 8, x),
{
    if j as u64 > 0xffff_ffff || a > 0x7fff_ffff_ffff_ffff { return None; }
    let mut k: usize = 8;
    let mut x: u64 = 0;
    while k > 0
        invariant k <= 8, img.rels@.len() == 0, j <= 0xffff_ffff, a <= 0x7fff_ffff_ffff_ffff, rom_le(*img, a, j + k, (8 - k) as nat, x),
        decreases k,
    {
        if x > 0xff_ffff_ffff_ffff { return None; }
        let p = a + j as u64 + (k - 1) as u64;
        let v = rom_x(img, p)?;
        let y = v as u64 + 256 * x;
        proof {
            assert forall|s: MState| #[trigger] loaded(*img, 0, s) implies rd_le(mem_rd(s.mem, a as int), j + k - 1, (8 - k + 1) as nat) == y by {
                lemma_rom(*img, p, v, s);
                lemma_wrap_id(p);
                assert(rd_le(mem_rd(s.mem, a as int), j + k, (8 - k) as nat) == x);
            }
        }
        x = y;
        k -= 1;
    }
    Some(x)
}

fn code_x(t: &KTab, i: InstanceDef, x: u64, Ghost(recs): Ghost<u64>) -> (r: bool)
    ensures r ==> known_of(*t, recs).code.contains((i, x as nat)),
{
    let mut j: usize = 0;
    while j < t.code.len()
        decreases t.code@.len() - j,
    {
        if t.code[j].0 == i && t.code[j].1 == x { proof { let _ = t.code@[j as int]; } return true; }
        j += 1;
    }
    false
}

/// `x` is `d` past an address of global `k`.
fn copy_x(t: &KTab, k: usize, x: u64, d: u64, Ghost(recs): Ghost<u64>) -> (r: bool)
    ensures r ==> exists|a: nat| #[trigger] known_of(*t, recs).copy.contains((k as nat, a)) && x == wrap(a + d),
{
    let mut j: usize = 0;
    while j < t.copy.len()
        decreases t.copy@.len() - j,
    {
        if t.copy[j].0 == k && t.copy[j].1 as u128 + d as u128 == x as u128 {
            proof { let _ = t.copy@[j as int]; lemma_wrap_id(x); assert(known_of(*t, recs).copy.contains((k as nat, t.copy@[j as int].1 as nat))); }
            return true;
        }
        j += 1;
    }
    false
}

/// The word `x` stands for `p`, a pointer in a global.
#[verifier::spinoff_prover]
fn ptr_x(t: &KTab, mem: &XMem, p: &XPV, x: u64, Ghost(recs): Ghost<u64>) -> (r: bool)
    requires mem_ok(*mem),
    ensures r ==> forall|l: Lie| #[trigger] ptr_rep(known_of(*t, recs), mem.g@, l, vpv(*p), x as nat),
{
    if (x == 0) != (p.addr == 0) { return false; }
    match &p.prov {
        None => x == p.addr,
        Some(XProv::Fun(i)) => code_x(t, *i, x, Ghost(recs)),
        Some(XProv::Obj { id, .. }) => {
            let id = *id as usize;
            if id >= mem.objs.len() { return false; }
            proof { assert(obj_ok(mem.objs@[id as int], mem.g@.objs[id as int], mem.strict, mem.g@.log, id as int)); }
            match &mem.objs[id] {
                Some(o) => {
                    if o.wr || !matches!(o.kind, OKind::Global) || p.addr < o.addr { return false; }
                    copy_x(t, id, x, p.addr - o.addr, Ghost(recs))
                },
                None => false,
            }
        },
    }
}

/// Byte `i` of a global at `a`.
pub open spec fn byte_rom(img: Image, kn: Known, mem: Mem, bs: Seq<AB>, ph: nat, a: u64, i: int) -> bool {
    forall|s: MState, l: Lie| #[trigger] loaded(img, 0, s) ==> s.mem.dom().contains(wrap(a + i)) && !s.wr.contains(wrap(a + i)) && #[trigger] byte_rep(kn, mem, l, bs, ph, i, mem_rd(s.mem, a as int))
}

#[verifier::spinoff_prover]
fn byte_x(img: &Image, t: &KTab, mem: &XMem, bs: &Vec<XB>, ph: u64, a: u64, i: usize, Ghost(recs): Ghost<u64>) -> (r: bool)
    requires mem_ok(*mem), i < bs@.len(), a + bs@.len() <= u64::MAX, img.rels@.len() == 0,
    ensures r ==> byte_rom(*img, known_of(*t, recs), mem.g@, vbs(bs@), ph as nat, a, i as int),
{
    let ghost (kn, gm, vs) = (known_of(*t, recs), mem.g@, vbs(bs@));
    let v = match rom_x(img, a + i as u64) { Some(v) => v, None => return false };
    proof { lemma_wrap_id((a + i) as u64); }
    let r = match &bs[i] {
        XB::Un => true,
        XB::By(x, None) => v == *x,
        XB::By(_, Some(_)) => {
            let d = ((ph as u128 + i as u128) % 8) as usize;
            if d > i { true } else {
                let j = i - d;
                if j > bs.len() || bs.len() - j < 8 { true } else {
                    match x_dec_pv(bs, j) {
                        None => true,
                        Some(p) => if p.prov.is_none() { true } else {
                            match word_x(img, a, j) {
                                None => false,
                                Some(x) => {
                                    let r = ptr_x(t, mem, &p, x, Ghost(recs));
                                    proof {
                                        if r {
                                            assert forall|s: MState, l: Lie| #[trigger] loaded(*img, 0, s) implies #[trigger] byte_rep(kn, gm, l, vs, ph as nat, i as int, mem_rd(s.mem, a as int)) by {
                                                assert(rd_le(mem_rd(s.mem, a as int), j as int, 8) == x);
                                                assert(ptr_rep(kn, gm, l, vpv(p), x as nat));
                                            }
                                        }
                                    }
                                    r
                                },
                            }
                        },
                    }
                }
            }
        },
    };
    proof {
        if r {
            assert forall|s: MState, l: Lie| #[trigger] loaded(*img, 0, s) implies s.mem.dom().contains(wrap(a + i)) && !s.wr.contains(wrap(a + i))
                && #[trigger] byte_rep(kn, gm, l, vs, ph as nat, i as int, mem_rd(s.mem, a as int)) by { lemma_rom(*img, (a + i) as u64, v, s); }
        }
    }
    r
}

#[verifier::spinoff_prover]
proof fn lemma_in_rom(img: Image, kn: Known, mem: Mem, o: Obj, a: u64)
    requires a > 0, a + o.size <= u64::MAX, o.bytes.len() == o.size, a as nat % 4096 == o.addr % 4096, forall|i: int| 0 <= i < o.size ==> #[trigger] byte_rom(img, kn, mem, o.bytes, o.addr, a, i), rom_words(img, a, o.size),
    ensures in_rom(img, kn, mem, o, a),
{
    hide(loaded);
    hide(byte_rep);
    assert forall|s: MState, l: Lie| #[trigger] loaded(img, 0, s) implies #[trigger] obj_rep(kn, mem, l, o, a as nat, s) && forall|i: int| 0 <= i < o.size ==> !s.wr.contains(#[trigger] wrap(a + i)) by {
        assert forall|i: int| 0 <= i < o.bytes.len() implies #[trigger] byte_rep(kn, mem, l, o.bytes, o.addr, i, mem_rd(s.mem, a as int)) by { assert(byte_rom(img, kn, mem, o.bytes, o.addr, a, i)); }
        assert forall|i: int| 0 <= i < o.size implies s.mem.dom().contains(#[trigger] wrap(a + i)) && !s.wr.contains(wrap(a + i)) by {
            assert(byte_rom(img, kn, mem, o.bytes, o.addr, a, i));
            assert(byte_rep(kn, mem, l, o.bytes, o.addr, i, mem_rd(s.mem, a as int)));
        }
        assert forall|x: u64| a <= x < a + o.size implies #[trigger] full(s.mem.dom(), x) by {}
    }
}

/// Global `k` is at `a` in the file.
#[verifier::spinoff_prover]
fn global_x(img: &Image, t: &KTab, mem: &XMem, k: usize, a: u64, Ghost(recs): Ghost<u64>) -> (r: bool)
    requires mem_ok(*mem), img.rels@.len() == 0,
    ensures r ==> k < mem.g@.objs.len() && frozen(mem.g@, k as nat) && mem.g@.objs[k as int].live && in_rom(*img, known_of(*t, recs), mem.g@, mem.g@.objs[k as int], a),
{
    if k >= mem.objs.len() { return false; }
    proof { assert(obj_ok(mem.objs@[k as int], mem.g@.objs[k as int], mem.strict, mem.g@.log, k as int)); }
    let o = match &mem.objs[k] { Some(o) => o, None => return false };
    if o.wr || !matches!(o.kind, OKind::Global) || a == 0 || a % 4096 != o.addr % 4096 || a > 0x7fff_ffff_ffff_ffff || o.bytes.len() > 0xffff_ffff { return false; }
    if !rom_words_x(img, a, o.bytes.len() as u64) { return false; }
    let mut i: usize = 0;
    while i < o.bytes.len()
        invariant
            mem_ok(*mem), img.rels@.len() == 0, rom_words(*img, a, o.bytes@.len()), i <= o.bytes@.len(), a + o.bytes@.len() <= u64::MAX,
            forall|q: int| 0 <= q < i ==> #[trigger] byte_rom(*img, known_of(*t, recs), mem.g@, vbs(o.bytes@), o.addr as nat, a, q),
        decreases o.bytes@.len() - i,
    {
        if !byte_x(img, t, mem, &o.bytes, o.addr, a, i, Ghost(recs)) { return false; }
        i += 1;
    }
    proof { lemma_in_rom(*img, known_of(*t, recs), mem.g@, mem.g@.objs[k as int], a); }
    true
}

/// The `n` bytes at `a` are those at `b`.
fn same_rom_x(img: &Image, a: u64, b: u64, n: u64) -> (r: bool)
    requires img.rels@.len() == 0, a + n <= u64::MAX, b + n <= u64::MAX,
    ensures r ==> same_rom(*img, a, b, n as nat),
{
    let mut i: u64 = 0;
    while i < n
        invariant i <= n, img.rels@.len() == 0, a + n <= u64::MAX, b + n <= u64::MAX, same_rom(*img, a, b, i as nat),
        decreases n - i,
    {
        let (x, y) = match (rom_x(img, a + i), rom_x(img, b + i)) { (Some(x), Some(y)) => (x, y), _ => return false };
        if x != y { return false; }
        proof {
            assert forall|s: MState, q: int| #[trigger] loaded(*img, 0, s) && 0 <= q < i + 1 implies #[trigger] s.mem[wrap(a + q)] == s.mem[wrap(b + q)] by {
                if q == i { lemma_rom(*img, (a + i) as u64, x, s); lemma_rom(*img, (b + i) as u64, y, s); lemma_wrap_id((a + i) as u64); lemma_wrap_id((b + i) as u64); }
            }
        }
        i += 1;
    }
    true
}

/// Entry `j` has the bytes of those before it for the same global.
fn copy_same_x(img: &Image, cs: &Vec<(usize, u64)>, j: usize, n: u64, Ghost(gm): Ghost<Mem>) -> (r: bool)
    requires img.rels@.len() == 0, j < cs@.len(), copies_same(*img, gm, cs@, j as int), gm.objs[cs@[j as int].0 as int].size == n, n <= 0xffff_ffff,
    ensures r ==> copies_same(*img, gm, cs@, j + 1),
{
    let (k, a) = cs[j];
    let mut h: usize = 0;
    while h < j && cs[h].0 != k
        invariant h <= j < cs@.len(), forall|q: int| 0 <= q < h ==> (#[trigger] cs@[q]).0 != k,
        decreases j - h,
    {
        h += 1;
    }
    if h < j {
        let d = cs[h].1;
        if a > 0x7fff_ffff_ffff_ffff || d > 0x7fff_ffff_ffff_ffff || !same_rom_x(img, a, d, n) { return false; }
        proof {
            assert forall|p: int, q: int| 0 <= p < j + 1 && 0 <= q < j + 1 && (#[trigger] cs@[p]).0 == (#[trigger] cs@[q]).0 implies same_rom(*img, cs@[p].1, cs@[q].1, gm.objs[cs@[p].0 as int].size) by {
                if cs@[p].0 == k {
                    if p < j { assert(same_rom(*img, cs@[p].1, cs@[h as int].1, n as nat)); }
                    if q < j { assert(same_rom(*img, cs@[h as int].1, cs@[q].1, n as nat)); }
                    assert forall|s: MState, i: int| #[trigger] loaded(*img, 0, s) && 0 <= i < n implies #[trigger] s.mem[wrap(cs@[p].1 + i)] == s.mem[wrap(cs@[q].1 + i)] by {
                        assert(s.mem[wrap(a + i)] == s.mem[wrap(d + i)]);
                        if p < j { assert(s.mem[wrap(cs@[p].1 + i)] == s.mem[wrap(d + i)]); }
                        if q < j { assert(s.mem[wrap(d + i)] == s.mem[wrap(cs@[q].1 + i)]); }
                    }
                }
            }
        }
    } else {
        assert forall|p: int, q: int| 0 <= p < j + 1 && 0 <= q < j + 1 && (#[trigger] cs@[p]).0 == (#[trigger] cs@[q]).0 implies same_rom(*img, cs@[p].1, cs@[q].1, gm.objs[cs@[p].0 as int].size) by {}
    }
    true
}

/// The environment has global `k` in its stretch, aligned.
fn seated_x(c: &Cx, k: usize) -> (r: bool)
    requires k < c.m.allocs@.len(), k < c.env.globs@.len() <= 0x800_0000, c.env.globs@.len() == c.m.allocs@.len(),
    ensures r ==> seated_at(*c.m, c.env, k as nat),
{
    let lo = 0x200_0000_0000_0000u64 + k as u64 * 0x10_0000;
    let g = c.env.globs[k];
    if g < lo || g - lo >= 4096 { return false; }
    match &c.m.allocs[k].alloc { GlobalAlloc::Memory(a) => a.align > 0 && (g - lo) % a.align == 0, _ => true }
}

/// What the table proved right gives: `rt_start` goes in step with its code once a relation of the pieces takes up the run where it begins.
pub open spec fn known_right(img: Image, m: MirCrate, c: XEnv, k: KTab, t: Boot) -> bool {
    forall|i: nat, stk: nat, ps: Seq<u64>, inv: spec_fn(Side, Pt) -> bool, bad: spec_fn(Cfg) -> bool| begin_ok(m, t, i) && main_tame(m, i) && main_shuns(m, i, bad) && #[trigger] taken_up(img, m, c, k, t, i, stk, ps, inv, bad) ==> stepped(img, m, t, i, stk)
}

/// **The check of the table**, in the environment of `c`, which has every global in its stretch.
pub fn check_known(img: &Image, c: &Cx, t: &Boot, k: &KTab) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> known_ok(*img, *c.m, c.env, *k, t.recs) && known_right(*img, *c.m, c.env, *k, *t),
{
    if !img.fixed || img.rels.len() != 0 || c.m.allocs.len() > 0x800_0000 || c.env.globs.len() != c.m.allocs.len() { return false; }
    let mut j: usize = 0;
    while j < c.m.allocs.len()
        invariant c.env.globs@.len() == c.m.allocs@.len() <= 0x800_0000, j <= c.m.allocs@.len(), forall|q: nat| q < j ==> #[trigger] seated_at(*c.m, c.env, q),
        decreases c.m.allocs@.len() - j,
    {
        if !seated_x(c, j) { return false; }
        j += 1;
    }
    let mem = match x_glob_mem(c) { Some(x) => x, None => return false };
    let ghost gm = glob_mem(*c.m, ev(c.env));
    let mut j: usize = 0;
    while j < k.copy.len()
        invariant
            mem_ok(mem), mem.g@ == gm, img.rels@.len() == 0, j <= k.copy@.len(), gm.objs.len() == c.m.allocs@.len(),
            forall|q: int| 0 <= q < j ==> {
                let (n, a) = #[trigger] k.copy@[q];
                n < c.m.allocs@.len() && frozen(gm, n as nat) && gm.objs[n as int].live && in_rom(*img, known_of(*k, t.recs), gm, gm.objs[n as int], a)
            },
            copies_same(*img, gm, k.copy@, j as int),
        decreases k.copy@.len() - j,
    {
        let (n, a) = k.copy[j];
        if !global_x(img, k, &mem, n, a, Ghost(t.recs)) { return false; }
        proof { assert(obj_ok(mem.objs@[n as int], mem.g@.objs[n as int], mem.strict, mem.g@.log, n as int)); }
        let z = match &mem.objs[n] { Some(o) => o.bytes.len(), None => return false };
        if z > 0xffff_ffff || !copy_same_x(img, &k.copy, j, z as u64, Ghost(gm)) { return false; }
        j += 1;
    }
    proof {
        assert forall|i: nat, stk: nat, ps: Seq<u64>, inv: spec_fn(Side, Pt) -> bool, bad: spec_fn(Cfg) -> bool| begin_ok(*c.m, *t, i) && main_tame(*c.m, i) && main_shuns(*c.m, i, bad) && #[trigger] taken_up(*img, *c.m, c.env, *k, *t, i, stk, ps, inv, bad) implies stepped(*img, *c.m, *t, i, stk) by {
            lemma_taken_up(*img, *c.m, c.env, *k, *t, i, stk, ps, inv, bad);
        }
    }
    true
}

} // verus!
