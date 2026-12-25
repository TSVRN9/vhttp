//! The symbolic states of `tv` (docs/x86/design.md §8): what a MIR frame, a machine state, a MIR event and a leak look
//! like over the terms of one arena, and what each means under a valuation. The MIR side is an equality (`sframe` gives
//! the frame), the machine side a relation (`msim`): registers, flags, and the stack bytes the function has written.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::{Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap, writable};
pub use crate::tv_mem::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::mk_frame;
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::cv;
use ctmir::interp_val::CVal;
use vstd::prelude::*;

verus! {

// ---- MIR values ----

/// A MIR value: an int or `bool` whose bit pattern is a term, a constant, an aggregate, a snapshot, or the valuation's
/// `vals[k]` (a value nothing is known of). `Arr`: an array or slice of `n` ints of `w` bytes (1, 2, 4 or 8), read at `p` from
/// the memory at the last cut; `p` and `n` are terms. `Upd(v, i, x)`: `v` with the int `x` at index `i`. `Sel(c, v, w)`: `v` if the term `c`
/// is not 0, else `w`. `Wide(l, h)`: the `u128` with these halves.
pub enum SV { Int(usize), C(CVal), Tup(Vec<SV>), Adt(usize, Vec<SV>), Shr(Box<SV>), Free(usize), Arr { p: usize, n: usize, w: u8 },
    Upd(Box<SV>, usize, usize), Sel(usize, Box<SV>, Box<SV>), Wide(usize, usize) }

/// Element `i` of an `Arr` at `p`.
pub open spec fn elem(q: Rho, p: u64, w: u8, i: int) -> Val { Val::Int(le_bytes(q.mem, wrap(p + i * w), w as nat) as u128) }

pub open spec fn sval(ns: Seq<Node>, q: Rho, v: SV) -> Val
    decreases v,
{
    match v {
        SV::Int(i) => Val::Int(val(ns, q, i) as u128),
        SV::C(c) => cv(c),
        SV::Tup(vs) => Val::Tup(Seq::new(vs@.len(), |i: int| if 0 <= i < vs@.len() { sval(ns, q, vs@[i]) } else { Val::Unit })),
        SV::Adt(k, vs) => Val::Adt(k as nat, Seq::new(vs@.len(), |i: int| if 0 <= i < vs@.len() { sval(ns, q, vs@[i]) } else { Val::Unit })),
        SV::Shr(b) => Val::Shr(Box::new(sval(ns, q, *b))),
        SV::Free(k) => q.vals[k as int],
        SV::Arr { p, n, w } => Val::Arr(Seq::new(val(ns, q, n) as nat, |i: int| elem(q, val(ns, q, p), w, i))),
        SV::Upd(b, i, x) => match sval(ns, q, *b) {
            Val::Arr(vs) => Val::Arr(vs.update(val(ns, q, i) as int, Val::Int(val(ns, q, x) as u128))),
            v => v,
        },
        SV::Wide(l, h) => Val::Int(crate::tv_wide::wide(val(ns, q, l), val(ns, q, h))),
        SV::Sel(c, x, y) => if val(ns, q, c) != 0 { sval(ns, q, *x) } else { sval(ns, q, *y) },
    }
}

pub open spec fn svals(ns: Seq<Node>, q: Rho, vs: Seq<SV>) -> Seq<Val> { Seq::new(vs.len(), |i: int| sval(ns, q, vs[i])) }

/// An aggregate's value is its constructor over `svals` of its parts.
pub proof fn lemma_sval_agg(ns: Seq<Node>, q: Rho, v: SV)
    ensures
        v matches SV::Tup(vs) ==> sval(ns, q, v) == Val::Tup(svals(ns, q, vs@)),
        v matches SV::Adt(k, vs) ==> sval(ns, q, v) == Val::Adt(k as nat, svals(ns, q, vs@)),
{
    match v {
        SV::Tup(vs) => assert(sval(ns, q, v)->Tup_0 =~= svals(ns, q, vs@)),
        SV::Adt(_, vs) => assert(sval(ns, q, v)->Adt_1 =~= svals(ns, q, vs@)),
        _ => {},
    }
}

/// Every term of `v` is in the arena.
pub open spec fn sv_in(ns: Seq<Node>, v: SV) -> bool
    decreases v,
{
    match v {
        SV::Int(i) => i < ns.len(),
        SV::Tup(vs) => forall|i: int| 0 <= i < vs@.len() ==> sv_in(ns, #[trigger] vs@[i]),
        SV::Adt(_, vs) => forall|i: int| 0 <= i < vs@.len() ==> sv_in(ns, #[trigger] vs@[i]),
        SV::Wide(l, h) => l < ns.len() && h < ns.len(),
        SV::Shr(b) => sv_in(ns, *b),
        SV::C(_) | SV::Free(_) => true,
        SV::Arr { p, n, .. } => p < ns.len() && n < ns.len(),
        SV::Upd(b, i, x) => sv_in(ns, *b) && i < ns.len() && x < ns.len(),
        SV::Sel(c, x, y) => c < ns.len() && sv_in(ns, *x) && sv_in(ns, *y),
    }
}

pub open spec fn svs_in(ns: Seq<Node>, vs: Seq<SV>) -> bool { forall|i: int| 0 <= i < vs.len() ==> sv_in(ns, #[trigger] vs[i]) }

pub proof fn lemma_sval_ext(a: Arena, b: Arena, q: Rho, v: SV)
    requires ext(a, b), sv_in(a.ns@, v),
    ensures sval(b.ns@, q, v) == sval(a.ns@, q, v), sv_in(b.ns@, v),
    decreases v,
{
    lemma_sval_agg(a.ns@, q, v);
    lemma_sval_agg(b.ns@, q, v);
    match v {
        SV::Int(i) => lemma_ext_val(a, b, q, i),
        SV::Tup(vs) => {
            assert forall|i: int| 0 <= i < vs@.len() implies sval(b.ns@, q, vs@[i]) == sval(a.ns@, q, vs@[i]) && sv_in(b.ns@, #[trigger] vs@[i]) by {
                assert(sv_in(a.ns@, vs@[i]));
                lemma_sval_ext(a, b, q, vs@[i]);
            }
            assert(svals(b.ns@, q, vs@) =~= svals(a.ns@, q, vs@));
        },
        SV::Adt(_, vs) => {
            assert forall|i: int| 0 <= i < vs@.len() implies sval(b.ns@, q, vs@[i]) == sval(a.ns@, q, vs@[i]) && sv_in(b.ns@, #[trigger] vs@[i]) by {
                assert(sv_in(a.ns@, vs@[i]));
                lemma_sval_ext(a, b, q, vs@[i]);
            }
            assert(svals(b.ns@, q, vs@) =~= svals(a.ns@, q, vs@));
        },
        SV::Shr(x) => lemma_sval_ext(a, b, q, *x),
        SV::Arr { p, n, .. } => { lemma_ext_val(a, b, q, p); lemma_ext_val(a, b, q, n); },
        SV::Wide(l, h) => { lemma_ext_val(a, b, q, l); lemma_ext_val(a, b, q, h); },
        SV::Upd(x, i, t) => { lemma_sval_ext(a, b, q, *x); lemma_ext_val(a, b, q, i); lemma_ext_val(a, b, q, t); },
        SV::Sel(c, x, y) => { lemma_ext_val(a, b, q, c); lemma_sval_ext(a, b, q, *x); lemma_sval_ext(a, b, q, *y); },
        _ => {},
    }
}

pub struct SF { pub locals: Vec<SV>, pub slots: Vec<SV> }

pub open spec fn sframe(ns: Seq<Node>, q: Rho, f: SF) -> Frame { mk_frame(svals(ns, q, f.locals@), svals(ns, q, f.slots@)) }

pub open spec fn sf_in(ns: Seq<Node>, f: SF) -> bool { svs_in(ns, f.locals@) && svs_in(ns, f.slots@) }

pub proof fn lemma_sframe_ext(a: Arena, b: Arena, f: SF)
    requires ext(a, b), sf_in(a.ns@, f),
    ensures sf_in(b.ns@, f), forall|q: Rho| #[trigger] sframe(b.ns@, q, f) == sframe(a.ns@, q, f),
{
    assert forall|q: Rho| #[trigger] sframe(b.ns@, q, f) == sframe(a.ns@, q, f) by {
        assert forall|i: int| 0 <= i < f.locals@.len() implies sval(b.ns@, q, f.locals@[i]) == sval(a.ns@, q, #[trigger] f.locals@[i]) by { lemma_sval_ext(a, b, q, f.locals@[i]); }
        assert forall|i: int| 0 <= i < f.slots@.len() implies sval(b.ns@, q, f.slots@[i]) == sval(a.ns@, q, #[trigger] f.slots@[i]) by { lemma_sval_ext(a, b, q, f.slots@[i]); }
        assert(svals(b.ns@, q, f.locals@) =~= svals(a.ns@, q, f.locals@));
        assert(svals(b.ns@, q, f.slots@) =~= svals(a.ns@, q, f.slots@));
    }
    let q = rho0();
    assert forall|i: int| 0 <= i < f.locals@.len() implies sv_in(b.ns@, #[trigger] f.locals@[i]) by { lemma_sval_ext(a, b, q, f.locals@[i]); }
    assert forall|i: int| 0 <= i < f.slots@.len() implies sv_in(b.ns@, #[trigger] f.slots@[i]) by { lemma_sval_ext(a, b, q, f.slots@[i]); }
}

// ---- MIR events ----

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EK { Cond, Idx, Shamt, Div, Range, Declass }

/// `Cond(a)`, `Idx(a)`, `Shamt(a)`, `DivOps(a, b)`, `Range(a, b)` or `Declass` of the int `a`.
#[derive(Clone, Copy)]
pub struct SE { pub k: EK, pub a: usize, pub b: usize }

pub open spec fn sev(ns: Seq<Node>, q: Rho, e: SE) -> Event {
    let (x, y) = (val(ns, q, e.a) as u128, val(ns, q, e.b) as u128);
    match e.k { EK::Cond => Event::Cond(x), EK::Idx => Event::Idx(x), EK::Shamt => Event::Shamt(x), EK::Div => Event::DivOps(x, y), EK::Range => Event::Range(x, y),
        EK::Declass => Event::Declass(Val::Int(x)) }
}

pub open spec fn sevs(ns: Seq<Node>, q: Rho, es: Seq<SE>) -> Seq<Event> { Seq::new(es.len(), |i: int| sev(ns, q, es[i])) }

pub open spec fn evs_in(ns: Seq<Node>, es: Seq<SE>) -> bool { forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).a < ns.len() && es[i].b < ns.len() }

// ---- the machine ----

/// The valuation's first variables: the load base, the FS base, the return address, `rsp` at entry, then the 16
/// registers at entry and the argument words on the stack. Every arena of a function has them; a cut's own variables follow.
pub const V_BASE: usize = 0;
pub const V_FS: usize = 1;
pub const V_RET: usize = 2;
pub const V_RSP: usize = 3;
pub const V_GPR: usize = 4;
/// The argument words above the return address, as many as there are.
pub const V_ARG: usize = 20;
pub const V_CUT: usize = 28;

/// `q`'s variables are those of the call entered in `s0` at `lay`.
pub open spec fn pinv(q: Rho, lay: Layout, s0: MState) -> bool {
    &&& q.vars.len() >= V_CUT
    &&& q.vars[0] == lay.base && q.vars[1] == lay.fs && q.vars[2] == lay.ret && q.vars[3] == lay.rsp
    &&& forall|i: int| 0 <= i < 16 ==> #[trigger] q.vars[V_GPR + i] == s0.gpr[i]
    &&& forall|k: int| 0 <= k < V_CUT - V_ARG && k < lay.args.len() ==> #[trigger] q.vars[V_ARG + k] == lay.args[k]
}

/// `q` belongs to the call entered in `s0` at `lay`: its memory, that at the last cut, differs from the entry's only where the call may write.
pub open spec fn pin(q: Rho, lay: Layout, s0: MState) -> bool {
    &&& pinv(q, lay, s0)
    &&& rgs_ok(q.gs, lay, s0)
    &&& q.mem.dom() == s0.mem.dom() && same_off(q.gs, q.may, lay, s0, q.mem) && may_ok(q.may, lay, s0)
}

/// The flags, each `None` (nothing known) or the 0/1 term it equals; `lt` is SF != OF.
#[derive(Clone, Copy)]
pub struct SFl { pub cf: Option<usize>, pub zf: Option<usize>, pub sf: Option<usize>, pub of: Option<usize>, pub lt: Option<usize> }

pub open spec fn fl1(ns: Seq<Node>, q: Rho, t: Option<usize>, b: Option<bool>) -> bool {
    t matches Some(i) ==> i < ns.len() && b is Some && val(ns, q, i) == b2u(b->Some_0)
}

pub open spec fn fl_ok(ns: Seq<Node>, q: Rho, t: SFl, f: Flags) -> bool {
    &&& fl1(ns, q, t.cf, f.cf) && fl1(ns, q, t.zf, f.zf) && fl1(ns, q, t.sf, f.sf) && fl1(ns, q, t.of, f.of)
    &&& t.lt matches Some(i) ==> i < ns.len() && f.sf is Some && f.of is Some && val(ns, q, i) == b2u(f.sf != f.of)
}

/// The `n` stack bytes at `rsp0 - off` hold `t` (`n` is 1, 2, 4 or 8, `n <= off`).
#[derive(Clone, Copy)]
pub struct Slot { pub off: u64, pub n: u8, pub t: usize }

/// The `n` bytes at `rsp0 - off`, in the call's stack, are an object that others may reach (`Rho::may`): no slot meets them, they are read and written as memory.
#[derive(Clone, Copy)]
pub struct Hole { pub off: u64, pub n: u64 }

/// `[rsp0 - off, rsp0 - off + n)` meets no hole.
pub open spec fn off_holes(hs: Seq<Hole>, off: u64, n: u8) -> bool {
    forall|j: int| 0 <= j < hs.len() ==> off - n >= (#[trigger] hs[j]).off || hs[j].off - hs[j].n >= off
}

pub open spec fn in_hole(hs: Seq<Hole>, lay: Layout, b: u64) -> bool { exists|j: int| 0 <= j < hs.len() && lay.rsp - (#[trigger] hs[j]).off <= b < lay.rsp - hs[j].off + hs[j].n }

/// What of the call's stack others may reach is in a hole.
pub open spec fn holes_ok(hs: Seq<Hole>, may: ISet<(u64, bool)>, lay: Layout) -> bool { forall|b: u64| own(lay, b) && #[trigger] may.contains((b, false)) ==> in_hole(hs, lay, b) }

pub open spec fn n_ok(n: u8) -> bool { n == 1 || n == 2 || n == 4 || n == 8 }

/// An XMM register: its low and high eight bytes as terms, or nothing known.
pub type Xm = Option<(usize, usize)>;

/// A machine state: the registers, the flags, the slots written, the image offset of the next instruction, the writes outside the call's
/// stack since the last cut (oldest first), and the XMM registers, by number (one past the end of `x` is not known). `hs`: the
/// objects on the stack that others may reach, the same until the next cut.
pub struct MS { pub g: Vec<usize>, pub fl: SFl, pub stk: Vec<Slot>, pub pc: u64, pub log: Vec<Wr>, pub x: Vec<Xm>, pub hs: Vec<Hole> }

pub open spec fn xm_in(ns: Seq<Node>, x: Xm) -> bool { x matches Some((l, h)) ==> l < ns.len() && h < ns.len() }

pub open spec fn xm_ok(ns: Seq<Node>, q: Rho, x: Xm, v: u128) -> bool { x matches Some((l, h)) ==> v == val(ns, q, l) + 0x1_0000_0000_0000_0000 * val(ns, q, h) }

/// The XMM registers `xs` that are known hold their terms.
pub open spec fn xms_ok(ns: Seq<Node>, q: Rho, xs: Seq<Xm>, s: MState) -> bool { forall|i: int| 0 <= i < xs.len() ==> xm_ok(ns, q, #[trigger] xs[i], s.xmm[i]) }

/// Slot `k` lies in the callee's `stk` bytes.
pub open spec fn slot_in(ns: Seq<Node>, stk: u64, k: Slot) -> bool { n_ok(k.n) && k.n <= k.off <= stk && k.t < ns.len() }

pub open spec fn ms_in(ns: Seq<Node>, stk: u64, m: MS) -> bool {
    &&& m.g@.len() == 16
    &&& forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < ns.len()
    &&& forall|i: int| 0 <= i < m.stk@.len() ==> slot_in(ns, stk, #[trigger] m.stk@[i]) && off_holes(m.hs@, m.stk@[i].off, m.stk@[i].n)
    &&& log_in(ns, m.log@)
    &&& m.x@.len() <= 16 && forall|i: int| 0 <= i < m.x@.len() ==> xm_in(ns, #[trigger] m.x@[i])
}

/// The call's own stack bytes.
pub open spec fn own(lay: Layout, a: u64) -> bool { lay.rsp - lay.stk <= a < lay.rsp }

/// What of the stack and the memory never changes from the entry state `s0` on. The bytes off the stack are `mem_now`'s.
pub open spec fn mem_rel(lay: Layout, s0: MState, s: MState) -> bool {
    &&& lay.stk <= lay.rsp && lay.rsp + 8 <= u64::MAX && lay.rsp % 16 == 8
    &&& writable(s0, (lay.rsp - lay.stk) as u64, lay.stk as nat)
    &&& forall|a: u64| lay.rsp - lay.stk <= a < lay.rsp + 8 ==> #[trigger] s0.mem.dom().contains(a)
    &&& lay.ret == le_bytes(s0.mem, lay.rsp, 8)
    &&& s.mem.dom() == s0.mem.dom() && s.wr == s0.wr
}

/// **The machine relation** at every point but the instruction pointer, which `at_pc` gives: `s`, reached from the entry
/// `s0`, is what `m` says under `q`.
pub open spec fn mrel(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, s: MState) -> bool {
    &&& pin(q, lay, s0)
    &&& state_ok(s) && !s.df
    &&& mem_rel(lay, s0, s) && mem_now(ns, q, lay, s0, m.log@, s) && xms_ok(ns, q, m.x@, s) && holes_ok(m.hs@, q.may, lay)
    &&& forall|i: int| 0 <= i < 16 ==> s.gpr[i] == val(ns, q, #[trigger] m.g@[i])
    &&& fl_ok(ns, q, m.fl, s.flags)
    &&& forall|i: int| 0 <= i < m.stk@.len() ==> le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat) == val(ns, q, m.stk@[i].t)
}

pub open spec fn at_pc(lay: Layout, pc: u64, s: MState) -> bool { s.rip == wrap(lay.base + pc) }

pub open spec fn msim(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, s: MState) -> bool { mrel(ns, q, lay, s0, m, s) && at_pc(lay, m.pc, s) }

// ---- leaks ----

/// `Pc` holds an image offset; the other operands are terms.
pub enum SL { Pc(u64), Rd(usize, u8), Wr(usize, u8), Vt(Vec<usize>) }

pub open spec fn sl_val(ns: Seq<Node>, q: Rho, l: SL) -> Leak {
    match l {
        SL::Pc(o) => Leak::Pc(wrap(q.vars[0] + o)),
        SL::Rd(a, n) => Leak::Rd(val(ns, q, a), n as nat),
        SL::Wr(a, n) => Leak::Wr(val(ns, q, a), n as nat),
        SL::Vt(xs) => Leak::Vt(Seq::new(xs@.len(), |i: int| val(ns, q, xs@[i]))),
    }
}

pub open spec fn sl_vals(ns: Seq<Node>, q: Rho, ls: Seq<SL>) -> Seq<Leak> { Seq::new(ls.len(), |i: int| sl_val(ns, q, ls[i])) }

pub open spec fn sl_in(ns: Seq<Node>, l: SL) -> bool {
    match l {
        SL::Pc(_) => true,
        SL::Rd(a, _) | SL::Wr(a, _) => a < ns.len(),
        SL::Vt(xs) => forall|i: int| 0 <= i < xs@.len() ==> #[trigger] xs@[i] < ns.len(),
    }
}

pub open spec fn sls_in(ns: Seq<Node>, ls: Seq<SL>) -> bool { forall|i: int| 0 <= i < ls.len() ==> sl_in(ns, #[trigger] ls[i]) }

} // verus!
