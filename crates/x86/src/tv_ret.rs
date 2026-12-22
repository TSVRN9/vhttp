//! Where the machine's result is and that it is the MIR result (docs/x86/design.md §8.3): the bytes of rax and rdx are
//! compared with the symbolic MIR value along the result's shape (`tv_shape`). Padding and the bytes above the value are
//! not looked at.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_entry_sig::{lemma_rd_shift, lemma_reg_le};
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mode::{mode_of, rm_ok};
use crate::tv_mx::eq_under;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_shape::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::Val;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, lemma_cv};
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// The result's shape and place, and the number of parameters.
pub struct RK { pub sh: Sh, pub at: RM, pub slots: usize }

/// The bytes that hold the result in `s2`.
pub open spec fn ret_rd(at: RM, s2: MState) -> spec_fn(int) -> u8 { value_rd(mode_of(at), s2.gpr[0], s2.gpr[2]) }

/// The result `v` is where `rk` says.
pub open spec fn ret_val(rk: RK, v: Val, lay: Layout, s2: MState) -> bool {
    &&& rm_ok(rk.at) && !(rk.at is Area)
    &&& rk.at is Ignore || holds(rk.sh, v, ret_rd(rk.at, s2), 0)
}

// ---- the bytes of a register ----

proof fn lemma_byte_shift(w: u64, i: nat, k: nat)
    requires i < 8,
    ensures byte_of(w, (i + k) as int) == byte_of((w as nat / pow2(8 * i)) as u64, k as int),
    decreases i,
{
    lemma2_to64();
    if i > 0 {
        let j = (i - 1) as nat;
        lemma_byte_shift(w / 256, j, k);
        lemma_pow2_pos(8 * j);
        lemma_pow2_adds(8, 8 * j);
        assert(8 + 8 * j == 8 * i);
        vstd::arithmetic::div_mod::lemma_div_denominator(w as int, 256, pow2(8 * j) as int);
        assert((w / 256) as nat / pow2(8 * j) == w as nat / pow2(8 * i));
        assert(byte_of(w, (i + k) as int) == byte_of(w / 256, (j + k) as int));
    } else {
        assert(pow2(0) == 1);
        assert(w as nat / 1 == w as nat);
    }
}

/// `n` bytes of a register from byte `i` on.
proof fn lemma_part(f: spec_fn(int) -> u8, w: u64, o: int, i: nat, n: u8)
    requires n_ok(n), i + n <= 8, forall|k: int| 0 <= k < n ==> #[trigger] f(o + k) == byte_of(w, (i + k) as int),
    ensures rd_le(f, o, n as nat) == (w as nat / pow2(8 * i)) % bmod(n),
{
    let v = (w as nat / pow2(8 * i)) as u64;
    lemma_pow2_pos(8 * i);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(w as int, 1, pow2(8 * i) as int);
    let g = reg_rd(n as nat, v, n as nat, 0);
    assert forall|k: int| 0 <= k < n implies f(o + k) == #[trigger] g(0 + k) by { lemma_byte_shift(w, i, k as nat); }
    lemma_rd_shift(f, g, o, 0, n as nat);
    lemma_reg_le(v, n, n as nat, 0);
}

// ---- the bytes as terms ----

/// Where bytes come from: `n` bytes of the register term `w`; or `n0` bytes of `w0`, then `w1` from offset `o1` on
/// (`abi_pass::value_rd`).
pub enum Sr { Reg { n: usize, w: usize }, Regs { n0: usize, w0: usize, o1: usize, w1: usize } }

pub open spec fn sr_in(ns: Seq<Node>, s: Sr) -> bool {
    match s {
        Sr::Reg { n, w } => n <= 8 && w < ns.len(),
        Sr::Regs { n0, w0, o1, w1 } => n0 <= o1 <= 8 && w0 < ns.len() && w1 < ns.len(),
    }
}

pub open spec fn sr_is(ns: Seq<Node>, q: Rho, s: Sr, rd: spec_fn(int) -> u8) -> bool {
    match s {
        Sr::Reg { n, w } => rd == reg_rd(n as nat, val(ns, q, w), n as nat, 0),
        Sr::Regs { n0, w0, o1, w1 } => rd == reg_rd(n0 as nat, val(ns, q, w0), o1 as nat, val(ns, q, w1)),
    }
}

proof fn lemma_sr_ext(a: Arena, b: Arena, s: Sr)
    requires ext(a, b), sr_in(a.ns@, s),
    ensures sr_in(b.ns@, s), forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(b.ns@, q, s, rd) == sr_is(a.ns@, q, s, rd),
{
    lemma_ext(a, b);
}

proof fn lemma_shr(v: u64, i: usize)
    requires i < 8,
    ensures op_val(Op::Shr, v, (8 * i) as u64) == v as nat / pow2(8 * i as nat), i == 0 ==> v == v as nat / pow2(8 * i as nat),
{
    lemma2_to64();
    lemma_pow2_pos(8 * i as nat);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(v as int, 1, pow2(8 * i as nat) as int);
}

/// The `n` bytes at `off`.
#[verifier::spinoff_prover]
fn x_bytes(a: &mut Arena, s: &Sr, off: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), sr_in(old(a).ns@, *s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && n_ok(n) && forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(old(a).ns@, q, *s, rd)
            ==> val(final(a).ns@, q, t) == rd_le(rd, off as int, n as nat),
{
    hide(op_val);
    hide(rd_le);
    if !(n == 1 || n == 2 || n == 4 || n == 8) || off > 16 { return None; }
    let ghost a0 = *a;
    let (w, i) = match s {
        Sr::Reg { n: m, w } => if off + n as usize <= *m { (*w, off) } else { return None },
        Sr::Regs { n0, w0, o1, w1 } => if off + n as usize <= *n0 { (*w0, off) } else if off >= *o1 && off - *o1 + n as usize <= 8 { (*w1, off - *o1) } else { return None },
    };
    let x = if i == 0 { w } else { bin_c(a, Op::Shr, w, 8 * i as u64, 8) };
    let ghost a1 = *a;
    let t = low(a, n, x);
    proof {
        assert forall|q: Rho, rd: spec_fn(int) -> u8| #[trigger] sr_is(a0.ns@, q, *s, rd) implies val(a.ns@, q, t) == rd_le(rd, off as int, n as nat) by {
            let v = val(a0.ns@, q, w);
            if i == 0 { assert(val(a1.ns@, q, x) == v); } else { assert(val(a1.ns@, q, x) == op_val(Op::Shr, v, (8 * i) as u64)); }
            lemma_shr(v, i);
            assert forall|k: int| 0 <= k < n implies #[trigger] rd(off + k) == byte_of(v, i + k) by {}
            lemma_part(rd, v, off as int, i as nat, n);
        }
    }
    Some(t)
}

// ---- the value against the bytes ----

/// Where the facts hold, the bytes of `s` from `o` on hold `v` by the shape `h`.
pub open spec fn hold_ok(ns: Seq<Node>, fs: Seq<Fact>, h: Sh, v: SV, s: Sr, o: int) -> bool {
    forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(ns, q, fs) && #[trigger] sr_is(ns, q, s, rd) ==> #[trigger] holds(h, sval(ns, q, v), rd, o)
}

proof fn lemma_hold_back(a: Arena, b: Arena, fs: Seq<Fact>, h: Sh, v: SV, s: Sr, o: int)
    requires ext(a, b), facts_in(a.ns@, fs), sv_in(a.ns@, v), sr_in(a.ns@, s), hold_ok(b.ns@, fs, h, v, s, o),
    ensures hold_ok(a.ns@, fs, h, v, s, o),
{
    lemma_facts_ext(a, b, fs);
    lemma_sr_ext(a, b, s);
    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a.ns@, q, fs) && #[trigger] sr_is(a.ns@, q, s, rd) implies #[trigger] holds(h, sval(a.ns@, q, v), rd, o) by {
        lemma_sval_ext(a, b, q, v);
        assert(sr_is(b.ns@, q, s, rd));
        assert(holds(h, sval(b.ns@, q, v), rd, o));
    }
}

/// The bytes at the tag are those of the variant.
fn x_tag(a: &mut Arena, facts: &Vec<Fact>, t: &Tg, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(old(a).ns@, q, facts@) && #[trigger] sr_is(old(a).ns@, q, *s, rd) ==> tg_ok(*t, rd, o as int),
{
    let ghost a0 = *a;
    match t {
        Tg::Any => true,
        Tg::Is { off, n, v } => {
            if o > 16 || *off > 16 { return false; }
            let x = match x_bytes(a, s, o + *off, *n) { Some(x) => x, None => return false };
            let ghost a1 = *a;
            let c = konst(a, *v);
            let ghost a2 = *a;
            proof { lemma_facts_ext(a0, a2, facts@); lemma_ext(a1, a2); }
            let r = eq_under(a, facts, x, c);
            proof {
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies tg_ok(*t, rd, o as int) by {
                        assert(facts_ok(a2.ns@, q, facts@));
                        assert(val(a2.ns@, q, x) == val(a1.ns@, q, x));
                        assert(o as int + *off == (o + *off) as int);
                    }
                }
            }
            r
        },
        Tg::Not { off, n, lo, hi } => {
            if o > 16 || *off > 16 { return false; }
            let x = match x_bytes(a, s, o + *off, *n) { Some(x) => x, None => return false };
            let ghost a1 = *a;
            proof { lemma_facts_ext(a0, a1, facts@); }
            let (l, h) = range(a, facts, x);
            let r = h < *lo || l > *hi;
            proof {
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies tg_ok(*t, rd, o as int) by {
                        assert(facts_ok(a1.ns@, q, facts@));
                        assert(l <= val(a1.ns@, q, x) <= h);
                        assert(o as int + *off == (o + *off) as int);
                    }
                }
            }
            r
        },
    }
}

fn x_int(a: &mut Arena, facts: &Vec<Fact>, n: u8, max: u64, v: usize, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), old(a).has(v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> hold_ok(old(a).ns@, facts@, Sh::Int(n, max), SV::Int(v), *s, o as int),
{
    let ghost a0 = *a;
    let x = match x_bytes(a, s, o, n) { Some(x) => x, None => return false };
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); lemma_ext(a0, a1); }
    let r = (range(a, facts, x).1 <= max || range(a, facts, v).1 <= max) && eq_under(a, facts, x, v);
    proof {
        if r {
            assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd)
                implies #[trigger] holds(Sh::Int(n, max), sval(a0.ns@, q, SV::Int(v)), rd, o as int) by {
                assert(facts_ok(a1.ns@, q, facts@));
                assert(val(a1.ns@, q, x) == val(a1.ns@, q, v));
                assert(val(a1.ns@, q, v) == val(a0.ns@, q, v));
                assert(val(a1.ns@, q, x) <= max);
            }
        }
    }
    r
}

/// The fields `fs` of an aggregate hold `vs`.
fn x_flds(a: &mut Arena, facts: &Vec<Fact>, fs: &Vec<(usize, Sh)>, vs: &Vec<SV>, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> fs@.len() == vs@.len() && forall|i: int| 0 <= i < fs@.len() ==> hold_ok(old(a).ns@, facts@, (#[trigger] fs@[i]).1, vs@[i], *s, o + fs@[i].0),
    decreases fs, 0nat,
{
    let ghost a0 = *a;
    if fs.len() != vs.len() || o > 0xffff { return false; }
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(), fs@.len() == vs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), facts_in(a0.ns@, facts@), sr_in(a0.ns@, *s), svs_in(a0.ns@, vs@), o <= 0xffff,
            forall|j: int| 0 <= j < i ==> hold_ok(a0.ns@, facts@, (#[trigger] fs@[j]).1, vs@[j], *s, o + fs@[j].0),
        decreases fs@.len() - i,
    {
        let ghost a1 = *a;
        proof {
            assert(sv_in(a0.ns@, vs@[i as int]));
            lemma_facts_ext(a0, a1, facts@);
            lemma_sr_ext(a0, a1, *s);
            lemma_sval_ext(a0, a1, Rho { vars: seq![], mem: Map::empty(), vals: seq![] }, vs@[i as int]);
        }
        if fs[i].0 > 0xffff { return false; }
        let ok = x_holds(a, facts, &fs[i].1, &vs[i], s, o + fs[i].0);
        proof { lemma_ext_trans(a0, a1, *a); }
        if !ok { return false; }
        proof { lemma_hold_back(a0, a1, facts@, fs@[i as int].1, vs@[i as int], *s, o + fs@[i as int].0); }
        i += 1;
    }
    true
}

/// **The bytes of `s` from `o` on hold `v` by the shape `h`**, wherever the facts hold. A constant is taken as terms first.
pub fn x_holds(a: &mut Arena, facts: &Vec<Fact>, h: &Sh, v: &SV, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> hold_ok(old(a).ns@, facts@, *h, *v, *s, o as int),
    decreases h, 2nat,
{
    if let SV::C(c) = v {
        let ghost a0 = *a;
        let l = match lift(a, c) { Some(l) => l, None => return matches!(h, Sh::Zst) };
        let ghost a1 = *a;
        proof { lemma_facts_ext(a0, a1, facts@); lemma_sr_ext(a0, a1, *s); }
        let r = x_hold1(a, facts, h, &l, s, o);
        proof {
            lemma_ext_trans(a0, a1, *a);
            if r {
                assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies #[trigger] holds(*h, sval(a0.ns@, q, *v), rd, o as int) by {
                    assert(sr_is(a1.ns@, q, *s, rd));
                    assert(sval(a1.ns@, q, l) == cv(*c));
                    assert(holds(*h, sval(a1.ns@, q, l), rd, o as int));
                }
            }
        }
        return r;
    }
    x_hold1(a, facts, h, v, s, o)
}

fn x_hold1(a: &mut Arena, facts: &Vec<Fact>, h: &Sh, v: &SV, s: &Sr, o: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sr_in(old(a).ns@, *s), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> hold_ok(old(a).ns@, facts@, *h, *v, *s, o as int),
    decreases h, 1nat,
{
    let ghost a0 = *a;
    match (h, v) {
        (Sh::Zst, _) => true,
        (Sh::Int(n, max), SV::Int(t)) => x_int(a, facts, *n, *max, *t, s, o),
        (Sh::Tup(fs), SV::Tup(vs)) => {
            let r = x_flds(a, facts, fs, vs, s, o);
            proof {
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies #[trigger] holds(*h, sval(a0.ns@, q, *v), rd, o as int) by {
                        lemma_sval_agg(a0.ns@, q, *v);
                        assert forall|i: int| 0 <= i < fs@.len() implies holds((#[trigger] fs@[i]).1, svals(a0.ns@, q, vs@)[i], rd, o + fs@[i].0) by {
                            assert(hold_ok(a0.ns@, facts@, fs@[i].1, vs@[i], *s, o + fs@[i].0));
                            assert(holds(fs@[i].1, sval(a0.ns@, q, vs@[i]), rd, o + fs@[i].0));
                        }
                    }
                }
            }
            r
        },
        (Sh::Adt(ks), SV::Adt(k, vs)) => {
            if *k >= ks.len() { return false; }
            let vr = &ks[*k];
            if !x_tag(a, facts, &vr.tg, s, o) { return false; }
            let ghost a1 = *a;
            proof {
                lemma_facts_ext(a0, a1, facts@);
                lemma_sr_ext(a0, a1, *s);
                assert forall|i: int| 0 <= i < vs@.len() implies sv_in(a1.ns@, #[trigger] vs@[i]) by {
                    assert(sv_in(a0.ns@, vs@[i]));
                    lemma_sval_ext(a0, a1, Rho { vars: seq![], mem: Map::empty(), vals: seq![] }, vs@[i]);
                }
            }
            let r = x_flds(a, facts, &vr.fs, vs, s, o);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if r {
                    assert forall|q: Rho, rd: spec_fn(int) -> u8| facts_ok(a0.ns@, q, facts@) && #[trigger] sr_is(a0.ns@, q, *s, rd) implies #[trigger] holds(*h, sval(a0.ns@, q, *v), rd, o as int) by {
                        lemma_sval_agg(a0.ns@, q, *v);
                        assert(tg_ok(vr.tg, rd, o as int));
                        assert(facts_ok(a1.ns@, q, facts@) && sr_is(a1.ns@, q, *s, rd));
                        assert forall|i: int| 0 <= i < vr.fs@.len() implies holds((#[trigger] vr.fs@[i]).1, svals(a0.ns@, q, vs@)[i], rd, o + vr.fs@[i].0) by {
                            assert(hold_ok(a1.ns@, facts@, vr.fs@[i].1, vs@[i], *s, o + vr.fs@[i].0));
                            assert(sv_in(a0.ns@, vs@[i]));
                            lemma_sval_ext(a0, a1, q, vs@[i]);
                            assert(holds(vr.fs@[i].1, sval(a1.ns@, q, vs@[i]), rd, o + vr.fs@[i].0));
                        }
                    }
                }
            }
            r
        },
        _ => false,
    }
}

/// `l` is the constant `c` over any extension of `ns`.
pub open spec fn lifted(ns: Seq<Node>, l: SV, c: CVal) -> bool { sv_in(ns, l) && forall|q: Rho| #[trigger] sval(ns, q, l) == cv(c) }

/// A constant of ints, tuples and ADTs as terms.
fn lift(a: &mut Arena, c: &CVal) -> (r: Option<SV>)
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(l) ==> lifted(final(a).ns@, l, *c),
    decreases c,
{
    let ghost a0 = *a;
    match c {
        CVal::Int(n) => {
            if *n > 0xffff_ffff_ffff_ffff { return None; }
            let t = konst(a, *n as u64);
            proof { lemma_cv(*c); }
            Some(SV::Int(t))
        },
        CVal::Unit => Some(SV::C(CVal::Unit)),
        CVal::Tup(vs) => match lifts(a, vs) {
            Some(ls) => {
                let l = SV::Tup(ls);
                proof {
                    lemma_cv(*c);
                    assert forall|q: Rho| #[trigger] sval(a.ns@, q, l) == cv(*c) by { lemma_sval_agg(a.ns@, q, l); assert(svals(a.ns@, q, ls@) =~= cvs(vs@)); }
                }
                Some(l)
            },
            None => None,
        },
        CVal::Adt(k, vs) => match lifts(a, vs) {
            Some(ls) => {
                let l = SV::Adt(*k, ls);
                proof {
                    lemma_cv(*c);
                    assert forall|q: Rho| #[trigger] sval(a.ns@, q, l) == cv(*c) by { lemma_sval_agg(a.ns@, q, l); assert(svals(a.ns@, q, ls@) =~= cvs(vs@)); }
                }
                Some(l)
            },
            None => None,
        },
        _ => None,
    }
}

fn lifts(a: &mut Arena, vs: &Vec<CVal>) -> (r: Option<Vec<SV>>)
    requires old(a).wf(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ls) ==> ls@.len() == vs@.len() && forall|i: int| 0 <= i < vs@.len() ==> lifted(final(a).ns@, #[trigger] ls@[i], vs@[i]),
    decreases vs,
{
    let ghost a0 = *a;
    let mut ls: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    while i < vs.len()
        invariant
            i <= vs@.len(), ls@.len() == i, a0 == *old(a), a.wf(), ext(a0, *a),
            forall|j: int| 0 <= j < i ==> lifted(a.ns@, #[trigger] ls@[j], vs@[j]),
        decreases vs@.len() - i,
    {
        let ghost a1 = *a;
        let l = match lift(a, &vs[i]) { Some(l) => l, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|j: int| 0 <= j < i implies lifted(a.ns@, #[trigger] ls@[j], vs@[j]) by {
                assert(lifted(a1.ns@, ls@[j], vs@[j]));
                lemma_sval_ext(a1, *a, Rho { vars: seq![], mem: Map::empty(), vals: seq![] }, ls@[j]);
                assert forall|q: Rho| #[trigger] sval(a.ns@, q, ls@[j]) == cv(vs@[j]) by { lemma_sval_ext(a1, *a, q, ls@[j]); assert(sval(a1.ns@, q, ls@[j]) == cv(vs@[j])); }
            }
        }
        ls.push(l);
        i += 1;
    }
    Some(ls)
}

/// **The machine state `m` at the return has the MIR result `v`** where `rk` says.
pub fn x_ret_val(rk: &RK, a: &mut Arena, facts: &Vec<Fact>, m: &MS, v: &SV) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), sv_in(old(a).ns@, *v), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < old(a).ns@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho, lay: Layout, s: MState| facts_ok(old(a).ns@, q, facts@) && s.gpr[0] == val(old(a).ns@, q, m.g@[0]) && s.gpr[2] == val(old(a).ns@, q, m.g@[2])
            ==> #[trigger] ret_val(*rk, sval(old(a).ns@, q, *v), lay, s),
{
    let ghost a0 = *a;
    proof { assert(m.g@[0] < a.ns@.len() && m.g@[2] < a.ns@.len()); }
    let sr = match rk.at {
        RM::Ignore => return true,
        RM::One(n) => {
            if n > 8 { return false; }
            Sr::Reg { n, w: m.g[0] }
        },
        RM::Two(n0, o1, n1) => {
            if !(n0 <= o1 && o1 <= 8 && n1 <= 8) { return false; }
            Sr::Regs { n0, w0: m.g[0], o1, w1: m.g[2] }
        },
        RM::Area => return false,
    };
    let r = x_holds(a, facts, &rk.sh, v, &sr, 0);
    proof {
        if r {
            assert forall|q: Rho, lay: Layout, s: MState| facts_ok(a0.ns@, q, facts@) && s.gpr[0] == val(a0.ns@, q, m.g@[0]) && s.gpr[2] == val(a0.ns@, q, m.g@[2])
                implies #[trigger] ret_val(*rk, sval(a0.ns@, q, *v), lay, s) by {
                let rd = ret_rd(rk.at, s);
                assert(sr_is(a0.ns@, q, sr, rd));
                assert(holds(rk.sh, sval(a0.ns@, q, *v), rd, 0));
            }
        }
    }
    r
}

} // verus!
