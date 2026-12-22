//! The call's ends (docs/x86/design.md §8): an instance whose parameters and result are integers (or zero-sized) in registers, its
//! arguments as terms over the entry's variables, and where its result is; and a check that some call meets `refine::entry`.
//! Every other signature is refused.
#[cfg(verus_keep_ghost)]
use crate::abi::{entry_rel, exit_rel, World};
#[cfg(verus_keep_ghost)]
use crate::abi::{arg_rep, kept, off_image, owned_ok, ret_area, ret_rep, stack_ok, sysv_ret};
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::refine::{entry, entry_sat, mir_out};
use crate::refine::Row;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, Env};
#[cfg(verus_keep_ghost)]
use crate::tv_mx::at_ret;
use crate::tv_mx::RK;
use crate::mem_img::img_ok_x;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{hit, lemma_state0, state0};
use crate::tv_mir_int::width;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Frame, Val};
use ctmir::eval::x_wt_args;
use ctmir::eval_run::{mir_eval, Ev};
use ctmir::eval_tab::{t_inst_body, t_int_ty, t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, lemma_cv};
use ctmir::lower_fn::lower;
#[cfg(verus_keep_ghost)]
use ctmir::lower_fn::theorem_lowers_in_subset;
#[cfg(verus_keep_ghost)]
use ctmir::rel::lowers;
use ctmir::lower_term::Keys;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The arguments as terms, what else is known of them (a `bool` is at most 1), and the result's place.
pub struct En { pub a: Arena, pub args: Vec<SV>, pub facts: Vec<Fact>, pub rk: RK, pub gs: Vec<Rg> }

/// Every entry of instance `i` is what `en` says, and holds what `mrel` asks of the entry state.
pub open spec fn en_ok(m: MirCrate, i: nat, en: En) -> bool {
    forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] pin(q, lay, s) ==> {
            &&& args == svals(en.a.ns@, q, en.args@) && facts_ok(en.a.ns@, q, en.facts@)
            &&& sl.len() == args.len() && forall|k: int| 0 <= k < sl.len() ==> sl[k] is Unit
            &&& mem_rel(lay, s, s) && loaded(w.img, lay.base, s) && s.rip == wrap(lay.base + r.sym) && !s.df && state_ok(s)
            &&& lay.rsp == s.gpr[4] && rgs_ok(en.gs@, lay, s)
        }
}

/// A return as `at_ret` has it is one of the ABI.
pub open spec fn ex_ok(m: MirCrate, i: nat, rk: RK) -> bool {
    forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] at_ret(rk, fr, lay, s, s2) ==> exit_rel(w, i, lay, fr, s, s2)
}

// ---- the signature ----

/// The bytes of an integer or `bool` of `w` bits.
pub open spec fn nbytes(w: u8) -> nat { if w == 1 { 1 } else { (w / 8) as nat } }

/// Parameter `j` of `b` is an integer or `bool` of `w` bits.
pub open spec fn par_is(m: MirCrate, b: Body, j: int, w: u8) -> bool {
    &&& int_ty(m, b.locals@[j + 1].ty) matches Some(it) && ctcore::sem::bits(it) == w
    &&& w == 1 || w == 8 || w == 16 || w == 32 || w == 64
    &&& w == 1 <==> int_ty(m, b.locals@[j + 1].ty) == Some(ctcore::syntax::IntTy::Bool)
}

/// The result of `b`: nothing when `n` is 0, else an integer or `bool` in `n` bytes, at most `max`.
pub open spec fn ret_is(m: MirCrate, b: Body, n: u8, max: u64) -> bool {
    let t = b.locals@[0].ty;
    if n == 0 { rigid(m, t) matches Some(RigidTy::Tuple(ts)) && ts@.len() == 0 } else {
        int_ty(m, t) matches Some(it) && ({
            &&& n == ibytes(it) && (n == 1 || n == 2 || n == 4 || n == 8)
            &&& max == pow2(ctcore::sem::bits(it)) - 1
        })
    }
}

/// `insts[i]` takes the integers `ws` (their widths in bits), all in registers, and returns as `rk` says.
pub open spec fn sig_is(m: MirCrate, i: nat, ws: Seq<u8>, rk: RK) -> bool {
    inst_body(m, i) matches Some(b) && {
        &&& b.spread_arg is None
        &&& b.arg_count == ws.len() && ws.len() <= 6 && ws.len() < b.locals@.len()
        &&& rk.slots == ws.len()
        &&& forall|j: int| 0 <= j < ws.len() ==> par_is(m, b, j, #[trigger] ws[j])
        &&& ret_is(m, b, rk.n, rk.max)
    }
}

proof fn lemma_widths()
    ensures pow2(1) == 2, pow2(8) == 0x100, pow2(16) == 0x1_0000, pow2(32) == 0x1_0000_0000, pow2(64) == 0x1_0000_0000_0000_0000,
{
    vstd::arithmetic::power2::lemma2_to64();
}

fn x_ret(m: &MirCrate, tb: &Tabs, t: Ty, slots: usize, Ghost(b): Ghost<Body>) -> (r: Option<RK>)
    requires tabs_ok(*m, *tb), b.locals@.len() > 0, t == b.locals@[0].ty,
    ensures r matches Some(rk) ==> rk.slots == slots && ret_is(*m, b, rk.n, rk.max),
{
    proof { lemma_widths(); }
    match t_int_ty(m, tb, t) {
        Some(it) => {
            let w = match width(&it) { Some(w) => w, None => return None };
            let (n, max): (u8, u64) = if w == 1 { (1, 1) } else if w == 8 { (1, 0xff) } else if w == 16 { (2, 0xffff) }
                else if w == 32 { (4, 0xffff_ffff) } else { (8, u64::MAX) };
            Some(RK { n, max, slots })
        },
        None => match t_rigid(m, tb, t) {
            Some(RigidTy::Tuple(ts)) => if ts.len() == 0 { Some(RK { n: 0, max: 0, slots }) } else { None },
            _ => None,
        },
    }
}

/// The widths of the parameters and the result's place, of a signature of integers in registers.
fn x_sig(m: &MirCrate, tb: &Tabs, i: usize) -> (r: Option<(Vec<u8>, RK)>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some((ws, rk)) ==> sig_is(*m, i as nat, ws@, rk),
{
    let b = match t_inst_body(m, tb, i) { Some(b) => b, None => return None };
    let n = b.arg_count;
    if b.spread_arg.is_some() || n > 6 || n >= b.locals.len() { return None; }
    let rk = match x_ret(m, tb, b.locals[0].ty, n, Ghost(*b)) { Some(rk) => rk, None => return None };
    let mut ws: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < n
        invariant
            tabs_ok(*m, *tb), j <= n, n <= 6, n < b.locals@.len(), ws@.len() == j,
            forall|k: int| 0 <= k < j ==> par_is(*m, *b, k, #[trigger] ws@[k]),
        decreases n - j,
    {
        let it = match t_int_ty(m, tb, b.locals[j + 1].ty) { Some(it) => it, None => return None };
        let w = match width(&it) { Some(w) => w, None => return None };
        proof { assert(w == 1 <==> it == ctcore::syntax::IntTy::Bool); }
        ws.push(w);
        j += 1;
    }
    Some((ws, rk))
}

/// The pass mode of an integer parameter, and that it is no reference.
proof fn lemma_par(m: MirCrate, b: Body, j: int, w: u8)
    requires par_is(m, b, j, w),
    ensures ({
        let t = b.locals@[j + 1].ty;
        &&& strip_pat(m, t) == t && !is_mut_ref(m, t) && !(rigid(m, t) matches Some(RigidTy::Ref(_, _, _)))
        &&& pass_mode(m, t) == Some(Mode::One(nbytes(w)))
        &&& size_of(m, t, tfuel(m)) == Some(nbytes(w))
    }),
{
}

proof fn lemma_ret(m: MirCrate, b: Body, n: u8, max: u64)
    requires ret_is(m, b, n, max),
    ensures
        ret_mode(m, b.locals@[0].ty) == Some(if n == 0 { Mode::Ignore } else { Mode::One(n as nat) }),
        n != 0 ==> strip_pat(m, b.locals@[0].ty) == b.locals@[0].ty && size_of(m, b.locals@[0].ty, tfuel(m)) == Some(n as nat),
{
}

/// With integer parameters only, parameter `j` is in the `j`th argument register.
proof fn lemma_cursor(m: MirCrate, b: Body, ws: Seq<u8>, n: u8, max: u64, j: nat)
    requires
        ret_is(m, b, n, max), j <= ws.len() <= 6,
        forall|k: int| 0 <= k < ws.len() ==> par_is(m, b, k, #[trigger] ws[k]),
    ensures cursor(m, b, j) == (j, 0nat),
    decreases j,
{
    lemma_ret(m, b, n, max);
    if j > 0 {
        lemma_cursor(m, b, ws, n, max, (j - 1) as nat);
        lemma_par(m, b, j - 1, ws[j - 1]);
    }
}

proof fn lemma_at(m: MirCrate, b: Body, ws: Seq<u8>, n: u8, max: u64, j: nat)
    requires
        ret_is(m, b, n, max), j < ws.len() <= 6,
        forall|k: int| 0 <= k < ws.len() ==> par_is(m, b, k, #[trigger] ws[k]),
    ensures arg_places(m, b, j) == seq![ArgAt::Reg(arg_reg(j))],
{
    lemma_cursor(m, b, ws, n, max, j);
    lemma_par(m, b, j as int, ws[j as int]);
}

/// The bytes of a register's low `n` are its value modulo 2^(8n).
proof fn lemma_reg_le(w0: u64, n: u8, off1: nat, w1: u64)
    requires n == 1 || n == 2 || n == 4 || n == 8,
    ensures rd_le(reg_rd(n as nat, w0, off1, w1), 0, n as nat) == w0 as nat % bmod(n),
{
    reveal_with_fuel(rd_le, 9);
    reveal_with_fuel(byte_of, 8);
    if n == 2 {
        assert((w0 % 256) + 256 * ((w0 / 256) % 256) == w0 % 0x1_0000) by (bit_vector);
    } else if n == 4 {
        assert((w0 % 256) + 256 * (((w0 / 256) % 256) + 256 * (((w0 / 256 / 256) % 256) + 256 * ((w0 / 256 / 256 / 256) % 256)))
            == w0 % 0x1_0000_0000) by (bit_vector);
    } else if n == 8 {
        assert((w0 % 256) + 256 * (((w0 / 256) % 256) + 256 * (((w0 / 256 / 256) % 256) + 256 * (((w0 / 256 / 256 / 256) % 256)
            + 256 * (((w0 / 256 / 256 / 256 / 256) % 256) + 256 * (((w0 / 256 / 256 / 256 / 256 / 256) % 256)
            + 256 * (((w0 / 256 / 256 / 256 / 256 / 256 / 256) % 256)
            + 256 * ((w0 / 256 / 256 / 256 / 256 / 256 / 256 / 256) % 256))))))) == w0) by (bit_vector);
    }
}

// ---- the entry ----

pub open spec fn reg_var(j: nat) -> int { V_GPR + arg_reg(j) }

/// Term `t` is the low bytes of the `j`th argument register at entry.
pub open spec fn arg_term(ns: Seq<Node>, t: usize, j: nat, w: u8) -> bool {
    t < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, t) == q.vars[reg_var(j)] as nat % bmod(nbytes(w) as u8)
}

/// Each fact is one of a `bool` argument.
pub open spec fn facts_are(ns: Seq<Node>, fs: Seq<Fact>, args: Seq<SV>, ws: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).v == 1 && fs[k].t < ns.len() && exists|j: int| 0 <= j < args.len() && ws[j] == 1
        && forall|q: Rho| #[trigger] val(ns, q, fs[k].t) == b2u(val(ns, q, args[j]->Int_0) < 2)
}

pub open spec fn args_are(ns: Seq<Node>, args: Seq<SV>, ws: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < args.len() ==> ((#[trigger] args[j]) matches SV::Int(t) && arg_term(ns, t, j as nat, ws[j]))
}

proof fn lemma_args_ext(a0: Arena, a1: Arena, args: Seq<SV>, ws: Seq<u8>, fs: Seq<Fact>)
    requires ext(a0, a1), args_are(a0.ns@, args, ws), facts_are(a0.ns@, fs, args, ws),
    ensures args_are(a1.ns@, args, ws), facts_are(a1.ns@, fs, args, ws),
{
    lemma_ext(a0, a1);
    assert forall|j: int| 0 <= j < args.len() implies ((#[trigger] args[j]) matches SV::Int(t) && arg_term(a1.ns@, t, j as nat, ws[j])) by {
        let t = args[j]->Int_0;
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a1.ns@, q, t) == q.vars[reg_var(j as nat)] as nat % bmod(nbytes(ws[j]) as u8) by {
            assert(val(a1.ns@, q, t) == val(a0.ns@, q, t));
        }
    }
    assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).v == 1 && fs[k].t < a1.ns@.len() && exists|j: int| 0 <= j < args.len() && ws[j] == 1
        && forall|q: Rho| #[trigger] val(a1.ns@, q, fs[k].t) == b2u(val(a1.ns@, q, args[j]->Int_0) < 2) by {
        let j = choose|j: int| 0 <= j < args.len() && ws[j] == 1
            && forall|q: Rho| #[trigger] val(a0.ns@, q, fs[k].t) == b2u(val(a0.ns@, q, args[j]->Int_0) < 2);
        let t = args[j]->Int_0;
        assert(args[j] matches SV::Int(t2) && t2 < a0.ns@.len());
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, fs[k].t) == b2u(val(a1.ns@, q, t) < 2) by {
            assert(val(a1.ns@, q, fs[k].t) == val(a0.ns@, q, fs[k].t));
            assert(val(a1.ns@, q, t) == val(a0.ns@, q, t));
        }
    }
}

fn x_arg_reg(j: usize) -> (r: usize)
    requires j < 6,
    ensures r == arg_reg(j as nat), r < 16, r != 4,
{
    if j == 0 { 7 } else if j == 1 { 6 } else if j == 2 { 2 } else if j == 3 { 1 } else if j == 4 { 8 } else { 9 }
}

/// Argument `j`, of `w` bits, as a term, and for a `bool` the term that it is below 2.
fn x_arg(a: &mut Arena, j: usize, w: u8) -> (r: (usize, Option<usize>))
    requires old(a).wf(), j < 6, w == 1 || w == 8 || w == 16 || w == 32 || w == 64,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), arg_term(final(a).ns@, r.0, j as nat, w),
        (r.1 is Some) == (w == 1),
        r.1 matches Some(c) ==> c < final(a).ns@.len() && forall|q: Rho| #[trigger] val(final(a).ns@, q, c) == b2u(val(final(a).ns@, q, r.0) < 2),
{
    let n: u8 = if w == 1 { 1 } else { w / 8 };
    let reg = x_arg_reg(j);
    let ghost a0 = *a;
    let v = intern(a, Node::Var(V_GPR + reg));
    let ghost a1 = *a;
    let t = low(a, n, v);
    let ghost a2 = *a;
    proof {
        lemma_ext(a1, a2);
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a2.ns@, q, t) == q.vars[reg_var(j as nat)] as nat % bmod(nbytes(w) as u8) by {
            assert(val(a1.ns@, q, v) == q.vars[V_GPR + reg]);
            assert(val(a2.ns@, q, t) == val(a1.ns@, q, v) as nat % bmod(n));
        }
    }
    if w != 1 { return (t, None); }
    let two = konst(a, 2);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); }
    let lt = bin(a, Op::Lt, t, two, 8);
    proof {
        lemma_ext(a3, *a);
        lemma_ext(a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, lt) == b2u(val(a.ns@, q, t) < 2) by {
            assert(val(a3.ns@, q, two) == 2 && val(a3.ns@, q, t) == val(a2.ns@, q, t));
        }
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == q.vars[reg_var(j as nat)] as nat % bmod(nbytes(w) as u8) by {
            assert(val(a.ns@, q, t) == val(a2.ns@, q, t));
        }
    }
    (t, Some(lt))
}

pub open spec fn widths_ok(ws: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < ws.len() ==> #[trigger] ws[j] == 1 || ws[j] == 8 || ws[j] == 16 || ws[j] == 32 || ws[j] == 64
}

/// The arguments as terms.
fn x_args(ws: &Vec<u8>) -> (r: (Arena, Vec<SV>, Vec<Fact>))
    requires ws@.len() <= 6, widths_ok(ws@),
    ensures r.0.wf(), r.1@.len() == ws@.len(), args_are(r.0.ns@, r.1@, ws@), facts_are(r.0.ns@, r.2@, r.1@, ws@),
{
    let mut a = Arena { ns: Vec::new() };
    let mut args: Vec<SV> = Vec::new();
    let mut facts: Vec<Fact> = Vec::new();
    let mut j: usize = 0;
    while j < ws.len()
        invariant
            ws@.len() <= 6, widths_ok(ws@), j <= ws@.len(), a.wf(), args@.len() == j, args_are(a.ns@, args@, ws@),
            facts_are(a.ns@, facts@, args@, ws@),
        decreases ws.len() - j,
    {
        let w = ws[j];
        let ghost a0 = a;
        let ghost args0 = args@;
        let ghost facts0 = facts@;
        let (t, c) = x_arg(&mut a, j, w);
        args.push(SV::Int(t));
        proof {
            lemma_push_arg(a0, a, args0, facts0, ws@, t);
        }
        match c {
            Some(c) => {
                let ghost f1 = facts@;
                facts.push(Fact { t: c, v: 1 });
                proof { lemma_push_fact(a.ns@, f1, args@, ws@, j as int, c); }
            },
            None => {},
        }
        j += 1;
    }
    (a, args, facts)
}

proof fn lemma_push_arg(a0: Arena, a1: Arena, args: Seq<SV>, fs: Seq<Fact>, ws: Seq<u8>, t: usize)
    requires
        ext(a0, a1), args.len() < ws.len(), args_are(a0.ns@, args, ws), facts_are(a0.ns@, fs, args, ws),
        arg_term(a1.ns@, t, args.len(), ws[args.len() as int]),
    ensures args_are(a1.ns@, args.push(SV::Int(t)), ws), facts_are(a1.ns@, fs, args.push(SV::Int(t)), ws),
{
    lemma_args_ext(a0, a1, args, ws, fs);
    let all = args.push(SV::Int(t));
    assert forall|k: int| 0 <= k < all.len() implies ((#[trigger] all[k]) matches SV::Int(t2) && arg_term(a1.ns@, t2, k as nat, ws[k])) by {
        if k < args.len() { assert(all[k] == args[k]); }
    }
    assert forall|k: int| 0 <= k < fs.len() implies (#[trigger] fs[k]).v == 1 && fs[k].t < a1.ns@.len()
        && exists|x: int| 0 <= x < all.len() && ws[x] == 1
            && forall|q: Rho| #[trigger] val(a1.ns@, q, fs[k].t) == b2u(val(a1.ns@, q, all[x]->Int_0) < 2) by {
        let x = choose|x: int| 0 <= x < args.len() && ws[x] == 1
            && forall|q: Rho| #[trigger] val(a1.ns@, q, fs[k].t) == b2u(val(a1.ns@, q, args[x]->Int_0) < 2);
        assert(all[x] == args[x]);
    }
}

proof fn lemma_push_fact(ns: Seq<Node>, fs: Seq<Fact>, args: Seq<SV>, ws: Seq<u8>, j: int, c: usize)
    requires
        facts_are(ns, fs, args, ws), 0 <= j < args.len(), ws[j] == 1, c < ns.len(),
        forall|q: Rho| #[trigger] val(ns, q, c) == b2u(val(ns, q, args[j]->Int_0) < 2),
    ensures facts_are(ns, fs.push(Fact { t: c, v: 1 }), args, ws),
{
    let all = fs.push(Fact { t: c, v: 1 });
    assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).v == 1 && all[k].t < ns.len()
        && exists|x: int| 0 <= x < args.len() && ws[x] == 1
            && forall|q: Rho| #[trigger] val(ns, q, all[k].t) == b2u(val(ns, q, args[x]->Int_0) < 2) by {
        if k < fs.len() {
            assert(all[k] == fs[k]);
        } else {
            assert(all[k].t == c);
        }
    }
}

/// What an entry of a signature `sig_is` accepts says of argument `j`.
proof fn lemma_entry_arg(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, ws: Seq<u8>, rk: RK, j: int)
    requires sig_is(w.m, i, ws, rk), entry_rel(w, i, sym, lay, args, sl, s), wt_args(w.m, i, args, sl), 0 <= j < ws.len(),
    ensures
        args[j] == Val::Int((s.gpr[arg_reg(j as nat)] as nat % bmod(nbytes(ws[j]) as u8)) as u128),
        sl[j] is Unit,
        ws[j] == 1 ==> s.gpr[arg_reg(j as nat)] as nat % bmod(1) < 2,
{
    let b = inst_body(w.m, i)->Some_0;
    let wj = ws[j];
    assert(par_is(w.m, b, j, wj));
    lemma_par(w.m, b, j, wj);
    lemma_at(w.m, b, ws, rk.n, rk.max, j as nat);
    lemma_widths();
    assert(arg_rep(w, b, lay, args[j], sl[j], j as nat, s));
    let g = s.gpr[arg_reg(j as nat)];
    let n = nbytes(wj) as u8;
    let md = Mode::One(n as nat);
    let rd = value_rd(md, g, 0);
    assert(repr(w.m, b.locals@[j + 1].ty, args[j], rd, 0, s.mem, crate::abi::shared_ok(w, b, lay, cursor(w.m, b, b.arg_count as nat).1)));
    lemma_reg_le(g, n, n as nat, 0);
}

/// The stack of an entry: `mem_rel`'s part of `stack_ok`.
proof fn lemma_stack(img: Image, lay: Layout, st: nat, s: MState)
    requires stack_ok(img, lay, st, s), lay.ret == le_bytes(s.mem, s.gpr[4], 8), lay.rsp == s.gpr[4],
    ensures mem_rel(lay, s, s),
{
    assert forall|a: u64| lay.rsp - lay.stk <= a < lay.rsp + 8 implies #[trigger] s.mem.dom().contains(a) by {
        let k = a - (lay.rsp - lay.stk);
        assert(wrap((lay.rsp - lay.stk) as u64 + k) == a);
        assert(s.mem.dom().contains(wrap((lay.rsp - lay.stk) as u64 + k)));
    }
}

proof fn lemma_entry_parts(w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry(w, r, e, lay, args, sl, s),
    ensures entry_rel(w, r.inst as nat, r.sym, lay, args, sl, s), wt_args(w.m, r.inst as nat, args, sl),
{
}

proof fn lemma_en_ok(m: MirCrate, i: nat, en: En, ws: Seq<u8>)
    requires
        sig_is(m, i, ws, en.rk), en.args@.len() == ws.len(), args_are(en.a.ns@, en.args@, ws),
        facts_are(en.a.ns@, en.facts@, en.args@, ws), en.gs@.len() == 0,
    ensures en_ok(m, i, en),
{
    assert forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] pin(q, lay, s) implies {
            &&& args == svals(en.a.ns@, q, en.args@) && facts_ok(en.a.ns@, q, en.facts@)
            &&& sl.len() == args.len() && forall|k: int| 0 <= k < sl.len() ==> sl[k] is Unit
            &&& mem_rel(lay, s, s) && loaded(w.img, lay.base, s) && s.rip == wrap(lay.base + r.sym) && !s.df && state_ok(s)
            &&& lay.rsp == s.gpr[4] && rgs_ok(en.gs@, lay, s)
        } by {
        lemma_entry_parts(w, r, e, lay, args, sl, s);
        lemma_entry_common(w, i, r.sym, lay, args, sl, s);
        assert(sl.len() == ws.len() && args.len() == ws.len()) by { reveal(sig_is); }
        assert forall|j: int| 0 <= j < ws.len() implies {
            &&& #[trigger] args[j] == sval(en.a.ns@, q, en.args@[j])
            &&& ws[j] == 1 ==> val(en.a.ns@, q, en.args@[j]->Int_0) < 2
        } by {
            lemma_entry_arg(w, i, r.sym, lay, args, sl, s, ws, en.rk, j);
            let t = en.args@[j]->Int_0;
            assert(en.args@[j] matches SV::Int(t2) && arg_term(en.a.ns@, t2, j as nat, ws[j]));
            assert(q.vars[V_GPR + arg_reg(j as nat)] == s.gpr[arg_reg(j as nat)]);
            assert(val(en.a.ns@, q, t) == q.vars[reg_var(j as nat)] as nat % bmod(nbytes(ws[j]) as u8));
        }
        assert(args =~= svals(en.a.ns@, q, en.args@));
        assert forall|k: int| 0 <= k < sl.len() implies sl[k] is Unit by {
            lemma_entry_arg(w, i, r.sym, lay, args, sl, s, ws, en.rk, k);
        }
        assert forall|k: int| 0 <= k < en.facts@.len() implies val(en.a.ns@, q, (#[trigger] en.facts@[k]).t) == en.facts@[k].v by {
            let j = choose|j: int| 0 <= j < en.args@.len() && ws[j] == 1
                && forall|q: Rho| #[trigger] val(en.a.ns@, q, en.facts@[k].t) == b2u(val(en.a.ns@, q, en.args@[j]->Int_0) < 2);
            assert(args[j] == sval(en.a.ns@, q, en.args@[j]));
        }
    }
}

/// The parts of `entry_rel` that do not depend on the signature.
proof fn lemma_entry_common(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry_rel(w, i, sym, lay, args, sl, s),
    ensures
        mem_rel(lay, s, s) && loaded(w.img, lay.base, s) && s.rip == wrap(lay.base + sym) && !s.df && state_ok(s),
        lay.rsp == s.gpr[4] && lay.ret == le_bytes(s.mem, s.gpr[4], 8),
{
    let b = inst_body(w.m, i)->Some_0;
    lemma_stack(w.img, lay, cursor(w.m, b, b.arg_count as nat).1, s);
}

proof fn lemma_exit(w: World, i: nat, sym: u64, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState, ws: Seq<u8>, rk: RK)
    requires sig_is(w.m, i, ws, rk), entry_rel(w, i, sym, lay, args, sl, s), at_ret(rk, fr, lay, s, s2),
    ensures exit_rel(w, i, lay, fr, s, s2),
{
    let b = inst_body(w.m, i)->Some_0;
    lemma_entry_common(w, i, sym, lay, args, sl, s);
    lemma_ret(w.m, b, rk.n, rk.max);
    lemma_widths();
    let st = cursor(w.m, b, b.arg_count as nat).1;
    let ok = |a: int, n: int| disjoint(a, n, lay.rsp - lay.stk, (lay.stk + 8 + st) as int);
    assert(sysv_ret(s, s2));
    assert(ret_rep(w, b, lay, fr.locals[0], s2, ok)) by {
        if rk.n != 0 {
            let md = Mode::One(rk.n as nat);
            lemma_reg_le(s2.gpr[0], rk.n, rk.n as nat, 0);
            let v = fr.locals[0]->Int_0;
            let it = int_ty(w.m, b.locals@[0].ty)->Some_0;
            assert((v as int) < pow2(ctcore::sem::bits(it)));
            assert(rd_le(value_rd(md, s2.gpr[0], s2.gpr[2]), 0, ibytes(it)) == v);
            assert(repr(w.m, b.locals@[0].ty, fr.locals[0], value_rd(md, s2.gpr[0], s2.gpr[2]), 0, s2.mem, ok));
        }
    }
    assert forall|j: int| 0 <= j < b.arg_count implies !is_mut_ref(w.m, (#[trigger] b.locals@[j + 1]).ty) by {
        assert(par_is(w.m, b, j, ws[j]));
        lemma_par(w.m, b, j, ws[j]);
    }
    assert forall|a: u64| #[trigger] s.mem.dom().contains(a) && kept(w, b, lay, a) implies s2.mem[a] == s.mem[a] by {
        assert(!own(lay, a));
    }
}

proof fn lemma_ex_ok(m: MirCrate, i: nat, rk: RK, ws: Seq<u8>)
    requires sig_is(m, i, ws, rk),
    ensures ex_ok(m, i, rk),
{
    assert forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] at_ret(rk, fr, lay, s, s2)
        implies exit_rel(w, i, lay, fr, s, s2) by {
        lemma_entry_parts(w, r, e, lay, args, sl, s);
        lemma_exit(w, i, r.sym, lay, args, sl, s, fr, s2, ws, rk);
    }
}

pub fn entry_of(m: &MirCrate, tb: &Tabs, i: usize) -> (r: Option<En>)
    requires tabs_ok(*m, *tb),
    ensures
        r matches Some(en) ==> en.a.wf() && svs_in(en.a.ns@, en.args@) && facts_in(en.a.ns@, en.facts@) && en_ok(*m, i as nat, en) && ex_ok(*m, i as nat, en.rk),
{
    let (ws, rk) = match x_sig(m, tb, i) { Some(x) => x, None => return None };
    proof {
        let b = inst_body(*m, i as nat)->Some_0;
        assert forall|j: int| 0 <= j < ws@.len() implies #[trigger] ws@[j] == 1 || ws@[j] == 8 || ws@[j] == 16 || ws@[j] == 32 || ws@[j] == 64 by {
            assert(par_is(*m, b, j, ws@[j]));
        }
    }
    let (a, args, facts) = x_args(&ws);
    let en = En { a, args, facts, rk, gs: Vec::new() };
    proof {
        assert forall|j: int| 0 <= j < en.args@.len() implies sv_in(en.a.ns@, #[trigger] en.args@[j]) by {}
        assert(facts_in(en.a.ns@, en.facts@));
        lemma_en_ok(*m, i as nat, en, ws@);
        lemma_ex_ok(*m, i as nat, rk, ws@);
    }
    Some(en)
}

// ---- a call that completes ----

/// The registers at the witness entry: `rsp`, the arguments `vs` in the argument registers, 0 elsewhere.
pub open spec fn gprs(rsp: u64, vs: Seq<u64>) -> Seq<u64> {
    Seq::new(16, |g: int| if g == 4 { rsp }
        else if g == 7 && vs.len() > 0 { vs[0] } else if g == 6 && vs.len() > 1 { vs[1] } else if g == 2 && vs.len() > 2 { vs[2] }
        else if g == 1 && vs.len() > 3 { vs[3] } else if g == 8 && vs.len() > 4 { vs[4] } else if g == 9 && vs.len() > 5 { vs[5] }
        else { 0 })
}

/// Where the segments end: every one is below `hi`.
pub open spec fn below(img: Image, hi: u64) -> bool {
    forall|k: int| 0 <= k < img.segs@.len() ==> (#[trigger] img.segs@[k]).vaddr + img.segs@[k].memsz <= hi
}

fn x_top(img: &Image) -> (r: Option<u64>)
    ensures r matches Some(hi) ==> below(*img, hi),
{
    let mut hi: u64 = 0;
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant k <= img.segs@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] img.segs@[j]).vaddr + img.segs@[j].memsz <= hi,
        decreases img.segs.len() - k,
    {
        let g = &img.segs[k];
        let end = match g.vaddr.checked_add(g.memsz) { Some(e) => e, None => return None };
        if end > hi { hi = end; }
        k += 1;
    }
    Some(hi)
}

/// An `rsp` with `stk` bytes below it above every segment, `rsp % 16 == 8`.
fn x_rsp(img: &Image, stk: u64) -> (r: Option<u64>)
    ensures r matches Some(rsp) ==> stk <= rsp && rsp + 8 <= u64::MAX && rsp % 16 == 8 && below(*img, (rsp - stk) as u64),
{
    let hi = match x_top(img) { Some(h) => h, None => return None };
    let lo = match hi.checked_add(stk) { Some(x) => x, None => return None };
    if lo > u64::MAX - 64 { return None; }
    let rsp = lo - lo % 16 + 24;
    Some(rsp)
}

/// The machine side of the witness: an entry at base 0.
proof fn lemma_witness(w: World, r: Row, ws: Seq<u8>, rk: RK, vs: Seq<u64>, rsp: u64, args: Seq<Val>, sl: Seq<Val>) -> (x: (Env, Layout, MState))
    requires
        sig_is(w.m, r.inst as nat, ws, rk), crate::mem_img::img_ok(w.img), wt_args(w.m, r.inst as nat, args, sl),
        vs.len() == ws.len(), args.len() == ws.len(), sl.len() == ws.len(),
        forall|j: int| 0 <= j < ws.len() ==> (#[trigger] args[j]) == Val::Int(vs[j] as u128) && vs[j] < pow2(ws[j] as nat),
        r.stk <= rsp, rsp + 8 <= u64::MAX, rsp % 16 == 8, below(w.img, (rsp - r.stk) as u64),
    ensures entry(w, r, x.0, x.1, args, sl, x.2),
{
    let i = r.inst as nat;
    let b = inst_body(w.m, i)->Some_0;
    crate::sys::lemma_env_sat();
    let e = choose|e: Env| env_ok(e);
    lemma_state0(w.img, r.sym);
    let s0 = state0(w.img, r.sym);
    let s = MState { gpr: gprs(rsp, vs), ..s0 };
    let ptrs = Seq::new((ws.len() + 1) as nat, |k: int| Seq::<u64>::empty());
    crate::xops::lemma_le_bound(s.mem, rsp, 8);
    lemma_widths();
    let lay = Layout { base: 0, fs: 0, ret: le_bytes(s.mem, rsp, 8) as u64, rsp, stk: r.stk, ptrs };
    assert(loaded(w.img, 0, s));
    lemma_witness_stack(w.img, r.sym, lay, s);
    assert(par_is_all(w.m, b, ws)) by { reveal(par_is_all); }
    assert(vals_are(args, vs, ws)) by { reveal(vals_are); }
    lemma_witness_rel(w, r.sym, i, lay, s, b, ws, rk, vs, rsp, args, sl);
    (e, lay, s)
}

/// The arguments are `vs`, each within its width.
#[verifier::opaque]
pub open spec fn vals_are(args: Seq<Val>, vs: Seq<u64>, ws: Seq<u8>) -> bool {
    &&& vs.len() == ws.len() && args.len() == ws.len()
    &&& forall|j: int| 0 <= j < ws.len() ==> (#[trigger] args[j]) == Val::Int(vs[j] as u128) && vs[j] < pow2(ws[j] as nat)
}

proof fn lemma_witness_param(w: World, b: Body, lay: Layout, s: MState, ws: Seq<u8>, rk: RK, vs: Seq<u64>, rsp: u64, args: Seq<Val>, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk.n, rk.max), 0 <= j < ws.len() <= 6, b.arg_count == ws.len(), par_is_all(w.m, b, ws),
        vals_are(args, vs, ws), s.gpr == gprs(rsp, vs), lay.ptrs == Seq::new((ws.len() + 1) as nat, |k: int| Seq::<u64>::empty()),
    ensures pass_mode(w.m, b.locals@[j + 1].ty) is Some, arg_rep(w, b, lay, args[j], slot, j as nat, s),
{
    reveal(vals_are);
    reveal(par_is_all);
    assert(par_is(w.m, b, j, ws[j]));
    lemma_par(w.m, b, j, ws[j]);
    lemma_witness_arg(w, b, lay, s, ws, rk, vs, rsp, args[j], slot, j);
}

#[verifier::opaque]
pub open spec fn par_is_all(m: MirCrate, b: Body, ws: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < ws.len() ==> par_is(m, b, j, #[trigger] ws[j])
}

proof fn lemma_witness_rel(w: World, sym: u64, i: nat, lay: Layout, s: MState, b: Body, ws: Seq<u8>, rk: RK, vs: Seq<u64>, rsp: u64,
    args: Seq<Val>, sl: Seq<Val>)
    requires
        inst_body(w.m, i) == Some(b), b.spread_arg is None, b.arg_count == ws.len(), ws.len() <= 6, ws.len() < b.locals@.len(),
        ret_is(w.m, b, rk.n, rk.max), par_is_all(w.m, b, ws), vals_are(args, vs, ws), sl.len() == ws.len(),
        state_ok(s), loaded(w.img, lay.base, s), s.rip == wrap(lay.base + sym), lay.rsp == s.gpr[4], !s.df, s.gpr == gprs(rsp, vs),
        lay.ret == le_bytes(s.mem, s.gpr[4], 8), stack_ok(w.img, lay, 0, s),
        lay.ptrs == Seq::new((ws.len() + 1) as nat, |k: int| Seq::<u64>::empty()),
    ensures entry_rel(w, i, sym, lay, args, sl, s),
{
    lemma_witness_ret(w, b, lay, s, ws, rk);
    reveal(vals_are);
    assert forall|j: int| 0 <= j < b.arg_count implies pass_mode(w.m, (#[trigger] b.locals@[j + 1]).ty) is Some by {
        lemma_witness_param(w, b, lay, s, ws, rk, vs, rsp, args, sl[j], j);
    }
    assert forall|j: int| 0 <= j < b.arg_count implies arg_rep(w, b, lay, #[trigger] args[j], sl[j], j as nat, s) by {
        lemma_witness_param(w, b, lay, s, ws, rk, vs, rsp, args, sl[j], j);
    }
    assert forall|k: int| 0 <= k <= b.arg_count implies #[trigger] owned_ok(w, b, lay, 0, s, k) by {
        lemma_witness_owned(w, b, lay, s, ws, rk, k);
    }
}

proof fn lemma_witness_ret(w: World, b: Body, lay: Layout, s: MState, ws: Seq<u8>, rk: RK)
    requires
        ret_is(w.m, b, rk.n, rk.max), par_is_all(w.m, b, ws), ws.len() <= 6,
        b.arg_count == ws.len(), lay.ptrs == Seq::new((ws.len() + 1) as nat, |k: int| Seq::<u64>::empty()),
    ensures
        ret_mode(w.m, b.locals@[0].ty) is Some, ret_area(w, b, lay, s), cursor(w.m, b, b.arg_count as nat).1 == 0,
{
    reveal(par_is_all);
    lemma_ret(w.m, b, rk.n, rk.max);
    lemma_cursor(w.m, b, ws, rk.n, rk.max, ws.len());
}

proof fn lemma_witness_stack(img: Image, sym: u64, lay: Layout, s: MState)
    requires
        crate::mem_img::img_ok(img), s.mem == state0(img, sym).mem, s.wr == state0(img, sym).wr, lay.base == 0,
        lay.stk <= lay.rsp, lay.rsp + 8 <= u64::MAX, lay.rsp % 16 == 8, below(img, (lay.rsp - lay.stk) as u64),
    ensures stack_ok(img, lay, 0, s),
{
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    lemma_state0(img, sym);
    let lo = (lay.rsp - lay.stk) as u64;
    assert forall|k: int| 0 <= k < lay.stk implies s.wr.contains(#[trigger] wrap(lo + k)) by {
        let a = wrap(lo + k);
        assert(a == lo + k);
        assert(!hit(img, a));
    }
    assert forall|k: int| 0 <= k < lay.stk + 8 implies s.mem.dom().contains(#[trigger] wrap(lo + k)) by {
        assert(state0(img, sym).mem.dom().contains(wrap(lo + k)));
    }
}

/// No region is the callee's to write.
proof fn lemma_witness_owned(w: World, b: Body, lay: Layout, s: MState, ws: Seq<u8>, rk: RK, k: int)
    requires ret_is(w.m, b, rk.n, rk.max), 0 <= k <= ws.len(), b.arg_count == ws.len(), par_is_all(w.m, b, ws),
    ensures owned_ok(w, b, lay, 0, s, k),
{
    reveal(par_is_all);
    lemma_ret(w.m, b, rk.n, rk.max);
    if k < b.arg_count {
        assert(par_is(w.m, b, k, ws[k]));
        lemma_par(w.m, b, k, ws[k]);
    }
    assert(excl(w.m, b, lay.ptrs, k) is None);
}

proof fn lemma_witness_arg(w: World, b: Body, lay: Layout, s: MState, ws: Seq<u8>, rk: RK, vs: Seq<u64>, rsp: u64, v: Val, slot: Val, j: int)
    requires
        ret_is(w.m, b, rk.n, rk.max), 0 <= j < ws.len() <= 6, vs.len() == ws.len(), b.arg_count == ws.len(),
        forall|k: int| 0 <= k < ws.len() ==> par_is(w.m, b, k, #[trigger] ws[k]),
        v == Val::Int(vs[j] as u128), vs[j] < pow2(ws[j] as nat), s.gpr == gprs(rsp, vs), lay.ptrs[j] == Seq::<u64>::empty(),
    ensures arg_rep(w, b, lay, v, slot, j as nat, s),
{
    let wj = ws[j];
    assert(par_is(w.m, b, j, wj));
    lemma_par(w.m, b, j, wj);
    lemma_at(w.m, b, ws, rk.n, rk.max, j as nat);
    lemma_widths();
    let g = s.gpr[arg_reg(j as nat)];
    assert(g == vs[j]);
    let n = nbytes(wj) as u8;
    lemma_reg_le(g, n, n as nat, 0);
    assert(g < bmod(n));
    vstd::arithmetic::div_mod::lemma_small_mod(g as nat, bmod(n));
}

/// The values tried for every parameter, cut to its width.
fn x_vals(ws: &Vec<u8>, c: u64) -> (r: (Vec<CVal>, Vec<CVal>, Ghost<Seq<u64>>))
    requires forall|j: int| 0 <= j < ws@.len() ==> #[trigger] ws@[j] == 1 || ws@[j] == 8 || ws@[j] == 16 || ws@[j] == 32 || ws@[j] == 64,
    ensures
        r.0@.len() == ws@.len(), r.1@.len() == ws@.len(), r.2@.len() == ws@.len(),
        forall|j: int| 0 <= j < ws@.len() ==> cv(#[trigger] r.0@[j]) == Val::Int(r.2@[j] as u128) && r.2@[j] < pow2(ws@[j] as nat),
        forall|j: int| 0 <= j < ws@.len() ==> cv(#[trigger] r.1@[j]) is Unit,
{
    proof { lemma_widths(); }
    let mut args: Vec<CVal> = Vec::new();
    let mut slots: Vec<CVal> = Vec::new();
    let ghost mut vs: Seq<u64> = Seq::empty();
    let mut j: usize = 0;
    while j < ws.len()
        invariant
            forall|j: int| 0 <= j < ws@.len() ==> #[trigger] ws@[j] == 1 || ws@[j] == 8 || ws@[j] == 16 || ws@[j] == 32 || ws@[j] == 64,
            pow2(1) == 2, pow2(8) == 0x100, pow2(16) == 0x1_0000, pow2(32) == 0x1_0000_0000, pow2(64) == 0x1_0000_0000_0000_0000,
            j <= ws@.len(), args@.len() == j, slots@.len() == j, vs.len() == j,
            forall|k: int| 0 <= k < j ==> cv(#[trigger] args@[k]) == Val::Int(vs[k] as u128) && vs[k] < pow2(ws@[k] as nat),
            forall|k: int| 0 <= k < j ==> cv(#[trigger] slots@[k]) is Unit,
        decreases ws.len() - j,
    {
        let w = ws[j];
        let v: u64 = if w == 1 { c % 2 } else if w == 8 { c % 0x100 } else if w == 16 { c % 0x1_0000 } else if w == 32 { c % 0x1_0000_0000 } else { c };
        let a = CVal::Int(v as u128);
        let u = CVal::Unit;
        proof {
            lemma_cv(a);
            lemma_cv(u);
            vs = vs.push(v);
        }
        args.push(a);
        slots.push(u);
        j += 1;
    }
    (args, slots, Ghost(vs))
}

/// `insts[i]` is in the subset: `lower` accepts it as a root.
fn x_in_subset(m: &MirCrate, pol: &Policy, i: usize) -> (r: bool)
    ensures r ==> in_subset(*m, cpol(*pol), i as nat),
{
    if i >= m.insts.len() { return false; }
    let mut keys: Keys = Vec::new();
    let (p, infos) = match lower(m, pol, m.insts[i].key.as_slice(), &mut keys) { Ok(x) => x, Err(_) => return false };
    let mut g: usize = 0;
    while g < infos.len()
        invariant g <= infos@.len(), lowers(*m, *pol, m.insts@[i as int].key@, p, infos@), i < m.insts@.len(),
        decreases infos.len() - g,
    {
        if infos[g].inst == i {
            proof { theorem_lowers_in_subset(*m, *pol, m.insts@[i as int].key@, p, infos@, g as int); }
            return true;
        }
        g += 1;
    }
    false
}

/// The `k`th value tried.
fn x_try(k: usize) -> u64 {
    if k == 0 { 0 } else if k == 1 { 1 } else if k == 2 { 2 } else if k == 3 { 63 } else if k == 4 { 64 } else if k == 5 { 8 }
    else if k == 6 { 16 } else if k == 7 { 255 } else if k == 8 { 1024 } else { 0x1_0000 }
}

/// `insts[r.inst]` is in the subset, and some call of `r` completes: found by running the MIR on a few argument lists.
pub fn sat_row(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Row) -> (ok: bool)
    requires tabs_ok(*m, *tb),
    ensures ok ==> in_subset(*m, cpol(*pol), r.inst as nat) && forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) ==> #[trigger] entry_sat(w, *r),
{
    if !img_ok_x(img) { return false; }
    let (ws, rk) = match x_sig(m, tb, r.inst) { Some(x) => x, None => return false };
    let rsp = match x_rsp(img, r.stk) { Some(x) => x, None => return false };
    if !x_in_subset(m, pol, r.inst) { return false; }
    proof {
        let b = inst_body(*m, r.inst as nat)->Some_0;
        assert forall|j: int| 0 <= j < ws@.len() implies #[trigger] ws@[j] == 1 || ws@[j] == 8 || ws@[j] == 16 || ws@[j] == 32 || ws@[j] == 64 by {
            assert(par_is(*m, b, j, ws@[j]));
        }
    }
    let mut k: usize = 0;
    while k < 10
        invariant
            tabs_ok(*m, *tb), crate::mem_img::img_ok(*img), sig_is(*m, r.inst as nat, ws@, rk), in_subset(*m, cpol(*pol), r.inst as nat),
            r.stk <= rsp, rsp + 8 <= u64::MAX, rsp % 16 == 8, below(*img, (rsp - r.stk) as u64), k <= 10,
            forall|j: int| 0 <= j < ws@.len() ==> #[trigger] ws@[j] == 1 || ws@[j] == 8 || ws@[j] == 16 || ws@[j] == 32 || ws@[j] == 64,
        decreases 10 - k,
    {
        let (args, slots, Ghost(vs)) = x_vals(&ws, x_try(k));
        if x_wt_args(m, tb, r.inst, &args, &slots) {
            match mir_eval(m, tb, pol, r.inst, &args, &slots, 100_000) {
                Ev::Done(_, _) => {
                    proof {
                        let (a, sl) = (cvs(args@), cvs(slots@));
                        assert forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) implies #[trigger] entry_sat(w, *r) by {
                            let x = lemma_witness(w, *r, ws@, rk, vs, rsp, a, sl);
                            assert(entry(w, *r, x.0, x.1, a, sl, x.2));
                            assert(mir_out(w, *r, a, sl, 100_000) is Done);
                        }
                    }
                    return true;
                },
                _ => {},
            }
        }
        k += 1;
    }
    false
}

} // verus!
