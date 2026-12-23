//! The pipeline: the dump's bytes and the manifests in, the report's bytes out, with the
//! end-to-end theorems in its ensures (`report_sound`). The theorems are stated over the MIR
//! semantics (`ctmir::sem` under the manifests' call policy) with premises in MIR terms only:
//! - **CT** (`ct_mir`): a `root <path> ok` line means two completed runs of the root, on
//!   well-typed arguments that agree on the parameters the root's `checked` line does not list as
//!   secret, have the same trace and steps and agree on the outputs the line does not mark secret,
//!   unless the traces first differ at two declassify events (`theorem_ct` carried by
//!   `theorem_sim`); and no run on well-typed arguments meets UB or gets stuck (`crate::guard::never_ub`,
//!   `never_stuck`). Of a run that panics or never ends the line says that, and nothing of its trace.
//! - **Cost** (`cost_mir`): a `bounded <path> deg=<d> steps <= <text>` line means every completed
//!   run of the root on well-typed arguments takes at most `p` steps at its entry frame, `<text>`
//!   being `poly_text_spec(p)` (`theorem_cost` carried by `theorem_sim` and
//!   `lemma_entry_premises`), no run meets UB (`crate::guard::never_ub`), and every run on more fuel than that returns
//!   or panics (`crate::guard::ends_mir`, from `total_mir` and `crate::typed_x::stuck_ub`).
use crate::json::{bytes_eq, parse};
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
#[cfg(verus_keep_ghost)]
use crate::schema_fun::{dump_crate, lemma_dump_crate};
#[allow(unused_imports)]
use crate::json::*;
use crate::lower::{FnInfo, Reject};
use crate::lower_fn::{lower, lower_ctxs};
use crate::lower_term::Keys;
#[allow(unused_imports)]
use crate::mir::*;
use crate::policy::{decl_shape_exec, has_bytes, parse_manifests};
#[cfg(verus_keep_ghost)]
use crate::policy::{decl_spec, label_view};
#[allow(unused_imports)]
use crate::policy::*;
#[allow(unused_imports)]
use crate::rel::*;
use crate::schema::decode;
#[allow(unused_imports)]
use crate::schema::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::sim::*;
#[allow(unused_imports)]
use crate::sim_entry::*;
use crate::text::{checked_text, copy, dec, deg, has_nl, join_exec, poly_text, put, put_clean};
#[allow(unused_imports)]
use crate::text::*;
#[cfg(verus_keep_ghost)]
use ctcore::cost::{atom_val, atoms_val, cert_for, monos_val, poly_val, Atom, Cert, Mono, Poly};
#[cfg(verus_keep_ghost)]
use ctcore::ct::{diverge, ok_prog, val_rel, FnLab};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{nth, Frame, Res};
use ctcore::sem::Val;
use crate::eval_tab::{tabs, Tabs};
#[cfg(verus_keep_ghost)]
use crate::eval_tab::tabs_ok;
#[allow(unused_imports)]
use ctcore::syntax as c;
use vstd::prelude::*;

verus! {

pub enum Mode { Check, Cost, Selftest(Vec<u8> /* vectors file */), CostRel }

// ------------------------------------------------------------------ the end-to-end statements

/// The arguments and slots of two runs of `insts[i]` agree on what `lab` (one label per local:
/// the return, then the parameters) calls public: equal there, the same shape elsewhere. A
/// `&mut` parameter's argument is its slot.
pub open spec fn pub_agree(m: MirCrate, i: nat, lab: Seq<bool>, a1: Seq<Val>, a2: Seq<Val>, s1: Seq<Val>, s2: Seq<Val>) -> bool {
    let b = inst_body(m, i)->Some_0;
    forall|j: int| #![trigger a1[j], a2[j]] #![trigger s1[j], s2[j]] 0 <= j < b.arg_count ==>
        (!is_mut_ref(m, b.locals@[j + 1].ty) ==> val_rel(lab[1 + j], a1[j], a2[j])) && val_rel(lab[1 + j], s1[j], s2[j])
}

/// The outputs of two runs, the return local and the slots, agree on what `lab` calls public.
pub open spec fn out_agree_mir(lab: Seq<bool>, f1: Frame, f2: Frame) -> bool {
    &&& val_rel(lab[0], f1.locals[0], f2.locals[0])
    &&& f1.slots.len() == f2.slots.len()
    &&& forall|j: int| #![trigger f1.slots[j], f2.slots[j]] 0 <= j < f1.slots.len() ==> val_rel(lab[1 + j], f1.slots[j], f2.slots[j])
}

/// Two completed runs `x`, `y` (final frame, trace, steps): the same trace and steps and outputs
/// agreeing on `lab`'s public ones, or traces that first differ at two declassify events.
pub open spec fn ct_out(lab: Seq<bool>, x: (Frame, Seq<ctcore::sem::Event>, nat), y: (Frame, Seq<ctcore::sem::Event>, nat)) -> bool {
    (x.1 == y.1 && x.2 == y.2 && out_agree_mir(lab, x.0, y.0)) || diverge(x.1, y.1)
}

pub open spec fn ct_runs(lab: Seq<bool>, r1: Res, r2: Res) -> bool {
    r1 is Some && r2 is Some ==> ct_out(lab, r1->Some_0, r2->Some_0)
}

/// **CT over MIR**: two completed runs of `insts[i]`, each from its own fuel, on well-typed arguments
/// that agree on `lab`'s public parameters, leak the same trace, take the same steps and agree on
/// `lab`'s public outputs, or their traces first differ at two different declassify events.
pub open spec fn ct_mir(m: MirCrate, cp: CallPolicy, i: nat, lab: Seq<bool>) -> bool {
    forall|a1: Seq<Val>, a2: Seq<Val>, s1: Seq<Val>, s2: Seq<Val>, n1: nat, n2: nat|
        #![trigger mir_run_fn(m, cp, i, mir_entry(m, i, a1, s1), n1), mir_run_fn(m, cp, i, mir_entry(m, i, a2, s2), n2)]
        wt_args(m, i, a1, s1) && wt_args(m, i, a2, s2) && pub_agree(m, i, lab, a1, a2, s1, s2) ==>
            ct_runs(lab, mir_run_fn(m, cp, i, mir_entry(m, i, a1, s1), n1), mir_run_fn(m, cp, i, mir_entry(m, i, a2, s2), n2))
}

/// **Cost over MIR**: every completed run of `insts[i]` on well-typed arguments takes at most
/// `b`'s value at its entry frame in steps.
pub open spec fn cost_mir(m: MirCrate, cp: CallPolicy, i: nat, b: Poly) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| #![trigger mir_run_fn(m, cp, i, mir_entry(m, i, args, slots), fuel)]
        wt_args(m, i, args, slots) ==>
            (mir_run_fn(m, cp, i, mir_entry(m, i, args, slots), fuel) matches Some((f, t, n)) ==> n <= poly_val(mir_entry(m, i, args, slots), b))
}

/// **Termination over MIR**: a run of `insts[i]` on well-typed arguments, on more fuel than `b`'s value at its entry
/// frame, returns, panics or gets stuck (`Out::Stuck`): it neither runs out of fuel nor leaves the subset, so `cost_mir`
/// is not vacuous for want of a completed run except by a panic or a stuck state.
pub open spec fn total_mir(m: MirCrate, cp: CallPolicy, i: nat, b: Poly) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) && poly_val(mir_entry(m, i, args, slots), b) < fuel
        ==> #[trigger] run_ends(m, cp, i, args, slots, fuel)
}

/// The run of `insts[i]` from its entry frame at `fuel` returns, panics or gets stuck.
pub open spec fn run_ends(m: MirCrate, cp: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, fuel: nat) -> bool {
    let o = mir_run(m, cp, i, mir_entry(m, i, args, slots), fuel);
    o is Done || o is Panic || o is Stuck
}

/// **Relative cost over MIR** (design §6.3, Task 16 F2): every completed run of `insts[i]` on well-typed arguments takes
/// at most `k1 · T + k0` steps, `T` the run's ticks (`max(k, 1)` summed over its `tick(_, k)` calls), and holds at most
/// one `Mint` event.
pub open spec fn cost_rel_mir(m: MirCrate, cp: CallPolicy, i: nat, k1: nat, k0: nat) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| #![trigger mir_run_fn(m, cp, i, mir_entry(m, i, args, slots), fuel)]
        wt_args(m, i, args, slots) ==>
            (mir_run_fn(m, cp, i, mir_entry(m, i, args, slots), fuel) matches Some((f, t, n))
                ==> n <= k1 * ctcore::cost_rel::ticks(t) + k0 && ctcore::cost_rel::mints(t) <= 1)
}

/// `cost-rel <path> k1=<k1> k0=<k0>`, as the report prints it.
pub open spec fn cost_rel_line(path: Seq<u8>, k1: nat, k0: nat) -> Seq<u8> {
    b"cost-rel "@ + path + b" k1="@ + digits(k1) + b" k0="@ + digits(k0) + seq![10u8]
}

/// What a `cost-rel ..` line claims: `cost_rel_mir` for the root `insts[i]` of `path`.
pub open spec fn cost_rel_ok(m: MirCrate, pol: Policy, l: Seq<u8>) -> bool {
    exists|path: Seq<u8>, i: nat, k1: nat, k0: nat| #![trigger root_of(m, path, i), cost_rel_mir(m, cpol(pol), i, k1, k0)]
        root_of(m, path, i) && inst_body(m, i) is Some && cost_rel_mir(m, cpol(pol), i, k1, k0)
        && l == cost_rel_line(path, k1, k0)
}

/// A MIR type whose core image is `Unit` (`lowers_ty`): `()`, `str` and `&str`, fn items,
/// closures, fn pointers and `!`, `vstd`'s `Ghost`/`Tracked`. Such a parameter takes no label.
pub open spec fn unit_ty(m: MirCrate, t: Ty) -> bool {
    match rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => ts@.len() == 0,
        Some(RigidTy::Str) => true,
        Some(RigidTy::Ref(_, q, _)) => rigid(m, q) matches Some(RigidTy::Str),
        Some(RigidTy::FnDef(_, _)) | Some(RigidTy::Closure(_, _)) | Some(RigidTy::FnPtr(_)) | Some(RigidTy::Never) => true,
        Some(RigidTy::Adt(_, _)) => adt_row(m, t) matches Some(a) && ghost_adt(a.name@),
        _ => false,
    }
}

/// Per parameter of `b`, whether it takes no label (`unit_ty`).
pub open spec fn ghost_params(m: MirCrate, b: Body) -> Seq<bool> { Seq::new(b.arg_count as nat, |j: int| unit_ty(m, b.locals@[j + 1].ty)) }

/// The first `label` line (as `policy_of` gives them) for `path`, from `k` on.
pub open spec fn label_at(ls: Seq<(Seq<u8>, Seq<Seq<u8>>, Seq<Seq<u8>>)>, path: Seq<u8>, k: nat) -> Option<(Seq<u8>, Seq<Seq<u8>>, Seq<Seq<u8>>)>
    decreases ls.len() - k,
{
    if k >= ls.len() { None } else if ls[k as int].0 == path { Some(ls[k as int]) } else { label_at(ls, path, k + 1) }
}

/// A `label` line as `ct::` attributes: `#[ct::secret(<secret,..>)]`, `#[ct::public(<public,..>)]`.
pub open spec fn label_attrs(sec: Seq<Seq<u8>>, pb: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    seq![b"#[ct::secret("@ + join(sec, b","@) + b")]"@, b"#[ct::public("@ + join(pb, b","@) + b")]"@]
}

/// The labels source of fn `path` with attributes `attrs`: its `label` line rendered as attributes,
/// or its attributes; `None` when it has both.
pub open spec fn attrs_src(ls: Seq<(Seq<u8>, Seq<Seq<u8>>, Seq<Seq<u8>>)>, path: Seq<u8>, attrs: Seq<Seq<u8>>) -> Option<Seq<Seq<u8>>> {
    match label_at(ls, path, 0) {
        Some(l) => if attrs.len() > 0 { None } else { Some(label_attrs(l.1, l.2)) },
        None => Some(attrs),
    }
}

/// The labels `insts[i]` declares (`decl_spec` of its attributes or `label` line).
pub open spec fn declared(m: MirCrate, pol: Policy, i: nat) -> Option<Option<Seq<bool>>> {
    let b = inst_body(m, i)->Some_0;
    match attrs_src(pol.labels@.map_values(|l: (Vec<u8>, Vec<Vec<u8>>, Vec<Vec<u8>>)| label_view(l)), fn_path(m, i), item_attrs(m, m.insts@[i as int].def)) {
        Some(src) => decl_spec(src, pnames(b), ghost_params(m, b)),
        None => None,
    }
}

/// What a `root <path> ok` line claims: `path` is `insts[i]`; some labels `lab` make the CT
/// theorem hold; every parameter the root's `ct::` attributes (or `label` line) declare secret is
/// secret in `lab`; such a parameter's shape is public only where `shapes_ok` says; and the report prints `lab` in
/// `i`'s `checked` line, with the `ct::secret_shape_public` parameters (which fixes the return's and the other
/// parameters' labels, conclusions of label inference); and no run of the root meets UB, gets stuck or leaves the
/// model, so `ct_mir` speaks of every run that ends without a panic.
pub open spec fn root_ok(m: MirCrate, pol: Policy, path: Seq<u8>, lines: Seq<Seq<u8>>) -> bool {
    exists|i: nat, lab: Seq<bool>| #![trigger root_of(m, path, i), ct_mir(m, cpol(pol), i, lab)]
        root_of(m, path, i) && inst_body(m, i) is Some && lab.len() > inst_body(m, i)->Some_0.arg_count
        && ct_mir(m, cpol(pol), i, lab) && crate::guard::never_ub(m, cpol(pol), i) && crate::guard::never_stuck(m, cpol(pol), i)
        && lines.contains(checked_line(fn_path(m, i), pnames(inst_body(m, i)->Some_0), lab, shape_declared(m, pol, i)))
        && secrets_in(declared(m, pol, i), lab) && shapes_ok(m, pol, i) && declass_listed(m, pol, i, lines)
}

/// Block `bb` of body `b` ends in a call of a declassify shim (`cpol(pol).declassify`, the calls `ctmir::sem` runs as
/// `Declass` events): a declassify call site.
pub open spec fn declass_at(m: MirCrate, pol: Policy, b: Body, bb: nat) -> bool {
    bb < b.blocks@.len() && match b.blocks@[bb as int].terminator.kind {
        TerminatorKind::Call { func, args: _, destination: _, target: Some(_), unwind: _ } =>
            callee_of(m, func) matches Some((j, _g)) && j < m.insts@.len() && cpol(pol).declassify.contains(m.insts@[j as int].key@),
        _ => false,
    }
}

/// `declassify <path> bb<k>`: the declassify call site ending block `k` of fn `path`'s MIR body.
pub open spec fn declass_line(path: Seq<u8>, bb: nat) -> Seq<u8> { b"declassify "@ + path + b" bb"@ + digits(bb) + seq![10u8] }

/// What a `declassify ..` line claims: `l` is the line of a declassify call site, block `bb` of `insts[j]`.
pub open spec fn declass_site(m: MirCrate, pol: Policy, j: nat, bb: nat, l: Seq<u8>) -> bool {
    inst_body(m, j) matches Some(b) && declass_at(m, pol, b, bb) && l == declass_line(fn_path(m, j), bb)
}

/// Instances `s` and blocks `rs(j)` of each: every block holds a terminator whose normal successors are blocks of
/// `rs(j)`, whose body callees and drop glue are in `s` (`succs_in`, `callees_in`, as `in_subset`), with the entry block
/// in `rs(j)`; and every declassify call site among them has its `declass_line` in `lines`.
pub open spec fn declass_closed(m: MirCrate, pol: Policy, s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, lines: Seq<Seq<u8>>) -> bool {
    forall|j: nat| #[trigger] s.contains(j) ==> (inst_body(m, j) matches Some(b) && rs(j).contains(0) && forall|bb: nat| #[trigger] rs(j).contains(bb)
        ==> bb < b.blocks@.len() && succs_in(b.blocks@[bb as int].terminator.kind, rs(j))
            && callees_in(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, s)
            && (declass_at(m, pol, b, bb) ==> lines.contains(declass_line(fn_path(m, j), bb))))
}

/// Every declassify call a run of `insts[i]` can make is listed (CTMIR-A2): a closed set of instances holding `i`
/// holds every block such a run enters, and each declassify call site among them has its line in `lines`.
pub open spec fn declass_listed(m: MirCrate, pol: Policy, i: nat, lines: Seq<Seq<u8>>) -> bool {
    exists|s: Set<nat>, rs: spec_fn(nat) -> Set<nat>| #[trigger] declass_closed(m, pol, s, rs, lines) && s.contains(i)
}

/// The parameters `insts[i]`'s `ct::secret_shape_public` attribute names, one entry per parameter.
pub open spec fn shape_declared(m: MirCrate, pol: Policy, i: nat) -> Seq<bool> {
    let b = inst_body(m, i)->Some_0;
    match attrs_src(pol.labels@.map_values(|l: (Vec<u8>, Vec<Vec<u8>>, Vec<Vec<u8>>)| label_view(l)), fn_path(m, i), item_attrs(m, m.insts@[i as int].def)) {
        Some(src) => shape_spec(src, pnames(b), ghost_params(m, b)),
        None => Seq::new(pnames(b).len(), |j: int| false),
    }
}

/// A type whose well-typed values `shape_eq` relates by their lengths alone: no enum with two or more variants and no
/// `&mut` anywhere in it. (A unit-like type's two value forms are one Rust value.)
pub open spec fn var_free(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Str | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_)
                | RigidTy::Closure(_, _) => true,
                RigidTy::Pat(base, _) => var_free(m, base, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> var_free(m, #[trigger] ts@[k], f),
                RigidTy::Array(e, _) => var_free(m, e, f),
                RigidTy::Slice(e) => var_free(m, e, f),
                RigidTy::Ref(_, p, mu) => mu is Not && var_free(m, p, f),
                RigidTy::Adt(_, _) => match vec_elem(m, t) {
                    Some(e) => var_free(m, e, f),
                    None => match adt_row(m, t) {
                        Some(a) => a.variants@.len() == 0 || (a.variants@.len() == 1
                            && forall|k: int| 0 <= k < a.variants@[0].fields@.len() ==> var_free(m, #[trigger] a.variants@[0].fields@[k], f)),
                        None => false,
                    },
                },
                _ => false,
            },
            None => false,
        }
    }
}

/// Parameter `j`'s value type: its type, or its pointee's for a `&mut` (whose argument is a slot).
pub open spec fn param_val_ty(m: MirCrate, b: Body, j: int) -> Ty {
    let t = b.locals@[j + 1].ty;
    if is_mut_ref(m, t) { rigid(m, t)->Some_0->Ref_1 } else { t }
}

/// D7 at the root's entry, made explicit (CTMIR-A1): `ct_mir` relates secret arguments by `shape_eq` (lengths, enum
/// variants), so every parameter declared secret, other than a `ct::secret_shape_public` one, has a `var_free` value
/// type: only its lengths are public.
pub open spec fn shapes_ok(m: MirCrate, pol: Policy, i: nat) -> bool {
    declared(m, pol, i) matches Some(Some(d)) && forall|j: int| 0 <= j < d.len() && #[trigger] d[j] && !shape_declared(m, pol, i)[j]
        ==> var_free(m, param_val_ty(m, inst_body(m, i)->Some_0, j), tfuel(m))
}

/// The labels were declared (`Some(Some(d))`), and each declared-secret parameter is secret in `lab`.
pub open spec fn secrets_in(dec: Option<Option<Seq<bool>>>, lab: Seq<bool>) -> bool {
    dec matches Some(Some(d)) && forall|j: int| 0 <= j < d.len() && #[trigger] d[j] ==> lab[1 + j]
}

/// What a `bounded ..` line claims: it is `bounded <path> deg=<d> steps <= <text>` for a root
/// `insts[i]` and a bound `b` with `<text> == poly_text_spec(b)` in the root's parameter names,
/// `<d> == deg_spec(b)`, the cost and termination theorems hold, a run gets stuck only by UB (`stuck_ub`) and meets none
/// (`never_ub`), so one on more fuel than `b` returns or panics (`ends_mir`).
pub open spec fn bounded_ok(m: MirCrate, pol: Policy, l: Seq<u8>) -> bool {
    exists|path: Seq<u8>, i: nat, b: Poly| #![trigger root_of(m, path, i), cost_mir(m, cpol(pol), i, b)]
        root_of(m, path, i) && inst_body(m, i) is Some && cost_mir(m, cpol(pol), i, b) && total_mir(m, cpol(pol), i, b)
        && crate::typed_x::stuck_ub(m, cpol(pol), i) && crate::guard::never_ub(m, cpol(pol), i) && crate::guard::ends_mir(m, cpol(pol), i, b) && l == bounded_line(path, deg_spec(b), poly_text_spec(b, pnames(inst_body(m, i)->Some_0)))
}

/// A line's first word is one of the report's: `root`, `bounded`, `reject`, `checked`,
/// `declassify`, `site`, `none`, `cost-rel`, or the selftest's `pass`, `fail`.
pub open spec fn line_kind(l: Seq<u8>) -> bool {
    starts(l, b"root "@) || starts(l, b"bounded "@) || starts(l, b"reject "@) || starts(l, b"checked "@)
        || starts(l, b"declassify "@) || starts(l, b"none "@) || starts(l, b"pass "@) || starts(l, b"fail "@)
        || starts(l, b"cost-rel "@) || starts(l, b"site "@)
}

/// What a selftest `pass ..` line claims (addendum decision 4): for some root `insts[i]` of the
/// path and well-typed arguments, the MIR run at `FUEL` completes in the printed steps
/// (`pass <path> steps=<n>`) or panics (`pass <path> panic`).
pub open spec fn pass_ok(m: MirCrate, pol: Policy, l: Seq<u8>) -> bool {
    exists|path: Seq<u8>, i: nat, args: Seq<Val>, slots: Seq<Val>, n: nat|
        #![trigger root_of(m, path, i), wt_args(m, i, args, slots), pass_steps_line(path, n)]
        root_of(m, path, i) && wt_args(m, i, args, slots) && {
            let o = mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat);
            (l == pass_steps_line(path, n) && (o matches Out::Done(_, _, k) && k == n))
            || (l == pass_panic_line(path) && o is Panic)
        }
}

/// `pass <path> steps=<n>`, as the report prints it.
pub open spec fn pass_steps_line(path: Seq<u8>, n: nat) -> Seq<u8> { clean(b"pass "@ + path + b" steps="@ + digits(n)) + seq![10u8] }

/// `pass <path> panic`, as the report prints it.
pub open spec fn pass_panic_line(path: Seq<u8>) -> Seq<u8> { clean(b"pass "@ + path + b" panic"@) + seq![10u8] }

/// One report line (`lines` is the whole report): a text without `\n`, then `\n`; a line starting `root ` is a `root <path> ok`
/// line whose claim holds, one starting `bounded ` is a `bounded` line whose claim holds, one
/// starting `pass ` is a selftest `pass` line whose claim holds, and one starting `declassify ` names a declassify call
/// site (`declass_site`; with `root_ok`'s `declass_listed`, the report lists every declassify call an ok root's run
/// can make). Every other line (`reject`, `checked`, `site`, `none`, `fail`) is informational.
pub open spec fn line_ok(m: MirCrate, pol: Policy, l: Seq<u8>, lines: Seq<Seq<u8>>) -> bool {
    &&& l.len() > 0 && l.last() == 10u8 && no_nl(l.drop_last()) && line_kind(l)
    &&& starts(l, b"root "@) ==> exists|path: Seq<u8>| l == root_line(path) && #[trigger] root_ok(m, pol, path, lines)
    &&& starts(l, b"bounded "@) ==> bounded_ok(m, pol, l)
    &&& starts(l, b"pass "@) ==> pass_ok(m, pol, l)
    &&& starts(l, b"cost-rel "@) ==> cost_rel_ok(m, pol, l)
    &&& starts(l, b"declassify "@) ==> exists|j: nat, bb: nat| #[trigger] declass_site(m, pol, j, bb, l)
}

/// **The report is sound.**
/// - The dump is `print(j)` of a JSON value `j`, and `j` is the only one: any `j2` that prints
///   the dump is `j` up to views (`jeq`; `print` is injective, `json_inj::theorem_print_injective`).
/// - `j` decodes (by the schema spec `decode_crate`) to a crate `m0`, the only one: any crate that a value printing the
///   dump decodes to is `m0` up to views (`dump_crate`; `schema_fun::theorem_dump_crate`); and `m`, which the lines are
///   about, is `m0` with its boxes' contents reached without pointers (`unbox::unboxed`, part of the MIR model).
/// - The manifests say policy `pol` (`policy_of`, determined by the bytes).
/// - The report is a sequence of lines, each `line_ok`. A line holds no `\n` before its last byte,
///   so the lines are the report's `\n`-terminated pieces. A `declassify` line occurs once, so each declassify
///   call site has one entry.
///
/// (`mode` names the run; the claims do not depend on it.)
pub open spec fn report_sound(dump: Seq<u8>, manifests: Seq<Vec<u8>>, mode: Mode, out: Seq<u8>) -> bool {
    exists|j: Json, m: MirCrate, pol: Policy, lines: Seq<Seq<u8>>|
        print(j) == dump && (forall|j2: Json| #[trigger] print(j2) == dump ==> jeq(j2, j))
        && read_as(dump, j, m) && policy_of(views(manifests), pol) && out == lines.flatten()
        && forall|k: int| 0 <= k < lines.len() ==> line_ok(m, pol, #[trigger] lines[k], lines)
        && decl_once(lines)
}

/// `m` is what the analysis reads in the dump `print(j)`.
pub open spec fn read_as(dump: Seq<u8>, j: Json, m: MirCrate) -> bool {
    exists|m0: MirCrate| #[trigger] decode_crate(j, m0) && dump_crate(dump, m0) && crate::unbox::unboxed(m0, m)
}

/// No `declassify` line occurs twice in `ls`.
pub open spec fn decl_once(ls: Seq<Seq<u8>>) -> bool {
    forall|k1: int, k2: int| #![trigger ls[k1], ls[k2]] 0 <= k1 < ls.len() && 0 <= k2 < ls.len() && k1 != k2
        && starts(ls[k1], b"declassify "@) ==> ls[k1] != ls[k2]
}

// ------------------------------------------------------------------ the end-to-end theorems

/// The root's image has the root's parameters, and its `Mut` locals are the root's `&mut` ones.
proof fn lemma_root_shape(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>)
    requires lowers(m, pol, root, p, infos),
    ensures ({
        let i = infos[0].inst as nat;
        let b = inst_body(m, i)->Some_0;
        let cb = p.fns@[0];
        &&& p.fns@.len() >= 1 && inst_body(m, i) is Some && root_of(m, root, i)
        &&& cb.nargs == b.arg_count && b.arg_count < b.locals@.len() && b.locals@.len() <= cb.locals@.len()
        &&& forall|k: int| 0 <= k < b.locals@.len() ==> (#[trigger] cb.locals@[k] is Mut) == is_mut_ref(m, b.locals@[k].ty)
        &&& info_ok(m, infos[0], 0)
    }),
{
    let rs = choose|rs: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, rs);
    let i = infos[0].inst as nat;
    assert(lowers_body(m, pol, ords(infos), i, p.fns@[0], rs[0]));
    assert(info_ok(m, infos[0], 0));
    let b = inst_body(m, i)->Some_0;
    let cb = p.fns@[0];
    assert(sig_ok(m, b));
    assert forall|k: int| 0 <= k < b.locals@.len() implies (#[trigger] cb.locals@[k] is Mut) == is_mut_ref(m, b.locals@[k].ty) by {
        assert(lowers_ty(m, b.locals@[k].ty, cb.locals@[k], tyf()));
        lemma_lowers_ty_mut(m, b.locals@[k].ty, cb.locals@[k], tyf());
    }
}

/// The core image of a type is `Unit` exactly when the type is `unit_ty`.
pub proof fn lemma_unit_ty(m: MirCrate, t: Ty, ct: c::Ty, fuel: nat)
    requires lowers_ty(m, t, ct, fuel),
    ensures (ct is Unit) == unit_ty(m, t),
{
    if rigid(m, t) matches Some(RigidTy::Adt(_, _)) {
        assert(lowers_adt_ty(m, t, ct, (fuel - 1) as nat));
    }
}

/// The root's image's parameter locals are `Unit` exactly at `ghost_params`.
proof fn lemma_root_ghost(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>)
    requires lowers(m, pol, root, p, infos),
    ensures ({
        let b = inst_body(m, infos[0].inst as nat)->Some_0;
        forall|j: int| 0 <= j < b.arg_count ==> (#[trigger] p.fns@[0].locals@[j + 1] is Unit) == ghost_params(m, b)[j]
    }),
{
    let rs = choose|rs: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, rs);
    let i = infos[0].inst as nat;
    assert(lowers_body(m, pol, ords(infos), i, p.fns@[0], rs[0]));
    let b = inst_body(m, i)->Some_0;
    let cb = p.fns@[0];
    assert(sig_ok(m, b));
    assert forall|j: int| 0 <= j < b.arg_count implies (#[trigger] cb.locals@[j + 1] is Unit) == ghost_params(m, b)[j] by {
        assert(lowers_ty(m, b.locals@[j + 1].ty, cb.locals@[j + 1], tyf()));
        lemma_unit_ty(m, b.locals@[j + 1].ty, cb.locals@[j + 1], tyf());
    }
}

/// **The CT theorem over MIR** for a translated root whose image `check_program` accepted with
/// labels `ls`: `ct_mir` with the root's labels.
pub proof fn theorem_ct_mir(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls),
    ensures ct_mir(m, cpol(pol), infos[0].inst as nat, ls[0].locals@),
{
    let i = infos[0].inst as nat;
    let lab = ls[0].locals@;
    lemma_root_shape(m, pol, root, p, infos);
    assert forall|a1: Seq<Val>, a2: Seq<Val>, s1: Seq<Val>, s2: Seq<Val>, n1: nat, n2: nat|
        wt_args(m, i, a1, s1) && wt_args(m, i, a2, s2) && pub_agree(m, i, lab, a1, a2, s1, s2) implies
            #[trigger] ct_runs(lab, mir_run_fn(m, cpol(pol), i, mir_entry(m, i, a1, s1), n1), mir_run_fn(m, cpol(pol), i, mir_entry(m, i, a2, s2), n2)) by {
        let n = if n1 <= n2 { n2 } else { n1 };
        lemma_ct_pair(m, pol, root, p, infos, ls, a1, a2, s1, s2, n);
        lemma_ct_fuels(m, cpol(pol), i, lab, mir_entry(m, i, a1, s1), mir_entry(m, i, a2, s2), n1, n2, n);
    }
}

/// `ct_runs` at a common fuel gives it at any two smaller ones: a completed run is the same run on more fuel.
proof fn lemma_ct_fuels(m: MirCrate, cp: CallPolicy, i: nat, lab: Seq<bool>, e1: Frame, e2: Frame, n1: nat, n2: nat, n: nat)
    requires n1 <= n, n2 <= n, ct_runs(lab, mir_run_fn(m, cp, i, e1, n), mir_run_fn(m, cp, i, e2, n)),
    ensures ct_runs(lab, mir_run_fn(m, cp, i, e1, n1), mir_run_fn(m, cp, i, e2, n2)),
{
    hide(mir_run_fn);
    hide(ct_runs);
    if mir_run_fn(m, cp, i, e1, n1) is Some && mir_run_fn(m, cp, i, e2, n2) is Some {
        crate::fuel::lemma_mir_run_fn_fuel(m, cp, i, e1, n1, n);
        crate::fuel::lemma_mir_run_fn_fuel(m, cp, i, e2, n2, n);
    } else {
        lemma_ct_none(lab, mir_run_fn(m, cp, i, e1, n1), mir_run_fn(m, cp, i, e2, n2));
    }
}

/// Core's run `c` matches the completed MIR run `x`: the same trace and steps, the same return
/// local and slots.
pub open spec fn core_rel(x: (Frame, Seq<ctcore::sem::Event>, nat), c: Res) -> bool {
    c is Some && c->Some_0.1 == x.1 && c->Some_0.2 == x.2 && x.0.locals[0] == nth(c->Some_0.0.locals, 0) && x.0.slots == c->Some_0.0.slots
}

/// A completed MIR run of the root is core's run of its image (`core_rel`); and the arguments meet
/// core's entry premises.
proof fn lemma_run_rel(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, args: Seq<Val>, slots: Seq<Val>, fuel: nat)
    requires lowers(m, pol, root, p, infos), wt_args(m, infos[0].inst as nat, args, slots),
    ensures
        ctcore::cost::entry_plc(p, 0, args, slots),
        ({ let r = mir_run_fn(m, cpol(pol), infos[0].inst as nat, mir_entry(m, infos[0].inst as nat, args, slots), fuel);
           r is Some ==> core_rel(r->Some_0, ctcore::sem::run_fn(p, 0, ctcore::sem::init_entry(p, 0, args, slots), fuel)) }),
{
    lemma_root_shape(m, pol, root, p, infos);
    theorem_sim(m, pol, root, p, infos, 0, args, slots, fuel);
    lemma_entry_premises(m, pol, root, p, infos, 0, args, slots);
}

/// `pub_agree` is core's `args_agree` for the root's image.
proof fn lemma_args_agree(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    a1: Seq<Val>, a2: Seq<Val>, s1: Seq<Val>, s2: Seq<Val>)
    requires lowers(m, pol, root, p, infos), ls.len() >= 1, ls[0].locals@.len() == p.fns@[0].locals@.len(),
        wt_args(m, infos[0].inst as nat, a1, s1), wt_args(m, infos[0].inst as nat, a2, s2),
        ctcore::cost::entry_plc(p, 0, a1, s1), ctcore::cost::entry_plc(p, 0, a2, s2),
        pub_agree(m, infos[0].inst as nat, ls[0].locals@, a1, a2, s1, s2),
    ensures ctcore::ct::args_agree(p, ls, 0, a1, a2, s1, s2),
{
    lemma_root_shape(m, pol, root, p, infos);
    let cb = p.fns@[0];
    assert forall|j: int| 0 <= j < cb.nargs && !(cb.locals@[1 + j] is Mut) implies
        val_rel(ctcore::ct::lab(ls[0], (1 + j) as nat), #[trigger] a1[j], a2[j]) && ctcore::ct::no_mut(a1[j]) && ctcore::ct::no_mut(a2[j]) by {
        assert(cb.locals@[1 + j] == cb.locals@[j + 1]);
    }
}

proof fn lemma_ls0(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls),
    ensures ls.len() >= 1 && p.fns@.len() >= 1 && ls[0].locals@.len() == p.fns@[0].locals@.len(),
{
    lemma_root_shape(m, pol, root, p, infos);
    assert(ctcore::ct::ok_body(p, ls, 0nat));
}

/// `theorem_ct` for the root's image, its conclusion read on the MIR runs `x`, `y` (`core_rel`).
proof fn lemma_core_ct(p: c::Program, ls: Seq<FnLab>, a1: Seq<Val>, a2: Seq<Val>, s1: Seq<Val>, s2: Seq<Val>, fuel: nat,
    x: (Frame, Seq<ctcore::sem::Event>, nat), y: (Frame, Seq<ctcore::sem::Event>, nat))
    requires ok_prog(p, ls), p.fns@.len() >= 1, ctcore::ct::args_agree(p, ls, 0, a1, a2, s1, s2),
        core_rel(x, ctcore::sem::run_fn(p, 0, ctcore::sem::init_entry(p, 0, a1, s1), fuel)),
        core_rel(y, ctcore::sem::run_fn(p, 0, ctcore::sem::init_entry(p, 0, a2, s2), fuel)),
    ensures ct_out(ls[0].locals@, x, y),
{
    ctcore::ni::theorem_ct(p, ls, 0, a1, a2, s1, s2, fuel);
}

proof fn lemma_ct_pair(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    a1: Seq<Val>, a2: Seq<Val>, s1: Seq<Val>, s2: Seq<Val>, fuel: nat)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls),
        wt_args(m, infos[0].inst as nat, a1, s1), wt_args(m, infos[0].inst as nat, a2, s2),
        pub_agree(m, infos[0].inst as nat, ls[0].locals@, a1, a2, s1, s2),
    ensures ({
        let i = infos[0].inst as nat;
        ct_runs(ls[0].locals@, mir_run_fn(m, cpol(pol), i, mir_entry(m, i, a1, s1), fuel), mir_run_fn(m, cpol(pol), i, mir_entry(m, i, a2, s2), fuel))
    }),
{
    hide(lowers);
    hide(wt_args);
    hide(pub_agree);
    hide(mir_run_fn);
    hide(mir_entry);
    hide(ok_prog);
    hide(ctcore::sem::run_fn);
    hide(ctcore::sem::init_entry);
    hide(ctcore::ct::args_agree);
    hide(ctcore::cost::entry_plc);
    hide(ct_out);
    hide(core_rel);
    let i = infos[0].inst as nat;
    let r1 = mir_run_fn(m, cpol(pol), i, mir_entry(m, i, a1, s1), fuel);
    let r2 = mir_run_fn(m, cpol(pol), i, mir_entry(m, i, a2, s2), fuel);
    if r1 is Some && r2 is Some {
        lemma_run_rel(m, pol, root, p, infos, a1, s1, fuel);
        lemma_run_rel(m, pol, root, p, infos, a2, s2, fuel);
        lemma_ls0(m, pol, root, p, infos, ls);
        lemma_args_agree(m, pol, root, p, infos, ls, a1, a2, s1, s2);
        lemma_core_ct(p, ls, a1, a2, s1, s2, fuel, r1->Some_0, r2->Some_0);
        lemma_ct_some(ls[0].locals@, r1, r2);
    } else {
        lemma_ct_none(ls[0].locals@, r1, r2);
    }
}

proof fn lemma_ct_some(lab: Seq<bool>, r1: Res, r2: Res)
    requires r1 is Some && r2 is Some, ct_out(lab, r1->Some_0, r2->Some_0),
    ensures ct_runs(lab, r1, r2),
{}

proof fn lemma_ct_none(lab: Seq<bool>, r1: Res, r2: Res)
    requires !(r1 is Some && r2 is Some),
    ensures ct_runs(lab, r1, r2),
{}

/// `b`'s value is the same at two frames with the same locals (as `nth` reads them) and slots.
proof fn lemma_atom_same(f1: Frame, f2: Frame, a: Atom)
    requires f1.slots == f2.slots, forall|x: nat| #[trigger] nth(f1.locals, x) == nth(f2.locals, x),
    ensures atom_val(f1, a) == atom_val(f2, a),
    decreases a,
{
    match a {
        Atom::Gap(x, y) => { lemma_atom_same(f1, f2, *x); lemma_atom_same(f1, f2, *y); },
        Atom::Len(x) => { assert(nth(f1.locals, x as nat) == nth(f2.locals, x as nat)); },
        Atom::Elems(x) => {
            assert(nth(f1.locals, x as nat) == nth(f2.locals, x as nat));
            ctcore::cost::lemma_elems_n(f1, nth(f1.locals, x as nat));
            ctcore::cost::lemma_elems_n(f2, nth(f2.locals, x as nat));
        },
        Atom::Val(x, _) => { assert(nth(f1.locals, x as nat) == nth(f2.locals, x as nat)); },
        _ => {},
    }
}

proof fn lemma_atoms_same(f1: Frame, f2: Frame, s: Seq<Atom>)
    requires f1.slots == f2.slots, forall|x: nat| #[trigger] nth(f1.locals, x) == nth(f2.locals, x),
    ensures atoms_val(f1, s) == atoms_val(f2, s),
    decreases s.len(),
{
    if s.len() > 0 { lemma_atom_same(f1, f2, s[0]); lemma_atoms_same(f1, f2, s.drop_first()); }
}

proof fn lemma_monos_same(f1: Frame, f2: Frame, s: Seq<Mono>)
    requires f1.slots == f2.slots, forall|x: nat| #[trigger] nth(f1.locals, x) == nth(f2.locals, x),
    ensures monos_val(f1, s) == monos_val(f2, s),
    decreases s.len(),
{
    if s.len() > 0 { lemma_atoms_same(f1, f2, s[0].atoms@); lemma_monos_same(f1, f2, s.drop_first()); }
}

/// **The cost theorem over MIR** for a translated root whose image `check_program` accepted and
/// whose summary `b` `analyze` certified.
pub proof fn theorem_cost_mir(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    certs: Seq<Cert>, sums: Seq<Option<Poly>>, b: Poly)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[0] == Some(b), forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_for(p, g as nat, certs[g], sums),
    ensures cost_mir(m, cpol(pol), infos[0].inst as nat, b),
{
    let i = infos[0].inst as nat;
    assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) implies
        (#[trigger] mir_run_fn(m, cpol(pol), i, mir_entry(m, i, args, slots), fuel) matches Some((f, t, n)) ==> n <= poly_val(mir_entry(m, i, args, slots), b)) by {
        lemma_cost_run(m, pol, root, p, infos, ls, certs, sums, b, args, slots, fuel);
    }
}

proof fn lemma_cost_run(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    certs: Seq<Cert>, sums: Seq<Option<Poly>>, b: Poly, args: Seq<Val>, slots: Seq<Val>, fuel: nat)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[0] == Some(b), forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> cert_for(p, g as nat, certs[g], sums),
        wt_args(m, infos[0].inst as nat, args, slots),
    ensures ({
        let i = infos[0].inst as nat;
        mir_run_fn(m, cpol(pol), i, mir_entry(m, i, args, slots), fuel) matches Some((f, t, n)) ==> n <= poly_val(mir_entry(m, i, args, slots), b)
    }),
{
    let i = infos[0].inst as nat;
    let r = mir_run_fn(m, cpol(pol), i, mir_entry(m, i, args, slots), fuel);
    if r is Some {
        lemma_root_shape(m, pol, root, p, infos);
        theorem_sim(m, pol, root, p, infos, 0, args, slots, fuel);
        lemma_entry_premises(m, pol, root, p, infos, 0, args, slots);
        ctcore::cost::theorem_cost(p, ls, certs, sums, 0, args, slots, fuel, b);
        lemma_entry_poly(m, pol, root, p, infos, b, args, slots);
    }
}

/// `b`'s value at the root's MIR entry frame is its value at core's.
pub proof fn lemma_entry_poly(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, b: Poly, args: Seq<Val>, slots: Seq<Val>)
    requires lowers(m, pol, root, p, infos), wt_args(m, infos[0].inst as nat, args, slots),
    ensures poly_val(mir_entry(m, infos[0].inst as nat, args, slots), b) == poly_val(ctcore::sem::init_entry(p, 0, args, slots), b),
{
    let i = infos[0].inst as nat;
    let rs = choose|rs: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, rs);
    lemma_entry(m, pol, ords(infos), i, p, 0, rs[0], args, slots);
    let fm = mir_entry(m, i, args, slots);
    let fc = ctcore::sem::init_entry(p, 0, args, slots);
    let bm = inst_body(m, i)->Some_0;
    assert forall|x: nat| #[trigger] nth(fm.locals, x) == nth(fc.locals, x) by {
        if x < fm.locals.len() { assert(fm.locals[x as int] == fc.locals[x as int]); }
    }
    lemma_monos_same(fm, fc, b.monos@);
}

// ------------------------------------------------------------------ the report's lines, exec

pub open spec fn acc_ok(m: MirCrate, pol: Policy, a: Seq<Vec<u8>>) -> bool {
    forall|k: int| 0 <= k < a.len() ==> line_ok(m, pol, #[trigger] a[k]@, views(a))
}

proof fn lemma_line_mono(m: MirCrate, pol: Policy, l: Seq<u8>, s1: Seq<Seq<u8>>, s2: Seq<Seq<u8>>)
    requires line_ok(m, pol, l, s1), forall|y: Seq<u8>| s1.contains(y) ==> s2.contains(y),
    ensures line_ok(m, pol, l, s2),
{
    if starts(l, b"root "@) {
        let path = choose|path: Seq<u8>| l == root_line(path) && #[trigger] root_ok(m, pol, path, s1);
        let (i, lab) = choose|i: nat, lab: Seq<bool>| #![trigger root_of(m, path, i), ct_mir(m, cpol(pol), i, lab)]
            root_of(m, path, i) && inst_body(m, i) is Some && lab.len() > inst_body(m, i)->Some_0.arg_count
            && ct_mir(m, cpol(pol), i, lab)
            && s1.contains(checked_line(fn_path(m, i), pnames(inst_body(m, i)->Some_0), lab, shape_declared(m, pol, i)))
            && secrets_in(declared(m, pol, i), lab) && shapes_ok(m, pol, i) && declass_listed(m, pol, i, s1);
        lemma_declass_mono(m, pol, i, s1, s2);
        assert(root_ok(m, pol, path, s2));
    }
}

/// `declass_listed` holds for any lines holding the ones it held for.
proof fn lemma_declass_mono(m: MirCrate, pol: Policy, i: nat, s1: Seq<Seq<u8>>, s2: Seq<Seq<u8>>)
    requires declass_listed(m, pol, i, s1), forall|y: Seq<u8>| s1.contains(y) ==> s2.contains(y),
    ensures declass_listed(m, pol, i, s2),
{
    let (s, rs) = choose|s: Set<nat>, rs: spec_fn(nat) -> Set<nat>| #[trigger] declass_closed(m, pol, s, rs, s1) && s.contains(i);
    assert(declass_closed(m, pol, s, rs, s2));
}

pub proof fn lemma_acc_mono(m: MirCrate, pol: Policy, a: Seq<Vec<u8>>, x: Vec<u8>)
    requires acc_ok(m, pol, a), line_ok(m, pol, x@, views(a.push(x))),
    ensures acc_ok(m, pol, a.push(x)),
{
    let b = a.push(x);
    assert(views(b) =~= views(a).push(x@));
    assert forall|y: Seq<u8>| views(a).contains(y) implies views(b).contains(y) by {
        let k = choose|k: int| 0 <= k < views(a).len() && views(a)[k] == y;
        assert(views(b)[k] == y);
    }
    assert forall|k: int| 0 <= k < b.len() implies line_ok(m, pol, #[trigger] b[k]@, views(b)) by {
        if k < a.len() { assert(b[k] == a[k]); lemma_line_mono(m, pol, a[k]@, views(a), views(b)); }
    }
}

pub fn kind_ok(l: &Vec<u8>) -> (r: bool)
    ensures r == line_kind(l@),
{
    crate::policy::starts_pub(l, b"root ") || crate::policy::starts_pub(l, b"bounded ") || crate::policy::starts_pub(l, b"reject ")
        || crate::policy::starts_pub(l, b"checked ") || crate::policy::starts_pub(l, b"declassify ") || crate::policy::starts_pub(l, b"none ")
        || crate::policy::starts_pub(l, b"pass ") || crate::policy::starts_pub(l, b"fail ")
        || crate::policy::starts_pub(l, b"cost-rel ") || crate::policy::starts_pub(l, b"site ")
}

/// `l` (with its last `\n`) is not one of the claim lines.
fn no_claim(l: &Vec<u8>) -> (r: bool)
    ensures r == (!starts(l@, b"root "@) && !starts(l@, b"bounded "@) && !starts(l@, b"pass "@) && !starts(l@, b"cost-rel "@)
        && !starts(l@, b"declassify "@)),
{
    !crate::policy::starts_pub(l, b"root ") && !crate::policy::starts_pub(l, b"bounded ") && !crate::policy::starts_pub(l, b"pass ")
        && !crate::policy::starts_pub(l, b"cost-rel ") && !crate::policy::starts_pub(l, b"declassify ")
}

/// Adds the informational line `clean(body)` + `\n`.
pub fn info(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, acc: &mut Vec<Vec<u8>>, body: &[u8]) -> (r: Result<(), Vec<u8>>)
    requires acc_ok(m, pol, old(acc)@),
    ensures r is Ok ==> acc_ok(m, pol, final(acc)@) && forall|y: Seq<u8>| views(old(acc)@).contains(y) ==> views(final(acc)@).contains(y),
{
    let mut l = Vec::new();
    put_clean(&mut l, body);
    let ghost c = l@;
    l.push(10u8);
    if !no_claim(&l) || !kind_ok(&l) { return Err(cat(b"report line looks like a claim or has no known kind: ", body)); }
    proof {
        lemma_clean_no_nl(body@);
        assert(l@.drop_last() =~= c);
        lemma_acc_mono(m, pol, old(acc)@, l);
    }
    let ghost a0 = acc@;
    acc.push(l);
    proof { lemma_sub_push(a0, acc@.last()); assert(acc@ == a0.push(acc@.last())); }
    Ok(())
}

pub proof fn lemma_sub_push(a: Seq<Vec<u8>>, x: Vec<u8>)
    ensures forall|y: Seq<u8>| views(a).contains(y) ==> views(a.push(x)).contains(y), views(a.push(x)).contains(x@),
{
    assert(views(a.push(x)) =~= views(a).push(x@));
    assert(views(a.push(x))[a.len() as int] == x@);
    assert forall|y: Seq<u8>| views(a).contains(y) implies views(a.push(x)).contains(y) by {
        let k = choose|k: int| 0 <= k < views(a).len() && views(a)[k] == y;
        assert(views(a.push(x))[k] == y);
    }
}

fn copy_slice(a: &[u8]) -> Vec<u8> { cat(a, b"") }

pub fn cat(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut e = Vec::new();
    put(&mut e, a);
    put(&mut e, b);
    e
}

/// A translation reject's text, as the old driver's `tr_text`.
fn tr_text(e: &Reject) -> Vec<u8> {
    let mut t = Vec::new();
    match e {
        Reject::Unsupported { path, what, site } => {
            put(&mut t, b"Unsupported "); put(&mut t, site.as_slice()); put(&mut t, b" "); put(&mut t, path.as_slice());
            put(&mut t, b": "); put(&mut t, what.as_slice());
        },
        Reject::Unresolved { path, callee, site } => {
            put(&mut t, b"Unresolved "); put(&mut t, site.as_slice()); put(&mut t, b" "); put(&mut t, path.as_slice());
            put(&mut t, b" calls "); put(&mut t, callee.as_slice());
        },
        Reject::Attr { path, msg } => { put(&mut t, b"Attr "); put(&mut t, path.as_slice()); put(&mut t, b": "); put(&mut t, msg.as_slice()); },
        Reject::Root { path, msg } => { put(&mut t, b"Root "); put(&mut t, path.as_slice()); put(&mut t, b": "); put(&mut t, msg.as_slice()); },
    }
    t
}

fn kind_text(k: &ctcore::RejectKind) -> &'static [u8] {
    match k {
        ctcore::RejectKind::SecretSwitch => b"SecretSwitch",
        ctcore::RejectKind::SecretAssert => b"SecretAssert",
        ctcore::RejectKind::SecretIndex => b"SecretIndex",
        ctcore::RejectKind::SecretDivOperand => b"SecretDivOperand",
        ctcore::RejectKind::SecretShift => b"SecretShift",
        ctcore::RejectKind::SecretAlloc => b"SecretAlloc",
        ctcore::RejectKind::SecretRange => b"SecretRange",
        ctcore::RejectKind::ArgLabel(_) => b"ArgLabel",
        ctcore::RejectKind::RetLabel => b"RetLabel",
        ctcore::RejectKind::MutLabel => b"MutLabel",
        ctcore::RejectKind::NotWf => b"NotWf",
        ctcore::RejectKind::Recursion => b"Recursion",
        ctcore::RejectKind::InferFailed => b"InferFailed",
        ctcore::RejectKind::SecretTick => b"SecretTick",
    }
}

/// A `check_program` reject's text, as the old driver's `reject_text`: `<Kind> <file>:<line> in
/// <fn>`; at a call, also ` calling <callee>`, and for `ArgLabel(j)` ` param #<j+1> <name>`.
fn reject_text(gs: &Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>, p: &c::Program, infos: &Vec<FnInfo>, rj: &ctcore::Reject) -> Vec<u8> {
    let mut t = Vec::new();
    if rj.f >= infos.len() {
        put(&mut t, b"NotWf fn #");
        let d = dec(rj.f as u64);
        put(&mut t, d.as_slice());
        put(&mut t, b" out of range");
        return t;
    }
    let i = &infos[rj.f];
    put(&mut t, kind_text(&rj.kind));
    put(&mut t, b" ");
    let mut site: &[u8] = b"?";
    match rj.stmt {
        Some(s) => if rj.block < i.stmt_sites.len() && s < i.stmt_sites[rj.block].len() { site = i.stmt_sites[rj.block][s].as_slice(); },
        None => if rj.block < i.block_sites.len() { site = i.block_sites[rj.block].as_slice(); },
    }
    let (fp, fs) = at_drop(gs, &i.path, &copy_slice(site));
    put(&mut t, fs.as_slice());
    put(&mut t, b" in ");
    put(&mut t, fp.as_slice());
    if rj.stmt.is_none() && rj.f < p.fns.len() && rj.block < p.fns[rj.f].blocks.len() {
        if let c::Term::Call(c::Callee::Fn(g), _, _, _) = &p.fns[rj.f].blocks[rj.block].term {
            if *g < infos.len() {
                put(&mut t, b" calling ");
                put(&mut t, infos[*g].path.as_slice());
                if let ctcore::RejectKind::ArgLabel(j) = rj.kind {
                    put(&mut t, b" param #");
                    let d = dec((if j < usize::MAX { j + 1 } else { j }) as u64);
                    put(&mut t, d.as_slice());
                    put(&mut t, b" ");
                    if j < infos[*g].param_names.len() { put(&mut t, infos[*g].param_names[j].as_slice()); }
                }
            }
        }
    }
    t
}

/// The first two words of `t`, joined by a space (the per-root dedup key of a reject).
fn key2(t: &Vec<u8>) -> Vec<u8> {
    let ws = crate::policy::words_exec(t.as_slice());
    let mut k = Vec::new();
    if ws.len() > 0 { put(&mut k, ws[0].as_slice()); }
    if ws.len() > 1 { put(&mut k, b" "); put(&mut k, ws[1].as_slice()); }
    k
}

/// `reject <root> <text>` lines, one per first two words of a text, the first such text kept.
fn rejects(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, acc: &mut Vec<Vec<u8>>, root: &Vec<u8>, texts: &Vec<Vec<u8>>) -> (r: Result<(), Vec<u8>>)
    requires acc_ok(m, pol, old(acc)@),
    ensures r is Ok ==> acc_ok(m, pol, final(acc)@),
{
    let ts = dedupe(texts);
    let mut k: usize = 0;
    while k < ts.len()
        invariant acc_ok(m, pol, acc@),
        decreases ts.len() - k,
    {
        let mut b = Vec::new();
        put(&mut b, b"reject ");
        put(&mut b, root.as_slice());
        put(&mut b, b" ");
        put(&mut b, ts[k].as_slice());
        info(Ghost(m), Ghost(pol), acc, b.as_slice())?;
        k += 1;
    }
    Ok(())
}

/// The texts whose first two words no earlier text has, in order.
pub fn dedupe(texts: &Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    let mut seen: Vec<Vec<u8>> = Vec::new();
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < texts.len()
        decreases texts.len() - k,
    {
        let key = key2(&texts[k]);
        if !has_bytes(&seen, &key) {
            seen.push(key);
            out.push(copy(&texts[k]));
        }
        k += 1;
    }
    out
}

fn has_prefix_root(r: &Vec<u8>, krate: &Vec<u8>) -> bool {
    let mut pre = Vec::new();
    put(&mut pre, krate.as_slice());
    put(&mut pre, b"::");
    crate::policy::starts_pub(r, pre.as_slice())
}

/// `true` when `path` has a `c::` segment that starts a path (not `xc::` or `c_x::`).
pub fn names_crate(path: &Vec<u8>, c: &Vec<u8>) -> bool {
    let mut pre = Vec::new();
    put(&mut pre, c.as_slice());
    put(&mut pre, b"::");
    let n = pre.len();
    if n > path.len() { return false; }
    let last = path.len() - n;
    let mut i: usize = 0;
    while i <= last
        invariant n == pre@.len(), last + n == path@.len(), path@.len() <= usize::MAX,
        decreases last + 1 - i,
    {
        let mut k: usize = 0;
        let mut eq = true;
        while k < n && i + k < path.len()
            invariant n == pre@.len(), i <= last, last + n == path@.len(), k <= n, path@.len() <= usize::MAX,
            decreases n - k,
        {
            if path[i + k] != pre[k] { eq = false; }
            k += 1;
        }
        if eq {
            if i == 0 { return true; }
            let b = path[i - 1];
            if !((48 <= b && b <= 57) || (65 <= b && b <= 90) || (97 <= b && b <= 122) || b == 95) { return true; }
        }
        if i == last { return false; }
        i += 1;
    }
    false
}

/// Where each drop glue of root `root`'s closure is reported (8c ruling: a glue reject is
/// reported at the `Drop`'s site): its path, then the site and fn of the first reached `Drop` in
/// closure order that calls it, a glue's own `Drop`s taking the site of the `Drop` that reached
/// that glue.
fn glue_sites(m: &MirCrate, pol: &Policy, root: &Vec<u8>) -> Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    let mut out: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> = Vec::new();
    let j0 = match crate::lower_fn::root_inst(m, root.as_slice()) { Ok(j) => j, Err(_) => return out };
    let order = crate::lower_fn::closure_order(m, pol, j0);
    let mut i: usize = 0;
    while i < order.len()
        invariant forall|g: int| 0 <= g < order@.len() ==> (#[trigger] order@[g]) < m.insts@.len(),
        decreases order.len() - i,
    {
        let j = order[i];
        let x = &m.insts[j];
        let path = if matches!(x.kind, InstanceKind::Shim) { copy(&x.name) } else { copy(&x.key) };
        let mut from: Option<(Vec<u8>, Vec<u8>)> = None;
        if matches!(x.kind, InstanceKind::Shim) {
            let mut q: usize = 0;
            while q < out.len()
                decreases out.len() - q,
            {
                if bytes_eq(out[q].0.as_slice(), path.as_slice()) { from = Some((copy(&out[q].1), copy(&out[q].2))); }
                q += 1;
            }
        }
        if let Some(b) = crate::look::x_inst_body(m, j) {
            if let Some(seen) = crate::lower_fn::reach(b) {
                let mut bb: usize = 0;
                while bb < b.blocks.len()
                    invariant seen@.len() == b.blocks@.len(),
                    decreases b.blocks.len() - bb,
                {
                    if seen[bb] {
                        if let TerminatorKind::Drop { place, .. } = &b.blocks[bb].terminator.kind {
                            if let Some(t) = crate::lower::x_place_ty(m, b, place) {
                                if let Some(d) = crate::look::x_drop_row(m, t) {
                                    if let Some(jj) = crate::look::x_inst_idx(m, d.glue) {
                                        let g = &m.insts[jj];
                                        let gp = if matches!(g.kind, InstanceKind::Shim) { copy(&g.name) } else { copy(&g.key) };
                                        let mut known = false;
                                        let mut q: usize = 0;
                                        while q < out.len()
                                            decreases out.len() - q,
                                        {
                                            if bytes_eq(out[q].0.as_slice(), gp.as_slice()) { known = true; }
                                            q += 1;
                                        }
                                        if !known {
                                            let (site, fp) = match &from {
                                                Some((s, f)) => (copy(s), copy(f)),
                                                None => (crate::lower_fn::site(m, b.blocks[bb].terminator.span), copy(&path)),
                                            };
                                            out.push((gp, site, fp));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    bb += 1;
                }
            }
        }
        i += 1;
    }
    out
}

/// A reject in fn `path` at `site`, as reported: inside a drop glue, at the `Drop`'s site in the
/// fn that drops.
pub fn at_drop(gs: &Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>, path: &Vec<u8>, site: &Vec<u8>) -> (Vec<u8>, Vec<u8>) {
    let mut q: usize = 0;
    while q < gs.len()
        decreases gs.len() - q,
    {
        if bytes_eq(gs[q].0.as_slice(), path.as_slice()) { return (copy(&gs[q].2), copy(&gs[q].1)); }
        q += 1;
    }
    (copy(path), copy(site))
}

/// `e` with a glue fn's path and site replaced by its `Drop`'s (`at_drop`).
pub fn remap(gs: &Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>, e: &Reject) -> Reject {
    match e {
        Reject::Unsupported { path, what, site } => { let (p, s) = at_drop(gs, path, site); Reject::Unsupported { path: p, what: copy(what), site: s } },
        Reject::Unresolved { path, callee, site } => { let (p, s) = at_drop(gs, path, site); Reject::Unresolved { path: p, callee: copy(callee), site: s } },
        Reject::Attr { path, msg } => Reject::Attr { path: copy(path), msg: copy(msg) },
        Reject::Root { path, msg } => Reject::Root { path: copy(path), msg: copy(msg) },
    }
}

/// The labels source of fn `info`: its attributes, or its `label` line rendered as attributes.
pub fn attrs_for(pol: &Policy, info: &FnInfo) -> (r: Result<Vec<Vec<u8>>, Vec<u8>>)
    ensures r matches Ok(a) ==> attrs_src(pol.labels@.map_values(|l: (Vec<u8>, Vec<Vec<u8>>, Vec<Vec<u8>>)| label_view(l)), info.path@, views(info.attrs@)) == Some(views(a@)),
{
    let ghost lv = pol.labels@.map_values(|l: (Vec<u8>, Vec<Vec<u8>>, Vec<Vec<u8>>)| label_view(l));
    let mut k: usize = 0;
    while k < pol.labels.len()
        invariant k <= pol.labels@.len(), lv == pol.labels@.map_values(|l: (Vec<u8>, Vec<Vec<u8>>, Vec<Vec<u8>>)| label_view(l)),
            label_at(lv, info.path@, 0) == label_at(lv, info.path@, k as nat),
        decreases pol.labels.len() - k,
    {
        proof { assert(lv[k as int] == label_view(pol.labels@[k as int])); }
        if bytes_eq(pol.labels[k].0.as_slice(), info.path.as_slice()) {
            if info.attrs.len() > 0 { return Err(cat(b"both ct:: attributes and a manifest label line", b"")); }
            let mut a = Vec::new();
            let mut s = Vec::new();
            put(&mut s, b"#[ct::secret(");
            let j = join_exec(&pol.labels[k].1, b",");
            put(&mut s, j.as_slice());
            put(&mut s, b")]");
            let mut q = Vec::new();
            put(&mut q, b"#[ct::public(");
            let j2 = join_exec(&pol.labels[k].2, b",");
            put(&mut q, j2.as_slice());
            put(&mut q, b")]");
            let ghost (sv, qv) = (s@, q@);
            a.push(s);
            a.push(q);
            proof {
                assert(views(a@) =~= seq![sv, qv]);
                assert(views(a@) =~= label_attrs(lv[k as int].1, lv[k as int].2));
                assert(views(info.attrs@).len() == 0);
            }
            return Ok(a);
        }
        k += 1;
    }
    let mut a = Vec::new();
    let mut k: usize = 0;
    while k < info.attrs.len()
        invariant k <= info.attrs@.len(), views(a@) =~= views(info.attrs@).subrange(0, k as int),
        decreases info.attrs.len() - k,
    {
        let ghost o = a@;
        a.push(copy(&info.attrs[k]));
        proof { crate::policy::lemma_views_push(o, a@.last()); assert(a@ == o.push(a@.last())); }
        k += 1;
    }
    proof { assert(views(a@) =~= views(info.attrs@)); }
    Ok(a)
}

proof fn lemma_info0(m: MirCrate, infos: Seq<FnInfo>, b0: Body)
    requires infos.len() >= 1, info_ok(m, infos[0], 0), b0 == inst_body(m, infos[0].inst as nat)->Some_0,
    ensures views(infos[0].param_names@) == pnames(b0), infos[0].path@ == fn_path(m, infos[0].inst as nat),
        views(infos[0].attrs@) == item_attrs(m, m.insts@[infos[0].inst as int].def), pnames(b0).len() == b0.arg_count,
{}

/// Fn `infos[0]`'s declared labels are `d`, as `declared` says.
pub open spec fn root_decl(m: MirCrate, pol: Policy, i: nat, d: Option<Vec<bool>>) -> bool {
    d matches Some(v) && declared(m, pol, i) == Some(Some(v@))
}

/// A root's declared labels and `ct::secret_shape_public` marks have one entry per parameter.
proof fn lemma_shapes_len(m: MirCrate, pol: Policy, i: nat, d: Seq<bool>, sh: Seq<bool>)
    requires inst_body(m, i) is Some, declared(m, pol, i) == Some(Some(d)), sh == shape_declared(m, pol, i),
    ensures d.len() == sh.len() && sh.len() == pnames(inst_body(m, i)->Some_0).len(),
{}

/// `n` times `false`.
fn falses(n: usize) -> (r: Vec<bool>)
    ensures r@ == Seq::new(n as nat, |j: int| false),
{
    let mut v: Vec<bool> = Vec::new();
    while v.len() < n
        invariant v@.len() <= n, forall|j: int| 0 <= j < v@.len() ==> !v@[j],
        decreases n - v.len(),
    {
        v.push(false);
    }
    proof { assert(v@ =~= Seq::new(n as nat, |j: int| false)); }
    v
}

/// The declared labels of every fn (`decl` for `check_program`) and its `ct::secret_shape_public` parameters, or the
/// attribute and root rejects.
fn decls(Ghost(m): Ghost<MirCrate>, Ghost(root): Ghost<Seq<u8>>, p: &c::Program, pol: &Policy, infos: &Vec<FnInfo>)
    -> (r: Result<(Vec<Option<Vec<bool>>>, Vec<Vec<bool>>), Vec<Vec<u8>>>)
    requires lowers(m, *pol, root, *p, infos@),
    ensures r matches Ok((d, sh)) ==> d@.len() == infos@.len() && sh@.len() == infos@.len() && infos@.len() >= 1
        && root_decl(m, *pol, infos@[0].inst as nat, d@[0]) && sh@[0]@ == shape_declared(m, *pol, infos@[0].inst as nat),
{
    proof { lemma_root_shape(m, *pol, root, *p, infos@); lemma_root_ghost(m, *pol, root, *p, infos@); }
    let ghost i0 = infos@[0].inst as nat;
    let ghost b0 = inst_body(m, i0)->Some_0;
    let mut out: Vec<Option<Vec<bool>>> = Vec::new();
    let mut shs: Vec<Vec<bool>> = Vec::new();
    let mut errs: Vec<Vec<u8>> = Vec::new();
    let mut g: usize = 0;
    while g < infos.len()
        invariant g <= infos@.len(), errs@.len() == 0 ==> out@.len() == g && shs@.len() == g,
            errs@.len() == 0 && g > 0 ==> shs@[0]@ == shape_declared(m, *pol, i0),
            infos@.len() >= 1, info_ok(m, infos@[0], 0), i0 == infos@[0].inst as nat, inst_body(m, i0) is Some, b0 == inst_body(m, i0)->Some_0,
            p.fns@.len() >= 1, b0.arg_count < b0.locals@.len(), b0.locals@.len() <= p.fns@[0].locals@.len(),
            forall|j: int| 0 <= j < b0.arg_count ==> (#[trigger] p.fns@[0].locals@[j + 1] is Unit) == ghost_params(m, b0)[j],
            errs@.len() == 0 && g > 0 ==> root_decl(m, *pol, i0, out@[0]),
        decreases infos.len() - g,
    {
        let info = &infos[g];
        let mut ghost: Vec<bool> = Vec::new();
        let mut j: usize = 0;
        while j < info.param_names.len()
            invariant ghost@.len() == j, j <= info.param_names@.len(), info == &infos@[g as int],
                g == 0 ==> forall|k: int| 0 <= k < j ==> ghost@[k] == ghost_params(m, b0)[k],
                infos@.len() >= 1, info_ok(m, infos@[0], 0), i0 == infos@[0].inst as nat, b0 == inst_body(m, i0)->Some_0,
                p.fns@.len() >= 1, b0.arg_count < b0.locals@.len(), b0.locals@.len() <= p.fns@[0].locals@.len(),
                forall|j: int| 0 <= j < b0.arg_count ==> (#[trigger] p.fns@[0].locals@[j + 1] is Unit) == ghost_params(m, b0)[j],
            decreases info.param_names.len() - j,
        {
            proof { if g == 0 { lemma_info0(m, infos@, b0); } }
            let u = g < p.fns.len() && j + 1 < p.fns[g].locals.len() && matches!(p.fns[g].locals[j + 1], c::Ty::Unit);
            proof { if g == 0 { assert(p.fns@[0].locals@[j + 1] is Unit == ghost_params(m, b0)[j as int]); } }
            ghost.push(u);
            j += 1;
        }
        proof {
            if g == 0 {
                lemma_info0(m, infos@, b0);
                assert(ghost@ =~= ghost_params(m, b0));
            }
        }
        let d = match attrs_for(pol, info) {
            Err(e) => Err(e),
            Ok(a) => {
                let d = decl_shape_exec(&a, &info.param_names, &ghost);
                proof {
                    if g == 0 && d is Ok {
                        assert(declared(m, *pol, i0) == decl_spec(views(a@), pnames(b0), ghost_params(m, b0)));
                        assert(shape_declared(m, *pol, i0) == shape_spec(views(a@), pnames(b0), ghost_params(m, b0)));
                    }
                }
                d
            },
        };
        match d {
            Err(e) => errs.push(tr_text(&Reject::Attr { path: copy(&info.path), msg: e })),
            Ok(dd) => {
                let (d, sh) = match dd { Some((d, sh)) => (Some(d), sh), None => (None, falses(info.param_names.len())) };
                // `is_root` is `g == 0` (`info_ok`)
                if (info.is_root || g == 0) && d.is_none() {
                    errs.push(tr_text(&Reject::Root { path: copy(&info.path), msg: cat(b"a root needs a ct:: attribute", b"") }));
                }
                let ghost o = out@;
                let ghost os = shs@;
                out.push(d);
                proof { if g == 0 { lemma_info0(m, infos@, b0); } }
                shs.push(sh);
                proof {
                    if errs@.len() == 0 && g > 0 { assert(out@[0] == o[0]); assert(shs@[0] == os[0]); }
                    if errs@.len() == 0 { assert(out@[g as int] == d); }
                }
            },
        }
        g += 1;
    }
    if errs.len() > 0 { Err(errs) } else { Ok((out, shs)) }
}

/// `check_program`'s `decl_ok` on the root's declared labels: each declared secret is secret.
proof fn lemma_root_decl(m: MirCrate, pol: Policy, i: nat, decl: Seq<Option<Vec<bool>>>, ls: Seq<FnLab>)
    requires decl.len() >= 1, root_decl(m, pol, i, decl[0]), ctcore::ct::decl_ok(decl, ls),
    ensures secrets_in(declared(m, pol, i), ls[0].locals@),
{
    let v = decl[0]->Some_0;
    assert forall|j: int| 0 <= j < v@.len() && #[trigger] v@[j] implies ls[0].locals@[1 + j] by {
        assert(decl[0]->Some_0@[j]);
    }
}

proof fn lemma_root_claim(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls),
    ensures ({
        let i = infos[0].inst as nat;
        let b = inst_body(m, i)->Some_0;
        &&& infos.len() >= 1 && ls.len() == infos.len() && root_of(m, root, i) && inst_body(m, i) is Some
        &&& ls[0].locals@.len() > b.arg_count && ct_mir(m, cpol(pol), i, ls[0].locals@)
        &&& infos[0].path@ == fn_path(m, i) && views(infos[0].param_names@) == pnames(b)
    }),
{
    lemma_root_shape(m, pol, root, p, infos);
    assert(ctcore::ct::ok_body(p, ls, 0nat));
    theorem_ct_mir(m, pol, root, p, infos, ls);
}

/// Records fn `path`'s `checked` line `l`; a second, different `checked` line for one path is an
/// error (the root line's labels would be ambiguous).
pub fn one_checked(cks: &mut Vec<(Vec<u8>, Vec<u8>)>, path: &Vec<u8>, l: &Vec<u8>) -> Result<(), Vec<u8>> {
    let mut k: usize = 0;
    while k < cks.len()
        decreases cks.len() - k,
    {
        if bytes_eq(cks[k].0.as_slice(), path.as_slice()) {
            if bytes_eq(cks[k].1.as_slice(), l.as_slice()) { return Ok(()); }
            return Err(cat(b"two different checked lines for ", path.as_slice()));
        }
        k += 1;
    }
    cks.push((copy(path), copy(l)));
    Ok(())
}

/// `path` already has a `checked` line other than `l`.
pub fn checked_clash(cks: &Vec<(Vec<u8>, Vec<u8>)>, path: &Vec<u8>, l: &Vec<u8>) -> bool {
    let mut k: usize = 0;
    while k < cks.len()
        decreases cks.len() - k,
    {
        if bytes_eq(cks[k].0.as_slice(), path.as_slice()) { return !bytes_eq(cks[k].1.as_slice(), l.as_slice()); }
        k += 1;
    }
    false
}

/// The path of a fn of this root (of its first `nf`: each under all its declared secrets) whose `checked` line clashes with one recorded before or earlier in this root
/// (two instances of an unnamed generic under different labels, F7's relaxed bind): the root is then rejected
/// `AmbiguousLabels`, not the run (Task 16 review M4).
fn root_clash(cks: &Vec<(Vec<u8>, Vec<u8>)>, infos: &Vec<FnInfo>, nf: usize, ls: &Vec<ctcore::ct::FnLab>, shs: &Vec<Vec<bool>>) -> Option<Vec<u8>> {
    let mut mine: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut g: usize = 0;
    while g < nf && g < infos.len() && g < ls.len() && g < shs.len()
        decreases infos.len() - g,
    {
        let cg = checked_text(&infos[g].path, &infos[g].param_names, &ls[g].locals, &shs[g]);
        if checked_clash(cks, &infos[g].path, &cg) || checked_clash(&mine, &infos[g].path, &cg) { return Some(copy(&infos[g].path)); }
        mine.push((copy(&infos[g].path), cg));
        g += 1;
    }
    None
}

/// A lowered root with its declared labels and shapes, as `lower` and `decls` give them.
type Declared = (c::Program, Vec<FnInfo>, Vec<Option<Vec<bool>>>, Vec<Vec<bool>>);

/// The root lowered with a fn per call context, so a fn's labels are per call site: first each fn of `infos` under all its
/// declared secrets, in order, then each other context, whose declared secrets are the ones its calls pass secrets to.
/// `None` (recursion, too many contexts): keep one summary per fn.
fn by_context(m: &MirCrate, pol: &Policy, r: &Vec<u8>, keys: &mut Keys, p: &c::Program, infos: &Vec<FnInfo>, decl: &Vec<Option<Vec<bool>>>)
    -> (res: Option<Declared>)
    requires lowers(*m, *pol, r@, *p, infos@),
    ensures res matches Some((q, is, d, sh)) ==> lowers(*m, *pol, r@, q, is@) && is@.len() >= infos@.len() && d@.len() == is@.len()
        && sh@.len() == is@.len() && root_decl(*m, *pol, is@[0].inst as nat, d@[0]) && sh@[0]@ == shape_declared(*m, *pol, is@[0].inst as nat),
{
    let cs = ctcore::infer::contexts(p, decl)?;
    if infos.len() == 0 || p.fns.len() != infos.len() { return None; }
    let (q, is) = lower_ctxs(m, pol, r.as_slice(), keys, Ghost(*p), infos, &cs)?;
    let (d, sh) = match decls(Ghost(*m), Ghost(r@), &q, pol, &is) { Ok(x) => x, Err(_) => return None };
    let mut d = d;
    let mut cs = cs;
    while cs.len() > infos.len()
        invariant infos@.len() >= 1, cs@.len() <= is@.len(), d@.len() == is@.len(), root_decl(*m, *pol, is@[0].inst as nat, d@[0]),
        decreases cs.len(),
    {
        if let Some(x) = cs.pop() { d.set(cs.len(), Some(x.sec)); }
    }
    Some((q, is, d, sh))
}

/// No run of the root meets UB or gets stuck; else why the rules do not show it.
fn no_ub_root(m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Vec<u8>, p: &c::Program, infos: &Vec<FnInfo>) -> (res: Result<(), Vec<u8>>)
    requires tabs_ok(*m, *tb), lowers(*m, *pol, r@, *p, infos@),
    ensures res is Ok ==> infos@.len() > 0 && crate::guard::never_ub(*m, cpol(*pol), infos@[0].inst as nat) && crate::guard::never_stuck(*m, cpol(*pol), infos@[0].inst as nat),
{
    if !crate::typed_x::typed_root(m, tb, pol, infos, Ghost(r@), Ghost(*p)) { return Err(cat(b"MirNotTyped", b"")); }
    if !crate::guard_x::guarded_root(m, tb, Ghost(cpol(*pol)), infos) { return Err(cat(b"MirUnguarded", b"")); }
    proof { crate::lower_fn::theorem_lowers_in_subset(*m, *pol, r@, *p, infos@, 0); crate::guard::lemma_never_stuck(*m, cpol(*pol), infos@[0].inst as nat); }
    Ok(())
}

/// One CT root's lines.
fn check_root(m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Vec<u8>, keys: &mut Keys, acc: &mut Vec<Vec<u8>>,
    cks: &mut Vec<(Vec<u8>, Vec<u8>)>) -> (res: Result<(), Vec<u8>>)
    requires tabs_ok(*m, *tb), acc_ok(*m, *pol, old(acc)@),
    ensures res is Ok ==> acc_ok(*m, *pol, final(acc)@),
{
    let (p, infos) = match lower(m, pol, r.as_slice(), keys) {
        Ok(x) => x,
        Err(es) => {
            let gs = glue_sites(m, pol, r);
            let mut ts = Vec::new();
            let mut k: usize = 0;
            while k < es.len() decreases es.len() - k { ts.push(tr_text(&remap(&gs, &es[k]))); k += 1; }
            return rejects(Ghost(*m), Ghost(*pol), acc, r, &ts);
        },
    };
    let (decl, shs) = match decls(Ghost(*m), Ghost(r@), &p, pol, &infos) { Ok(d) => d, Err(ts) => return rejects(Ghost(*m), Ghost(*pol), acc, r, &ts) };
    // told only of a root whose labels hold: a leak is the better reason
    let ub = no_ub_root(m, tb, pol, r, &p, &infos);
    let i0 = infos[0].inst;
    // the fns the `checked` lines are for: each under all its declared secrets
    let nf = infos.len();
    let (p, infos, decl, shs) = match by_context(m, pol, r, keys, &p, &infos, &decl) { Some(x) => x, None => (p, infos, decl, shs) };
    if infos.len() == 0 || infos[0].inst != i0 { return Err(cat(b"a root with two instances: ", r.as_slice())); }
    // CTMIR-A1: a declared secret's variants are public only by `ct::secret_shape_public`
    proof { lemma_root_shape(*m, *pol, r@, p, infos@); lemma_info0(*m, infos@, inst_body(*m, infos@[0].inst as nat)->Some_0); }
    let b0 = match crate::look::x_inst_body(m, infos[0].inst) { Some(b) => b, None => return Err(cat(b"a root without a body: ", r.as_slice())) };
    match &decl[0] {
        Some(d0) => match {
            proof { lemma_shapes_len(*m, *pol, infos@[0].inst as nat, d0@, shs@[0]@); }
            crate::shape::shape_err(m, b0, &infos[0].param_names, d0, &shs[0])
        } {
            Some(e) => {
                let mut ts = Vec::new();
                ts.push(tr_text(&Reject::Attr { path: copy(&infos[0].path), msg: e }));
                return rejects(Ghost(*m), Ghost(*pol), acc, r, &ts);
            },
            None => { proof { assert(shapes_ok(*m, *pol, infos@[0].inst as nat)); } },
        },
        None => return Err(cat(b"a root without declared labels: ", r.as_slice())),
    }
    let ls = match ctcore::check_program(&p, &decl) {
        Ok(ls) => ls,
        Err(rs) => {
            let gs = glue_sites(m, pol, r);
            let mut ts = Vec::new();
            let mut k: usize = 0;
            while k < rs.len() decreases rs.len() - k { ts.push(reject_text(&gs, &p, &infos, &rs[k])); k += 1; }
            return rejects(Ghost(*m), Ghost(*pol), acc, r, &ts);
        },
    };
    if let Err(why) = ub {
        let mut ts = Vec::new();
        ts.push(why);
        return rejects(Ghost(*m), Ghost(*pol), acc, r, &ts);
    }
    if let Some(path) = root_clash(cks, &infos, nf, &ls, &shs) {
        let mut ts = Vec::new();
        ts.push(cat(b"AmbiguousLabels two different checked lines for ", path.as_slice()));
        return rejects(Ghost(*m), Ghost(*pol), acc, r, &ts);
    }
    proof { lemma_root_claim(*m, *pol, r@, p, infos@, ls@); lemma_root_decl(*m, *pol, infos@[0].inst as nat, decl@, ls@); }
    let ghost i = infos@[0].inst as nat;
    let ghost lab = ls@[0].locals@;
    let ghost a0 = acc@;
    // the root's `checked` line first: the root line's claim names it
    let c0 = checked_text(&infos[0].path, &infos[0].param_names, &ls[0].locals, &shs[0]);
    if has_nl(crate::policy::sub(c0.as_slice(), 0, c0.len() - 1).as_slice()) || !no_claim(&c0) || !kind_ok(&c0) {
        return Err(cat(b"a checked line holds a newline: ", infos[0].path.as_slice()));
    }
    one_checked(cks, &infos[0].path, &c0)?;
    proof {
        assert(c0@ == checked_line(fn_path(*m, i), pnames(inst_body(*m, i)->Some_0), lab, shape_declared(*m, *pol, i)));
        assert(c0@.drop_last() =~= c0@.subrange(0, c0@.len() - 1));
        lemma_acc_mono(*m, *pol, acc@, c0);
        lemma_sub_push(acc@, c0);
    }
    acc.push(c0);
    let mut g: usize = 1;
    while g < nf
        invariant acc_ok(*m, *pol, acc@), ls@.len() == infos@.len(), nf <= infos@.len(),
            views(acc@).contains(checked_line(fn_path(*m, i), pnames(inst_body(*m, i)->Some_0), lab, shape_declared(*m, *pol, i))),
            shs@.len() == infos@.len(),
        decreases nf - g,
    {
        let cg = checked_text(&infos[g].path, &infos[g].param_names, &ls[g].locals, &shs[g]);
        if cg.len() == 0 || has_nl(crate::policy::sub(cg.as_slice(), 0, cg.len() - 1).as_slice()) || !no_claim(&cg) || !kind_ok(&cg) {
            return Err(cat(b"a checked line holds a newline: ", infos[g].path.as_slice()));
        }
        one_checked(cks, &infos[g].path, &cg)?;
        proof {
            assert(cg@.drop_last() =~= cg@.subrange(0, cg@.len() - 1));
            lemma_acc_mono(*m, *pol, acc@, cg);
            lemma_sub_push(acc@, cg);
        }
        acc.push(cg);
        g += 1;
    }
    // CTMIR-A2: the closure's declassify call sites, proved complete for the root line below
    let ghost a1 = acc@;
    crate::declass::push_declass(Ghost(*m), Ghost(*pol), Ghost(r@), &p, &infos, acc)?;
    let ghost ad = acc@;
    let mut l = Vec::new();
    put(&mut l, b"root ");
    put(&mut l, r.as_slice());
    put(&mut l, b" ok");
    if has_nl(l.as_slice()) { return Err(cat(b"a root path holds a newline: ", r.as_slice())); }
    let ghost body = l@;
    l.push(10u8);
    if crate::policy::starts_pub(&l, b"bounded ") { return Err(cat(b"a root line looks like a bound: ", r.as_slice())); }
    if crate::policy::starts_pub(&l, b"pass ") { return Err(cat(b"a root line looks like a pass line: ", r.as_slice())); }
    if crate::policy::starts_pub(&l, b"cost-rel ") { return Err(cat(b"a root line looks like a cost-rel line: ", r.as_slice())); }
    if crate::policy::starts_pub(&l, b"declassify ") { return Err(cat(b"a root line looks like a declassify line: ", r.as_slice())); }
    proof {
        assert(acc@ == ad);
        lemma_sub_push(acc@, l);
        assert forall|g2: int, bb: int| 0 <= g2 < infos@.len() && 0 <= bb < p.fns@[g2].blocks@.len()
            && #[trigger] crate::declass::is_decl_term(p.fns@[g2].blocks@[bb].term)
            implies views(acc@.push(l)).contains(declass_line(infos@[g2].path@, bb as nat)) by {}
        crate::declass::lemma_declass_listed(*m, *pol, r@, p, infos@, views(acc@.push(l)));
        assert(views(a1).contains(checked_line(fn_path(*m, i), pnames(inst_body(*m, i)->Some_0), lab, shape_declared(*m, *pol, i))));
        assert(l@ =~= root_line(r@));
        assert(l@.drop_last() =~= body);
        assert(l@.subrange(0, 5) =~= b"root "@);
        assert(line_kind(l@));
        lemma_sub_push(acc@, l);
        assert(root_ok(*m, *pol, r@, views(acc@.push(l))));
        lemma_acc_mono(*m, *pol, acc@, l);
    }
    acc.push(l);
    Ok(())
}

fn why_text(w: &ctcore::loops::CostWhy) -> Option<Vec<u8>> {
    use ctcore::loops::CostWhy;
    let mut t = Vec::new();
    match w {
        CostWhy::NotCounted(h) => { put(&mut t, b"NotCounted("); let d = dec(*h as u64); put(&mut t, d.as_slice()); put(&mut t, b")"); },
        CostWhy::CalleeNone(g) => { put(&mut t, b"CalleeNone("); let d = dec(*g as u64); put(&mut t, d.as_slice()); put(&mut t, b")"); },
        CostWhy::Validator(b) => { put(&mut t, b"Validator("); let d = dec(*b as u64); put(&mut t, d.as_slice()); put(&mut t, b")"); },
        CostWhy::Unresolved => put(&mut t, b"Unresolved"),
        CostWhy::Recursion => put(&mut t, b"Recursion"),
        CostWhy::DegreeCap => put(&mut t, b"DegreeCap"),
        CostWhy::Overflow => put(&mut t, b"Overflow"),
        CostWhy::NotWf => put(&mut t, b"NotWf"),
        CostWhy::NotTyped => put(&mut t, b"NotTyped"),
        CostWhy::Bounded => return None,
    }
    Some(t)
}

fn none_line(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, acc: &mut Vec<Vec<u8>>, r: &Vec<u8>, why: &[u8]) -> (res: Result<(), Vec<u8>>)
    requires acc_ok(m, pol, old(acc)@),
    ensures res is Ok ==> acc_ok(m, pol, final(acc)@),
{
    let mut b = Vec::new();
    put(&mut b, b"none ");
    put(&mut b, r.as_slice());
    put(&mut b, b" ");
    put(&mut b, why);
    info(Ghost(m), Ghost(pol), acc, b.as_slice())
}

/// One cost root's line. `Err` is a hard error: no fn for the root, an ambiguous key, or no reason.
fn cost_root(m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Vec<u8>, keys: &mut Keys, acc: &mut Vec<Vec<u8>>) -> (res: Result<(), Vec<u8>>)
    requires tabs_ok(*m, *tb), acc_ok(*m, *pol, old(acc)@),
    ensures res is Ok ==> acc_ok(*m, *pol, final(acc)@),
{
    let (p, infos) = match lower(m, pol, r.as_slice(), keys) {
        Ok(x) => x,
        Err(es) => {
            let mut k: usize = 0;
            while k < es.len() decreases es.len() - k {
                if let Reject::Root { .. } = &es[k] { return Err(tr_text(&es[k])); }
                k += 1;
            }
            if es.len() == 0 { return Err(cat(b"no translation reject text: ", r.as_slice())); }
            let gs = glue_sites(m, pol, r);
            return none_line(Ghost(*m), Ghost(*pol), acc, r, tr_text(&remap(&gs, &es[0])).as_slice());
        },
    };
    let mut decl: Vec<Option<Vec<bool>>> = Vec::new();
    while decl.len() < p.fns.len() decreases p.fns.len() - decl.len() { decl.push(None); }
    let _ls = match ctcore::check_program(&p, &decl) {
        Ok(ls) => ls,
        Err(rs) => {
            let mut rec = false;
            let mut k: usize = 0;
            while k < rs.len() decreases rs.len() - k {
                if let ctcore::RejectKind::Recursion = rs[k].kind { rec = true; }
                k += 1;
            }
            return none_line(Ghost(*m), Ghost(*pol), acc, r, if rec { b"Recursion" } else { b"NotTyped" });
        },
    };
    let (sums, _certs, whys) = ctcore::analyze(&p);
    if sums.len() > 0 {
        if let Some(poly) = &sums[0] {
            if !crate::typed_x::typed_root(m, tb, pol, &infos, Ghost(r@), Ghost(p)) { return none_line(Ghost(*m), Ghost(*pol), acc, r, b"MirNotTyped"); }
            if !crate::guard_x::guarded_root(m, tb, Ghost(cpol(*pol)), &infos) { return none_line(Ghost(*m), Ghost(*pol), acc, r, b"MirUnguarded"); }
            proof {
                lemma_root_claim(*m, *pol, r@, p, infos@, _ls@);
                theorem_cost_mir(*m, *pol, r@, p, infos@, _ls@, _certs@, sums@, *poly);
                crate::total::theorem_total_mir(*m, *pol, r@, p, infos@, _ls@, _certs@, sums@, *poly);
                crate::guard::theorem_ends(*m, cpol(*pol), infos@[0].inst as nat, *poly);
            }
            let ghost i = infos@[0].inst as nat;
            let mut l = Vec::new();
            put(&mut l, b"bounded ");
            put(&mut l, r.as_slice());
            put(&mut l, b" deg=");
            let d = dec(deg(poly));
            put(&mut l, d.as_slice());
            put(&mut l, b" steps <= ");
            let t = poly_text(poly, &infos[0].param_names);
            put(&mut l, t.as_slice());
            if has_nl(l.as_slice()) { return Err(cat(b"a bounded line holds a newline: ", r.as_slice())); }
            let ghost body = l@;
            l.push(10u8);
            if crate::policy::starts_pub(&l, b"root ") { return Err(cat(b"a bounded line looks like a root line: ", r.as_slice())); }
            if crate::policy::starts_pub(&l, b"pass ") { return Err(cat(b"a bounded line looks like a pass line: ", r.as_slice())); }
            if crate::policy::starts_pub(&l, b"cost-rel ") { return Err(cat(b"a bounded line looks like a cost-rel line: ", r.as_slice())); }
            if crate::policy::starts_pub(&l, b"declassify ") { return Err(cat(b"a bounded line looks like a declassify line: ", r.as_slice())); }
            proof {
                assert(l@ =~= bounded_line(r@, deg_spec(*poly), poly_text_spec(*poly, pnames(inst_body(*m, i)->Some_0))));
                assert(l@.subrange(0, 8) =~= b"bounded "@);
                assert(line_kind(l@));
                assert(l@.drop_last() =~= body);
                assert(cost_mir(*m, cpol(*pol), i, *poly) && total_mir(*m, cpol(*pol), i, *poly));
                assert(bounded_ok(*m, *pol, l@));
                lemma_acc_mono(*m, *pol, acc@, l);
            }
            acc.push(l);
            return Ok(());
        }
    }
    if whys.len() == 0 { return Err(cat(b"analyze gave no summary and no reason: ", r.as_slice())); }
    match why_text(&whys[0]) {
        Some(w) => none_line(Ghost(*m), Ghost(*pol), acc, r, w.as_slice()),
        None => Err(cat(b"analyze gave no summary and no reason: ", r.as_slice())),
    }
}

// ------------------------------------------------------------------ relative cost (Task 16, E2/E3/E6 early part)

/// **The relative cost theorem over MIR** (Task 16 F2): `theorem_cost_rel` and the mint theorems carried by
/// `theorem_sim` (same trace, same steps).
pub proof fn theorem_cost_rel_mir(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, b: Poly, mp: Seq<nat>)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[0] == Some(b), ctcore::cost_rel::poly_const(b),
        forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> ctcore::cost_rel::cert_rel_for(p, g as nat, certs[g], sums, k1),
        ctcore::mints::no_mint_fns(p) || ctcore::mints::mint_ok(p, 0, mp),
    ensures cost_rel_mir(m, cpol(pol), infos[0].inst as nat, k1, ctcore::cost_rel::poly_c(b)),
{
    let i = infos[0].inst as nat;
    assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) implies
        (#[trigger] mir_run_fn(m, cpol(pol), i, mir_entry(m, i, args, slots), fuel) matches Some((f, t, n))
            ==> n <= k1 * ctcore::cost_rel::ticks(t) + ctcore::cost_rel::poly_c(b) && ctcore::cost_rel::mints(t) <= 1) by {
        lemma_cost_rel_run(m, pol, root, p, infos, ls, certs, sums, k1, b, mp, args, slots, fuel);
    }
}

proof fn lemma_cost_rel_run(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>, ls: Seq<FnLab>,
    certs: Seq<Cert>, sums: Seq<Option<Poly>>, k1: nat, b: Poly, mp: Seq<nat>, args: Seq<Val>, slots: Seq<Val>, fuel: nat)
    requires lowers(m, pol, root, p, infos), ok_prog(p, ls), certs.len() == p.fns@.len(), sums.len() == p.fns@.len(),
        sums[0] == Some(b), ctcore::cost_rel::poly_const(b),
        forall|g: int| 0 <= g < p.fns@.len() && sums[g] is Some ==> ctcore::cost_rel::cert_rel_for(p, g as nat, certs[g], sums, k1),
        ctcore::mints::no_mint_fns(p) || ctcore::mints::mint_ok(p, 0, mp),
        wt_args(m, infos[0].inst as nat, args, slots),
    ensures ({
        let i = infos[0].inst as nat;
        mir_run_fn(m, cpol(pol), i, mir_entry(m, i, args, slots), fuel) matches Some((f, t, n))
            ==> n <= k1 * ctcore::cost_rel::ticks(t) + ctcore::cost_rel::poly_c(b) && ctcore::cost_rel::mints(t) <= 1
    }),
{
    let i = infos[0].inst as nat;
    if mir_run_fn(m, cpol(pol), i, mir_entry(m, i, args, slots), fuel) is Some {
        lemma_root_shape(m, pol, root, p, infos);
        theorem_sim(m, pol, root, p, infos, 0, args, slots, fuel);
        lemma_entry_premises(m, pol, root, p, infos, 0, args, slots);
        let e = ctcore::sem::init_entry(p, 0, args, slots);
        ctcore::cost_rel::theorem_cost_rel(p, ls, certs, sums, k1, 0, args, slots, fuel, b);
        ctcore::cost_rel::lemma_poly_c(e, b);
        if ctcore::mints::no_mint_fns(p) {
            ctcore::mints::theorem_no_mint(p, 0, 0, e, fuel);
        } else {
            ctcore::mints::theorem_mint_once(p, 0, mp, 0, e, fuel);
            if mp.len() > 0 { assert(ctcore::mints::mint_block_ok(p, 0, mp, 0)); }
        }
    }
}

/// No fn of `p` is mint-marked.
fn no_mints(p: &c::Program) -> (r: bool)
    ensures r ==> ctcore::mints::no_mint_fns(*p),
{
    let mut g: usize = 0;
    while g < p.fns.len()
        invariant g <= p.fns@.len(), forall|h: int| 0 <= h < g ==> !(#[trigger] p.fns@[h].mark is Mint),
        decreases p.fns.len() - g,
    {
        if matches!(p.fns[g].mark, c::Mark::Mint) { return false; }
        g += 1;
    }
    true
}

/// The successors of a core terminator.
fn term_succs(t: &c::Term) -> Vec<usize> {
    let mut v: Vec<usize> = Vec::new();
    match t {
        c::Term::Goto(b) => v.push(*b),
        c::Term::Assert(_, _, b) => v.push(*b),
        c::Term::Call(_, _, _, b) => v.push(*b),
        c::Term::Switch(_, ts, o) => {
            v.push(*o);
            let mut j: usize = 0;
            while j < ts.len() decreases ts.len() - j { v.push(ts[j].1); j += 1; }
        },
        _ => {},
    }
    v
}

/// The blocks of `body` reachable from `s` (itself included), by at most one pass per block.
#[verifier::loop_isolation(false)]
fn reach(body: &c::Body, s: usize) -> Vec<bool> {
    let n = body.blocks.len();
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < n decreases n - seen.len() { seen.push(false); }
    if s < n && s < seen.len() { seen.set(s, true); }
    let mut pass: usize = 0;
    while pass < n
        decreases n - pass,
    {
        let mut changed = false;
        let mut x: usize = 0;
        while x < n
            decreases n - x,
        {
            if x < seen.len() && seen[x] && x < body.blocks.len() {
                let ss = term_succs(&body.blocks[x].term);
                let mut j: usize = 0;
                while j < ss.len()
                    decreases ss.len() - j,
                {
                    let t = ss[j];
                    if t < seen.len() && !seen[t] { seen.set(t, true); changed = true; }
                    j += 1;
                }
            }
            x += 1;
        }
        if !changed { break; }
        pass += 1;
    }
    seen
}

/// A call of a mint-marked fn.
fn calls_mint(p: &c::Program, t: &c::Term) -> bool {
    match t {
        c::Term::Call(c::Callee::Fn(h), _, _, _) => *h < p.fns.len() && matches!(p.fns[*h].mark, c::Mark::Mint),
        _ => false,
    }
}

/// E6's early part (Task 16 F4, a refusal only): why root fn 0 may not mint, in this order: a fn other than the root
/// mints or calls the root (`MintOutsideRoot`); a mint call on a cycle of the root (`MintInCycle`); two mint calls on
/// one path (`MintTwice`); a mint when the root is not the shell's `turn` (`turn` false: `MintOutsideTurn`). `None` when
/// no fn is mint-marked, or the root is the turn root and the refusals above pass.
#[verifier::loop_isolation(false)]
fn mint_why(p: &c::Program, turn: bool) -> Option<&'static [u8]> {
    let n = p.fns.len();
    if n == 0 { return None; }
    let mut any = false;
    let mut g: usize = 0;
    while g < n
        decreases n - g,
    {
        if matches!(p.fns[g].mark, c::Mark::Mint) { any = true; }
        g += 1;
    }
    let mut g: usize = 0;
    while g < n
        decreases n - g,
    {
        let mut b: usize = 0;
        while b < p.fns[g].blocks.len()
            decreases p.fns@[g as int].blocks@.len() - b,
        {
            let t = &p.fns[g].blocks[b].term;
            if g != 0 && calls_mint(p, t) { return Some(b"MintOutsideRoot"); }
            if any {
                if let c::Term::Call(c::Callee::Fn(h), _, _, _) = t {
                    if *h == 0 { return Some(b"MintOutsideRoot"); }
                }
            }
            b += 1;
        }
        g += 1;
    }
    if !any { return None; }
    let body = &p.fns[0];
    let mut b: usize = 0;
    while b < body.blocks.len()
        decreases body.blocks.len() - b,
    {
        if calls_mint(p, &body.blocks[b].term) {
            if let c::Term::Call(_, _, _, next) = &body.blocks[b].term {
                let rs = reach(body, *next);
                if b < rs.len() && rs[b] { return Some(b"MintInCycle"); }
                let mut x: usize = 0;
                while x < body.blocks.len()
                    decreases body.blocks.len() - x,
                {
                    if x < rs.len() && rs[x] && calls_mint(p, &body.blocks[x].term) { return Some(b"MintTwice"); }
                    x += 1;
                }
            }
        }
        b += 1;
    }
    if turn { None } else { Some(b"MintOutsideTurn") }
}

/// `r[j..]` is `turn`, ending the path or followed by its own `::<..>` generics.
fn turn_at(r: &Vec<u8>, j: usize) -> bool {
    if j > r.len() || r.len() - j < 4 { return false; }
    if !(r[j] == 116 && r[j + 1] == 117 && r[j + 2] == 114 && r[j + 3] == 110) { return false; }
    let e = j + 4;
    e == r.len() || (r.len() - e >= 3 && r[e] == 58 && r[e + 1] == 58 && r[e + 2] == 60)
}

/// The shell's turn root (E6, §5.2 rule 4): `shell::server::Server::turn` (the item's key when its impl has no type
/// parameter), or `shell::server::Server::<..>::turn` with or without a `::<..>` of its own. The path is the root's key as
/// the lowering names it; a looser match only widens which root may mint, and `mint_potential` validates every program it
/// passes (the name carries no soundness).
fn is_turn_root(r: &Vec<u8>) -> bool {
    if !crate::policy::starts_pub(r, b"shell::server::Server::") { return false; }
    if turn_at(r, 23) { return true; }
    let mut j: usize = 23;
    while j < r.len()
        decreases r.len() - j,
    {
        // ">::" then `turn`
        if r[j] == 62 && r.len() - j >= 3 && r[j + 1] == 58 && r[j + 2] == 58 && turn_at(r, j + 3) { return true; }
        j += 1;
    }
    false
}

/// A mint potential's flags as the spec reads them.
spec fn mp_seq(mp: &Vec<usize>) -> Seq<nat> { mp@.map_values(|x: usize| x as nat) }

fn mpa(mp: &Vec<usize>, b: usize) -> (r: usize)
    ensures r as nat == ctcore::mints::mp_at(mp_seq(mp), b as nat),
{
    if b < mp.len() { mp[b] } else { 0 }
}

/// `mint_block_ok` of fn 0's block `b`, exec.
fn mint_block(p: &c::Program, mp: &Vec<usize>, b: usize) -> (r: bool)
    requires p.fns@.len() > 0, b < p.fns@[0].blocks@.len(),
    ensures r ==> ctcore::mints::mint_block_ok(*p, 0, mp_seq(mp), b as nat),
{
    let t = mpa(mp, b);
    if t > 1 { return false; }
    match &p.fns[0].blocks[b].term {
        c::Term::Goto(b2) => mpa(mp, *b2) <= t,
        c::Term::Assert(_, _, b2) => mpa(mp, *b2) <= t,
        c::Term::Switch(_, ts, o) => {
            if mpa(mp, *o) > t { return false; }
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(),
                    t as nat == ctcore::mints::mp_at(mp_seq(mp), b as nat),
                    forall|j: int| 0 <= j < k ==> ctcore::mints::mp_at(mp_seq(mp), (#[trigger] ts@[j]).1 as nat) <= t as nat,
                decreases ts.len() - k,
            {
                if mpa(mp, ts[k].1) > t { return false; }
                k += 1;
            }
            true
        },
        c::Term::Call(c::Callee::Intr(_), _, _, next) => mpa(mp, *next) <= t,
        c::Term::Call(c::Callee::Fn(h), _, _, next) => {
            if *h >= p.fns.len() || *h == 0 { return false; }
            if matches!(p.fns[*h].mark, c::Mark::Mint) { mpa(mp, *next) < t } else { mpa(mp, *next) <= t }
        },
        c::Term::Return => true,
        c::Term::Abort => true,
    }
}

/// The exec validator of `mints::mint_ok` for root fn 0 (E6): the candidate flag of block `b` is 1 iff a mint call block
/// is reachable from `b` (itself included), then every `clean_fn` and `mint_block_ok` conjunct is checked. `None` when the
/// candidate does not satisfy them (the root recurses, a call target is out of range, ...).
#[verifier::loop_isolation(false)]
fn mint_potential(p: &c::Program) -> (r: Option<Vec<usize>>)
    ensures r matches Some(v) ==> ctcore::mints::mint_ok(*p, 0, mp_seq(&v)),
{
    if p.fns.len() == 0 { return None; }
    let body = &p.fns[0];
    let n = body.blocks.len();
    let mut mp: Vec<usize> = Vec::new();
    let mut b: usize = 0;
    while b < n
        invariant n == p.fns@[0].blocks@.len(), mp@.len() == b, b <= n,
        decreases n - b,
    {
        let rs = reach(body, b);
        let mut hit = false;
        let mut x: usize = 0;
        while x < n
            decreases n - x,
        {
            if x < rs.len() && rs[x] && calls_mint(p, &body.blocks[x].term) { hit = true; }
            x += 1;
        }
        mp.push(if hit { 1 } else { 0 });
        b += 1;
    }
    let mut g: usize = 1;
    while g < p.fns.len()
        invariant 1 <= g, forall|h: nat| 1 <= h < g ==> #[trigger] ctcore::mints::clean_fn(*p, 0, h),
        decreases p.fns.len() - g,
    {
        let mut c: usize = 0;
        while c < p.fns[g].blocks.len()
            invariant c <= p.fns@[g as int].blocks@.len(), g < p.fns@.len(),
                forall|k: int| 0 <= k < c ==> (#[trigger] p.fns@[g as int].blocks@[k].term matches c::Term::Call(c::Callee::Fn(h), _, _, _) ==>
                    (h as nat) < p.fns@.len() && h as nat != 0 && !(p.fns@[h as int].mark is Mint)),
            decreases p.fns@[g as int].blocks@.len() - c,
        {
            if let c::Term::Call(c::Callee::Fn(h), _, _, _) = &p.fns[g].blocks[c].term {
                if *h >= p.fns.len() || *h == 0 || matches!(p.fns[*h].mark, c::Mark::Mint) { return None; }
            }
            c += 1;
        }
        g += 1;
    }
    let mut b: usize = 0;
    while b < mp.len()
        invariant mp@.len() == p.fns@[0].blocks@.len(), b <= mp@.len(), p.fns@.len() > 0,
            forall|k: nat| k < b ==> #[trigger] ctcore::mints::mint_block_ok(*p, 0, mp_seq(&mp), k),
        decreases mp.len() - b,
    {
        if !mint_block(p, &mp, b) { return None; }
        b += 1;
    }
    Some(mp)
}

/// A constant polynomial's value: `None` if it reads an atom or overflows.
fn const_value(q: &ctcore::cost::Poly) -> (r: Option<u64>)
    ensures r matches Some(v) ==> ctcore::cost_rel::poly_const(*q) && ctcore::cost_rel::poly_c(*q) == v as nat,
{
    let ms = &q.monos;
    let mut acc: u64 = 0;
    let mut i: usize = ms.len();
    while i > 0
        invariant i <= ms@.len(), acc as nat == ctcore::cost_rel::monos_c(ms@.subrange(i as int, ms@.len() as int)),
            forall|k: int| i <= k < ms@.len() ==> (#[trigger] ms@[k]).atoms@.len() == 0,
        decreases i,
    {
        proof { assert(ms@.subrange(i - 1, ms@.len() as int).drop_first() =~= ms@.subrange(i as int, ms@.len() as int)); }
        i -= 1;
        if ms[i].atoms.len() != 0 { return None; }
        acc = match acc.checked_add(ms[i].coef) { Some(v) => v, None => return None };
    }
    proof { assert(ms@.subrange(0, ms@.len() as int) =~= ms@); }
    Some(acc)
}

/// One relative-cost root's line: `cost-rel <path> k1=<k1> k0=<k0>`, or `none <path> <why>`.
fn cost_rel_root(m: &MirCrate, pol: &Policy, r: &Vec<u8>, keys: &mut Keys, acc: &mut Vec<Vec<u8>>) -> (res: Result<(), Vec<u8>>)
    requires acc_ok(*m, *pol, old(acc)@),
    ensures res is Ok ==> acc_ok(*m, *pol, final(acc)@),
{
    let (p, _infos) = match lower(m, pol, r.as_slice(), keys) {
        Ok(x) => x,
        Err(es) => {
            let mut k: usize = 0;
            while k < es.len() decreases es.len() - k {
                if let Reject::Root { .. } = &es[k] { return Err(tr_text(&es[k])); }
                k += 1;
            }
            if es.len() == 0 { return Err(cat(b"no translation reject text: ", r.as_slice())); }
            let gs = glue_sites(m, pol, r);
            return none_line(Ghost(*m), Ghost(*pol), acc, r, tr_text(&remap(&gs, &es[0])).as_slice());
        },
    };
    // every local public: no declared secret binds a cost run, and recursion needs no label inference
    let mut ls: Vec<ctcore::ct::FnLab> = Vec::new();
    let mut f: usize = 0;
    while f < p.fns.len() decreases p.fns.len() - f {
        let n = p.fns[f].locals.len();
        let mut l: Vec<bool> = Vec::new();
        while l.len() < n decreases n - l.len() { l.push(false); }
        ls.push(ctcore::ct::FnLab { locals: l });
        f += 1;
    }
    if !ctcore::check::check_prog(&p, &ls) { return none_line(Ghost(*m), Ghost(*pol), acc, r, b"NotTyped"); }
    let turn = is_turn_root(r);
    if let Some(why) = mint_why(&p, turn) { return none_line(Ghost(*m), Ghost(*pol), acc, r, why); }
    // the turn root may mint (once per run): the validated potential; every other passing program has no mint
    let nm = no_mints(&p);
    let mut mp: Vec<usize> = Vec::new();
    if !nm {
        if !turn { return Err(cat(b"mint_why passed a minting program: ", r.as_slice())); }
        match mint_potential(&p) {
            Some(v) => { mp = v; },
            None => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"MintNotOnce"),
        }
    }
    let (k1, sums, _certs) = match ctcore::infer_rel::analyze_rel(&p) {
        Ok(x) => x,
        Err(ctcore::infer_rel::RelWhy::NotConstant) => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"UnpaidLinear"),
        Err(ctcore::infer_rel::RelWhy::NotWf) => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"NotWf"),
        Err(ctcore::infer_rel::RelWhy::UnpaidCycle) => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"UnpaidCycle"),
        Err(ctcore::infer_rel::RelWhy::Unvalidated) => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"Unvalidated"),
    };
    if sums.len() == 0 { return Err(cat(b"analyze_rel: no root summary: ", r.as_slice())); }
    let poly = match &sums[0] { Some(q) => q, None => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"Unvalidated") };
    let k0 = match const_value(poly) { Some(v) => v, None => return none_line(Ghost(*m), Ghost(*pol), acc, r, b"RootNotConstant") };
    proof {
        lemma_root_claim(*m, *pol, r@, p, _infos@, ls@);
        theorem_cost_rel_mir(*m, *pol, r@, p, _infos@, ls@, _certs@, sums@, k1 as nat, *poly, if nm { Seq::<nat>::empty() } else { mp_seq(&mp) });
    }
    let mut l = Vec::new();
    put(&mut l, b"cost-rel ");
    put(&mut l, r.as_slice());
    put(&mut l, b" k1=");
    let d1 = dec(k1);
    put(&mut l, d1.as_slice());
    put(&mut l, b" k0=");
    let d0 = dec(k0);
    put(&mut l, d0.as_slice());
    if has_nl(l.as_slice()) { return Err(cat(b"a cost-rel line holds a newline: ", r.as_slice())); }
    let ghost body = l@;
    l.push(10u8);
    if crate::policy::starts_pub(&l, b"root ") || crate::policy::starts_pub(&l, b"pass ") || crate::policy::starts_pub(&l, b"bounded ")
        || crate::policy::starts_pub(&l, b"declassify ") {
        return Err(cat(b"a cost-rel line looks like another claim: ", r.as_slice()));
    }
    proof {
        assert(l@ =~= cost_rel_line(r@, k1 as nat, k0 as nat));
        assert(l@.subrange(0, 9) =~= b"cost-rel "@);
        assert(line_kind(l@));
        assert(l@.drop_last() =~= body);
        assert(cost_rel_ok(*m, *pol, l@));
        lemma_acc_mono(*m, *pol, acc@, l);
    }
    acc.push(l);
    Ok(())
}

/// A translated selftest root: its program and instance, or why it has none.
type Lowered = Vec<(Vec<u8>, Result<(c::Program, usize), Vec<u8>>)>;

/// What the selftest's cache knows of a translated root.
pub open spec fn lowered_ok(m: MirCrate, pol: Policy, path: Seq<u8>, lo: Result<(c::Program, usize), Vec<u8>>) -> bool {
    lo matches Ok((p, i)) ==> root_of(m, path, i as nat) && in_subset(m, cpol(pol), i as nat) && p.fns@.len() > 0
}

/// A lowered root is in the subset, and its program's fn 0 is its image.
proof fn lemma_lowered(m: MirCrate, pol: Policy, root: Seq<u8>, p: c::Program, infos: Seq<FnInfo>)
    requires lowers(m, pol, root, p, infos),
    ensures infos.len() >= 1, root_of(m, root, infos[0].inst as nat), in_subset(m, cpol(pol), infos[0].inst as nat), p.fns@.len() > 0,
{
    let rs = choose|rs: Seq<Seq<bool>>| lowers_rs(m, pol, root, p, infos, rs);
    assert(lowers_rs(m, pol, root, p, infos, rs));
    crate::lower_fn::theorem_lowers_in_subset(m, pol, root, p, infos, 0);
}

/// The witness of a `pass .. steps=` line's claim.
proof fn lemma_pass_steps(m: MirCrate, pol: Policy, path: Seq<u8>, i: nat, args: Seq<Val>, slots: Seq<Val>, n: nat, o: Out)
    requires root_of(m, path, i), wt_args(m, i, args, slots), o == mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat),
        o matches Out::Done(_, _, k) && k == n,
    ensures pass_ok(m, pol, pass_steps_line(path, n)),
{
}

/// The witness of a `pass .. panic` line's claim.
proof fn lemma_pass_panic(m: MirCrate, pol: Policy, path: Seq<u8>, i: nat, args: Seq<Val>, slots: Seq<Val>, o: Out)
    requires root_of(m, path, i), wt_args(m, i, args, slots), o == mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat),
        o is Panic,
    ensures pass_ok(m, pol, pass_panic_line(path)),
{
    assert(pass_steps_line(path, 0) == pass_steps_line(path, 0));
}

/// Adds the claim line `pass <path> steps=<n>` (`Some(n)`) or `pass <path> panic` (`None`).
fn pass_line(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(i): Ghost<nat>, Ghost(args): Ghost<Seq<Val>>,
    Ghost(slots): Ghost<Seq<Val>>, acc: &mut Vec<Vec<u8>>, path: &Vec<u8>, steps: Option<u64>) -> (r: Result<(), Vec<u8>>)
    requires acc_ok(m, pol, old(acc)@), root_of(m, path@, i), wt_args(m, i, args, slots),
        ({
            let o = mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat);
            match steps { Some(n) => (o matches Out::Done(_, _, k) && k == n as nat), None => o is Panic }
        }),
    ensures r is Ok ==> acc_ok(m, pol, final(acc)@),
{
    let l = pass_text(path, steps);
    if !crate::policy::starts_pub(&l, b"pass ") || crate::policy::starts_pub(&l, b"root ") || crate::policy::starts_pub(&l, b"bounded ")
        || crate::policy::starts_pub(&l, b"cost-rel ") || crate::policy::starts_pub(&l, b"declassify ") {
        return Err(cat(b"a pass line does not start `pass `: ", path.as_slice()));
    }
    proof {
        assert(line_kind(l@));
        let o = mir_run(m, cpol(pol), i, mir_entry(m, i, args, slots), crate::vectors::FUEL as nat);
        match steps {
            Some(n) => lemma_pass_steps(m, pol, path@, i, args, slots, n as nat, o),
            None => lemma_pass_panic(m, pol, path@, i, args, slots, o),
        }
        lemma_acc_mono(m, pol, old(acc)@, l);
    }
    let ghost a0 = acc@;
    acc.push(l);
    proof { lemma_sub_push(a0, acc@.last()); assert(acc@ == a0.push(acc@.last())); }
    Ok(())
}

/// The text of a `pass` line, with its `\n`.
fn pass_text(path: &Vec<u8>, steps: Option<u64>) -> (l: Vec<u8>)
    ensures l@ == match steps { Some(n) => pass_steps_line(path@, n as nat), None => pass_panic_line(path@) },
        l@.len() > 0, l@.last() == 10u8, no_nl(l@.drop_last()),
{
    let mut b = Vec::new();
    put(&mut b, b"pass ");
    put(&mut b, path.as_slice());
    match steps {
        Some(n) => { put(&mut b, b" steps="); put(&mut b, dec(n).as_slice()); },
        None => put(&mut b, b" panic"),
    }
    let ghost bb = match steps { Some(n) => b"pass "@ + path@ + b" steps="@ + digits(n as nat), None => b"pass "@ + path@ + b" panic"@ };
    proof { assert(b@ =~= bb); }
    let mut l = Vec::new();
    put_clean(&mut l, b.as_slice());
    let ghost c0 = l@;
    l.push(10u8);
    proof {
        lemma_clean_no_nl(b@);
        assert(c0 =~= clean(bb));
        assert(l@ =~= clean(bb) + seq![10u8]);
        assert(l@.drop_last() =~= c0);
    }
    l
}

/// A `fail <path> <why>` line.
fn fail_line(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, acc: &mut Vec<Vec<u8>>, path: &Vec<u8>, why: &[u8]) -> (r: Result<(), Vec<u8>>)
    requires acc_ok(m, pol, old(acc)@),
    ensures r is Ok ==> acc_ok(m, pol, final(acc)@),
{
    let mut l = cat(b"fail ", path.as_slice());
    put(&mut l, b" ");
    put(&mut l, why);
    info(Ghost(m), Ghost(pol), acc, l.as_slice())
}

/// What a passing vector gives a `pass .. steps=` line: well-typed arguments and the run's steps.
proof fn lemma_passes(m: MirCrate, pol: Policy, i: nat, p: c::Program, v: crate::vectors::VSpec, n: nat)
    requires crate::vectors::passes(m, pol, i, p, v, n),
    ensures crate::vectors::vec_wt(m, i, p, v), crate::vectors::vec_run(m, pol, i, p, v) matches Out::Done(_, _, k) && k == n,
{
    hide(crate::vectors::shape_ok);
}

/// What a passing panic vector gives a `pass .. panic` line.
proof fn lemma_panics(m: MirCrate, pol: Policy, i: nat, p: c::Program, v: crate::vectors::VSpec)
    requires crate::vectors::panics(m, pol, i, p, v),
    ensures crate::vectors::vec_wt(m, i, p, v), crate::vectors::vec_run(m, pol, i, p, v) is Panic,
{
    hide(crate::vectors::shape_ok);
}

/// One vector's line: `pass` when `vectors::check_vector` passes on the root's MIR, else `fail`.
fn selftest_one(m: &MirCrate, pol: &Policy, tb: &Tabs, acc: &mut Vec<Vec<u8>>, path: &Vec<u8>, lo: &Result<(c::Program, usize), Vec<u8>>,
    v: &crate::vectors::Vector) -> (r: Result<(), Vec<u8>>)
    requires acc_ok(*m, *pol, old(acc)@), tabs_ok(*m, *tb), lowered_ok(*m, *pol, path@, *lo),
    ensures r is Ok ==> acc_ok(*m, *pol, final(acc)@),
{
    match lo {
        Ok((p, i)) => {
            let ghost vs = crate::vectors::vector_v(*v);
            let ghost a = crate::vectors::mir_args(p.fns@[0], vs);
            let ghost sl = crate::vectors::mir_slots(p.fns@[0], vs);
            match crate::vectors::check_vector(m, tb, pol, *i, p, v) {
                Ok(Some(steps)) => {
                    proof { lemma_passes(*m, *pol, *i as nat, *p, vs, steps as nat); reveal(crate::vectors::vec_wt); reveal(crate::vectors::vec_run); }
                    pass_line(Ghost(*m), Ghost(*pol), Ghost(*i as nat), Ghost(a), Ghost(sl), acc, path, Some(steps))
                },
                Ok(None) => {
                    proof { lemma_panics(*m, *pol, *i as nat, *p, vs); reveal(crate::vectors::vec_wt); reveal(crate::vectors::vec_run); }
                    pass_line(Ghost(*m), Ghost(*pol), Ghost(*i as nat), Ghost(a), Ghost(sl), acc, path, None)
                },
                Err(why) => fail_line(Ghost(*m), Ghost(*pol), acc, path, why.as_slice()),
            }
        },
        Err(why) => fail_line(Ghost(*m), Ghost(*pol), acc, path, why.as_slice()),
    }
}

/// A root's translation for the selftest cache.
fn lower_root(m: &MirCrate, pol: &Policy, path: &Vec<u8>, keys: &mut Keys) -> (r: Result<(c::Program, usize), Vec<u8>>)
    ensures lowered_ok(*m, *pol, path@, r),
{
    match lower(m, pol, path.as_slice(), keys) {
        Ok((p, infos)) => {
            proof { lemma_lowered(*m, *pol, path@, p, infos@); }
            let i = infos[0].inst;
            Ok((p, i))
        },
        Err(es) => {
            let mut t = cat(b"translation failed: ", crate::text::dec(es.len() as u64).as_slice());
            put(&mut t, b" error(s)");
            if es.len() > 0 {
                put(&mut t, b", first: ");
                put(&mut t, tr_text(&es[0]).as_slice());
            }
            Err(t)
        },
    }
}

/// The selftest: for each vector line of `text` whose path is in the dump's crate, in file order,
/// `pass <path> steps=<n>` (or `pass <path> panic`) when `vectors::check_vector` passes on the
/// path's root, run on `ctmir::sem` by the verified evaluator, else `fail <path> <why>`. A
/// `pass` line is a claim (`pass_ok`). A malformed line, no vector for the crate, or a dump table
/// id past `ID_CAP` is an `Err`. Each path is translated once.
fn selftest(m: &MirCrate, pol: &Policy, text: &Vec<u8>, keys: &mut Keys, acc: &mut Vec<Vec<u8>>) -> (res: Result<(), Vec<u8>>)
    requires acc_ok(*m, *pol, old(acc)@),
    ensures res is Ok ==> acc_ok(*m, *pol, final(acc)@),
{
    let tb = match tabs(m) { Some(t) => t, None => return Err(cat(b"dump: a table id past ID_CAP", b"")) };
    let mut pre = Vec::new();
    put(&mut pre, m.crate_name.as_slice());
    put(&mut pre, b"::");
    let lines = crate::policy::split_exec(text.as_slice(), 10u8);
    let mut done: Lowered = Vec::new();
    let mut any = false;
    let mut n: usize = 0;
    while n < lines.len()
        invariant acc_ok(*m, *pol, acc@), tabs_ok(*m, tb),
            forall|q: int| 0 <= q < done@.len() ==> lowered_ok(*m, *pol, (#[trigger] done@[q]).0@, done@[q].1),
        decreases lines.len() - n,
    {
        let ws = crate::policy::words_exec(lines[n].as_slice());
        // a comment starts at a `#` word that a digit does not follow
        let mut k: usize = 0;
        while k < ws.len() && !(ws[k].len() > 0 && ws[k][0] == 35u8 && !(ws[k].len() > 1 && 48u8 <= ws[k][1] && ws[k][1] <= 57u8))
            invariant k <= ws@.len(),
            decreases ws.len() - k,
        {
            k += 1;
        }
        if k > 0 && crate::policy::starts_pub(&ws[0], pre.as_slice()) {
            any = true;
            let path = &ws[0];
            let v = match crate::vectors::parse_vector(&ws.as_slice()[1..k]) {
                Ok(v) => v,
                Err(e) => {
                    let mut t = cat(b"vectors:", crate::text::dec(n as u64 + 1).as_slice());
                    put(&mut t, b": ");
                    put(&mut t, e.as_slice());
                    return Err(t);
                },
            };
            let mut q: usize = 0;
            while q < done.len() && !bytes_eq(done[q].0.as_slice(), path.as_slice())
                invariant q <= done@.len(),
                decreases done.len() - q,
            {
                q += 1;
            }
            if q == done.len() {
                let lo = lower_root(m, pol, path, keys);
                done.push((copy(path), lo));
            }
            proof { assert(lowered_ok(*m, *pol, done@[q as int].0@, done@[q as int].1)); }
            selftest_one(m, pol, &tb, acc, path, &done[q].1, &v)?;
        }
        n += 1;
    }
    if !any { return Err(cat(b"vectors: no selftest vector for analysed crate ", m.crate_name.as_slice())); }
    Ok(())
}

/// `a < b`, bytewise (as `String`'s order).
fn lt_bytes(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < a.len() && i < b.len()
        decreases a.len() - i,
    {
        if a[i] != b[i] { return a[i] < b[i]; }
        i += 1;
    }
    a.len() < b.len()
}

/// Inserts `x` into the sorted `v` unless it is there.
pub fn insert_sorted(v: &mut Vec<Vec<u8>>, x: Vec<u8>)
    ensures forall|y: Seq<u8>| views(final(v)@).contains(y) <==> (views(old(v)@).contains(y) || y == x@),
{
    let mut k: usize = 0;
    while k < v.len() && lt_bytes(&v[k], &x)
        invariant k <= v@.len(), v@ == old(v)@,
        decreases v.len() - k,
    {
        k += 1;
    }
    if k < v.len() && bytes_eq(v[k].as_slice(), x.as_slice()) {
        proof {
            assert(views(v@)[k as int] == x@);
            assert forall|y: Seq<u8>| views(v@).contains(y) <==> (views(v@).contains(y) || y == x@) by {
                if y == x@ { assert(views(v@)[k as int] == y); }
            }
        }
        return;
    }
    let ghost o = v@;
    v.insert(k, x);
    proof {
        assert(v@ == o.insert(k as int, x));
        assert forall|q: int| 0 <= q < k implies #[trigger] v@[q] == o[q] by {}
        assert forall|q: int| k < q < v@.len() implies #[trigger] v@[q] == o[q - 1] by {}
        assert(v@[k as int] == x);
        assert forall|y: Seq<u8>| views(v@).contains(y) <==> (views(o).contains(y) || y == x@) by {
            if views(v@).contains(y) {
                let q = choose|q: int| 0 <= q < views(v@).len() && views(v@)[q] == y;
                if q < k { assert(views(o)[q] == y); } else if q > k { assert(views(o)[q - 1] == v@[q]@); }
            }
            if views(o).contains(y) {
                let q = choose|q: int| 0 <= q < views(o).len() && views(o)[q] == y;
                if q < k { assert(views(v@)[q] == y); } else { assert(v@[q + 1] == o[q]); assert(views(v@)[q + 1] == y); }
            }
            if y == x@ { assert(views(v@)[k as int] == y); }
        }
        assert(o == old(v)@);
        assert forall|y: Seq<u8>| views(v@).contains(y) <==> (views(old(v)@).contains(y) || y == x@) by {
            assert(views(o) == views(old(v)@));
            assert(views(v@).contains(y) <==> (views(o).contains(y) || y == x@));
        }
    }
}

/// **The pipeline.** The dump's bytes, the manifests' bytes in order, and the mode in; the
/// report's bytes out, or why there is no report. (The lines come out sorted bytewise and
/// distinct, as the old driver's, except in selftest mode, which keeps one line per vector in file
/// order; the ensures does not state the order.)
pub fn pipeline(dump: &[u8], manifests: &Vec<Vec<u8>>, mode: &Mode) -> (r: Result<Vec<u8>, Vec<u8>>)
    ensures
        r is Ok ==> report_sound(dump@, manifests@, *mode, r->Ok_0@),
        // a relative-cost run leaves no budgeted body out
        r is Ok && *mode is CostRel ==> exists|j: Json, m: MirCrate, pol: Policy|
            #![trigger read_as(dump@, j, m), policy_of(views(manifests@), pol)]
            print(j) == dump@ && read_as(dump@, j, m) && policy_of(views(manifests@), pol)
                && crate::budget_cover::budget_covered(m, pol),
{
    let j = match parse(dump) { Some(j) => j, None => return Err(cat(b"dump: not JSON in the dump's subset", b"")) };
    let ghost jj = j;
    let m = match decode(j) { Some(m) => m, None => return Err(cat(b"dump: does not decode as a MIR crate", b"")) };
    let ghost m0 = m;
    let pol = parse_manifests(manifests)?;
    let m = match crate::unbox::unbox(m) { Some(m) => m, None => return Err(cat(b"dump: no type ()", b"")) };
    proof {
        lemma_dump_crate(jj, m0);
        assert(read_as(dump@, jj, m));
    }
    let mut k: usize = 0;
    while k < pol.ghost_unit.len()
        decreases pol.ghost_unit.len() - k,
    {
        if names_crate(&pol.ghost_unit[k], &m.crate_name) && !bytes_eq(pol.ghost_unit[k].as_slice(), b"ct_fixtures::ct::ghost_fallback") {
            return Err(cat(b"a ghost line inside the analysed crate: ", pol.ghost_unit[k].as_slice()));
        }
        k += 1;
    }
    let mut acc: Vec<Vec<u8>> = Vec::new();
    let mut keys: Keys = crate::lower_term::no_keys();
    match mode {
        Mode::Check => {
            let mut cks: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
            let tb = match tabs(&m) { Some(t) => t, None => return Err(cat(b"dump: a table id past ID_CAP", b"")) };
            let mut any = false;
            let mut k: usize = 0;
            while k < pol.roots.len()
                invariant acc_ok(m, pol, acc@), tabs_ok(m, tb),
                decreases pol.roots.len() - k,
            {
                if has_prefix_root(&pol.roots[k], &m.crate_name) {
                    any = true;
                    check_root(&m, &tb, &pol, &pol.roots[k], &mut keys, &mut acc, &mut cks)?;
                }
                k += 1;
            }
            if !any { return Err(cat(b"no manifest root for analysed crate ", m.crate_name.as_slice())); }
        },
        Mode::Cost => {
            let tb = match tabs(&m) { Some(t) => t, None => return Err(cat(b"dump: a table id past ID_CAP", b"")) };
            let mut k: usize = 0;
            while k < pol.cost_roots.len()
                invariant acc_ok(m, pol, acc@), tabs_ok(m, tb),
                decreases pol.cost_roots.len() - k,
            {
                if has_prefix_root(&pol.cost_roots[k], &m.crate_name) {
                    cost_root(&m, &tb, &pol, &pol.cost_roots[k], &mut keys, &mut acc)?;
                }
                k += 1;
            }
        },
        Mode::CostRel => {
            if let Some(q) = crate::budget_cover::uncovered(&m, &pol) {
                return Err(cat(b"a fn that takes the Budget is no cost-root: ", crate::budget_cover::x_root_name(&m, q).as_slice()));
            }
            let mut k: usize = 0;
            while k < pol.cost_roots.len()
                invariant acc_ok(m, pol, acc@),
                decreases pol.cost_roots.len() - k,
            {
                if has_prefix_root(&pol.cost_roots[k], &m.crate_name) || crate::budget_cover::own_key(&m, &pol.cost_roots[k]) {
                    // a key map per root: two roots' programs may read one generic key at different types
                    keys = crate::lower_term::next_root(keys);
                    cost_rel_root(&m, &pol, &pol.cost_roots[k], &mut keys, &mut acc)?;
                }
                k += 1;
            }
        },
        Mode::Selftest(text) => {
            selftest(&m, &pol, text, &mut keys, &mut acc)?;
            if !crate::declass::decl_once_exec(&acc) { return Err(cat(b"a declassify line occurs twice", b"")); }
            // in file order, one line per vector (no sort, no dedupe: two vectors may print alike)
            let mut out: Vec<u8> = Vec::new();
            let mut k: usize = 0;
            while k < acc.len()
                invariant k <= acc@.len(), out@ == views(acc@).subrange(0, k as int).flatten_alt(),
                decreases acc.len() - k,
            {
                put(&mut out, acc[k].as_slice());
                k += 1;
                proof { assert(views(acc@).subrange(0, k as int).drop_last() =~= views(acc@).subrange(0, k - 1)); }
            }
            proof {
                let lines = views(acc@);
                assert(lines.subrange(0, acc@.len() as int) =~= lines);
                lines.lemma_flatten_and_flatten_alt_are_equivalent();
                assert forall|q: int| 0 <= q < lines.len() implies line_ok(m, pol, #[trigger] lines[q], lines) by {
                    assert(lines[q] == acc@[q]@);
                }
                assert forall|j2: Json| #[trigger] print(j2) == dump@ implies jeq(j2, jj) by {
                    crate::json_inj::theorem_print_injective(j2, jj);
                }
                assert(report_sound(dump@, manifests@, *mode, out@));
            }
            return Ok(out);
        },
    }
    // sorted, distinct
    let mut sorted: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < acc.len()
        invariant k <= acc@.len(),
            forall|y: Seq<u8>| views(sorted@).contains(y) ==> views(acc@).contains(y),
            forall|q: int| 0 <= q < k ==> views(sorted@).contains(#[trigger] acc@[q]@),
        decreases acc.len() - k,
    {
        proof { assert(views(acc@)[k as int] == acc@[k as int]@); }
        insert_sorted(&mut sorted, copy(&acc[k]));
        k += 1;
    }
    if !crate::declass::decl_once_exec(&sorted) { return Err(cat(b"a declassify line occurs twice", b"")); }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < sorted.len()
        invariant k <= sorted@.len(), out@ == views(sorted@).subrange(0, k as int).flatten_alt(),
        decreases sorted.len() - k,
    {
        put(&mut out, sorted[k].as_slice());
        k += 1;
        proof { assert(views(sorted@).subrange(0, k as int).drop_last() =~= views(sorted@).subrange(0, k - 1)); }
    }
    proof {
        let lines = views(sorted@);
        assert(lines.subrange(0, sorted@.len() as int) =~= lines);
        lines.lemma_flatten_and_flatten_alt_are_equivalent();
        assert forall|y: Seq<u8>| views(acc@).contains(y) implies lines.contains(y) by {
            let q = choose|q: int| 0 <= q < views(acc@).len() && views(acc@)[q] == y;
            assert(views(sorted@).contains(acc@[q]@));
        }
        assert forall|q: int| 0 <= q < lines.len() implies line_ok(m, pol, #[trigger] lines[q], lines) by {
            assert(views(acc@).contains(lines[q]));
            let a = choose|a: int| 0 <= a < views(acc@).len() && views(acc@)[a] == lines[q];
            assert(line_ok(m, pol, acc@[a]@, views(acc@)));
            lemma_line_mono(m, pol, lines[q], views(acc@), lines);
        }
        assert forall|j2: Json| #[trigger] print(j2) == dump@ implies jeq(j2, jj) by {
            crate::json_inj::theorem_print_injective(j2, jj);
        }
        assert(report_sound(dump@, manifests@, *mode, out@));
    }
    Ok(out)
}

} // verus!
