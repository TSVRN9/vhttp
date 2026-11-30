//! E9's per-instance checks (verified against `e9`'s spec): the defining rows, `marked`, the stub classes, the edges
//! out of an instance (`x_succs`, complete) and `local_ok` (`x_local`, sound).
#[allow(unused_imports)]
use crate::e9::*;
#[allow(unused_imports)]
use crate::e9_rec::*;
use crate::json::bytes_eq;
use crate::look::{x_callee_of, x_inst_idx, x_rigid};
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find;
use crate::lower_fn::trim;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::starts;
use crate::policy::starts_pub;
#[cfg(verus_keep_ghost)]
use crate::rel::trim_spec;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, find, inst_idx, rigid};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ lookups

pub fn x_mark_at(e: &E9Rec, d: DefId) -> (r: Option<usize>)
    ensures match r { Some(q) => q < e.marks@.len() && mark_at(*e, d) == Some(e.marks@[q as int]), None => mark_at(*e, d) is None },
{
    let mut i: usize = 0;
    while i < e.marks.len()
        invariant i <= e.marks@.len(), forall|l: int| 0 <= l < i ==> (#[trigger] e.marks@[l]).def != d,
        decreases e.marks.len() - i,
    {
        if e.marks[i].def == d {
            proof { lemma_find(e.marks@, |r: Mark| r.def == d, i as nat); }
            return Some(i);
        }
        i += 1;
    }
    proof { lemma_find(e.marks@, |r: Mark| r.def == d, i as nat); }
    None
}

pub fn x_static_row(e: &E9Rec, d: DefId) -> (r: Option<usize>)
    ensures match r { Some(q) => q < e.statics@.len() && static_row(*e, d) == Some(e.statics@[q as int]), None => static_row(*e, d) is None },
{
    let mut i: usize = 0;
    while i < e.statics.len()
        invariant i <= e.statics@.len(), forall|l: int| 0 <= l < i ==> (#[trigger] e.statics@[l]).def != d,
        decreases e.statics.len() - i,
    {
        if e.statics[i].def == d {
            proof { lemma_find(e.statics@, |r: StaticRow| r.def == d, i as nat); }
            return Some(i);
        }
        i += 1;
    }
    proof { lemma_find(e.statics@, |r: StaticRow| r.def == d, i as nat); }
    None
}

pub fn x_mono_row(e: &E9Rec, id: InstanceDef) -> (r: Option<usize>)
    ensures match r { Some(q) => q < e.mono@.len() && mono_row(*e, id) == Some(e.mono@[q as int]), None => mono_row(*e, id) is None },
{
    let mut i: usize = 0;
    while i < e.mono.len()
        invariant i <= e.mono@.len(), forall|l: int| 0 <= l < i ==> (#[trigger] e.mono@[l]).inst != id,
        decreases e.mono.len() - i,
    {
        if e.mono[i].inst == id {
            proof { lemma_find(e.mono@, |r: MonoRow| r.inst == id, i as nat); }
            return Some(i);
        }
        i += 1;
    }
    proof { lemma_find(e.mono@, |r: MonoRow| r.inst == id, i as nat); }
    None
}

/// The row of hash `h` with an expansion chain in `marks`, by index.
fn x_local_row(e: &E9Rec, h: &Vec<u8>) -> (r: Option<usize>)
    ensures match r {
        Some(q) => q < e.marks@.len() && find(e.marks@, local_p(h@)) == Some(q as nat),
        None => find(e.marks@, local_p(h@)) is None,
    },
{
    let mut i: usize = 0;
    while i < e.marks.len()
        invariant i <= e.marks@.len(), forall|l: int| 0 <= l < i ==> !((#[trigger] e.marks@[l]).hash@ == h@ && e.marks@[l].expn is Some),
        decreases e.marks.len() - i,
    {
        if e.marks[i].expn.is_some() && bytes_eq(e.marks[i].hash.as_slice(), h.as_slice()) {
            proof { lemma_find(e.marks@, local_p(h@), i as nat); }
            return Some(i);
        }
        i += 1;
    }
    proof { lemma_find(e.marks@, local_p(h@), i as nat); }
    None
}

pub fn x_local_in(ds: &Vec<Dump9>, k: &Vec<u8>, h: &Vec<u8>) -> (r: Option<(usize, usize)>)
    ensures match r {
        Some((y, q)) => y < ds@.len() && q < ds@[y as int].e.marks@.len()
            && local_in(ds@, k@, h@, 0) == Some((y as nat, ds@[y as int].e.marks@[q as int])),
        None => local_in(ds@, k@, h@, 0) is None,
    },
{
    let mut y: usize = 0;
    while y < ds.len()
        invariant y <= ds@.len(), local_in(ds@, k@, h@, 0) == local_in(ds@, k@, h@, y as nat),
        decreases ds.len() - y,
    {
        if bytes_eq(ds[y].m.crate_name.as_slice(), k.as_slice()) {
            match x_local_row(&ds[y].e, h) {
                Some(q) => { return Some((y, q)); },
                None => {},
            }
        }
        y += 1;
    }
    None
}

pub fn x_def_row(ds: &Vec<Dump9>, x: usize, j: usize) -> (r: Option<(usize, usize)>)
    requires x < ds@.len(), j < ds@[x as int].m.insts@.len(),
    ensures match r {
        Some((y, q)) => y < ds@.len() && q < ds@[y as int].e.marks@.len()
            && def_row(ds@, x as nat, j as nat) == Some((y as nat, ds@[y as int].e.marks@[q as int])),
        None => def_row(ds@, x as nat, j as nat) is None,
    },
{
    let i = &ds[x].m.insts[j];
    match x_mark_at(&ds[x].e, i.def) {
        Some(q) => x_local_in(ds, &i.krate, &ds[x].e.marks[q].hash),
        None => None,
    }
}

pub fn x_in_ws(ds: &Vec<Dump9>, k: &Vec<u8>) -> (r: bool)
    ensures r == in_ws(ds@, k@),
{
    if bytes_eq(k.as_slice(), b"os") { return false; }
    let mut y: usize = 0;
    while y < ds.len()
        invariant y <= ds@.len(), k@ != b"os"@, forall|l: int| 0 <= l < y ==> (#[trigger] ds@[l]).m.crate_name@ != k@,
        decreases ds.len() - y,
    {
        if bytes_eq(ds[y].m.crate_name.as_slice(), k.as_slice()) { return true; }
        y += 1;
    }
    false
}

// ------------------------------------------------------------------ inside verus!, no escape

fn x_mac_at(es: &Vec<Expn>, q0: usize) -> (r: Option<usize>)
    ensures match r { Some(q) => q < es@.len() && mac_at(es@, q0 as nat) == Some(q as nat), None => mac_at(es@, q0 as nat) is None },
{
    let mut q: usize = q0;
    while q < es.len()
        invariant q0 <= q, mac_at(es@, q0 as nat) == mac_at(es@, q as nat),
        decreases es.len() - q,
    {
        if es[q].mac.is_some() { return Some(q); }
        q += 1;
    }
    None
}

fn x_link_is(l: &Expn, kind: &[u8], krate: &[u8]) -> (r: bool)
    ensures r == link_is(*l, kind@, krate@),
{
    bytes_eq(l.kind.as_slice(), kind) && match &l.krate { Some(k) => bytes_eq(k.as_slice(), krate), None => false }
}

pub proof fn lemma_mac_at(es: Seq<Expn>, q: nat)
    ensures mac_at(es, q) matches Some(c) ==> q <= c < es.len() && es[c as int].mac is Some,
    decreases es.len() - q,
{
    if q < es.len() && es[q as int].mac is None { lemma_mac_at(es, q + 1); }
}

fn x_link_ok(l: &Expn) -> (r: bool)
    ensures r == link_ok(*l),
{
    let k = l.kind.as_slice();
    bytes_eq(k, b"Macro(Attr, \"verifier::inline\")") || bytes_eq(k, b"Macro(Attr, \"verifier::opaque\")")
        || bytes_eq(k, b"Macro(Attr, \"verifier::spinoff_prover\")") || bytes_eq(k, b"Macro(Attr, \"verifier::when_used_as_spec\")")
        || bytes_eq(k, b"Macro(Attr, \"ct::secret\")") || bytes_eq(k, b"Macro(Attr, \"ct::public\")")
}

fn x_verus_after(es: &Vec<Expn>, q0: usize) -> (r: bool)
    ensures r == verus_after(es@, q0 as nat),
{
    match x_mac_at(es, q0) {
        Some(c) => {
            proof { lemma_mac_at(es@, q0 as nat); }
            if !x_link_is(&es[c], b"Macro(Bang, \"verus\")", b"verus_builtin_macros") { return false; }
            let mut y: usize = q0;
            while y < c
                invariant q0 <= y <= c, c < es@.len(), mac_at(es@, q0 as nat) == Some(c as nat),
                    forall|z: int| q0 <= z < y ==> link_ok(#[trigger] es@[z]),
                decreases c - y,
            {
                if !x_link_ok(&es[y]) { return false; }
                y += 1;
            }
            true
        },
        None => false,
    }
}

pub fn x_in_verus(r: &Mark) -> (b: bool)
    ensures b == in_verus(*r),
{
    match &r.expn {
        Some(es) => match x_mac_at(es, 0) {
            Some(a) => { let _n = es.len(); x_link_is(&es[a], b"Macro(Bang, \"verus\")", b"verus_builtin_macros")
                || (x_link_is(&es[a], b"Macro(Derive, \"Clone\")", b"core") && match x_mac_at(es, a + 1) {
                    Some(b) => x_link_is(&es[b], b"Macro(Attr, \"derive\")", b"core") && x_verus_after(es, b + 1),
                    None => false,
                }) },
            None => false,
        },
        None => false,
    }
}

/// The innermost link with a macro def is a derive (report text only).
pub fn x_derived(r: &Mark) -> bool {
    match &r.expn {
        Some(es) => match x_mac_at(es, 0) { Some(q) => starts_pub(&es[q].kind, b"Macro(Derive"), None => false },
        None => false,
    }
}

fn x_vattr(t: &Vec<u8>) -> (r: bool)
    ensures r == vattr(t@),
{
    starts_pub(t, b"#[verifier") || starts_pub(t, b"#![verifier") || starts_pub(t, b"#[verus") || starts_pub(t, b"#![verus")
}

fn x_when_used(t: &Vec<u8>) -> (r: bool)
    ensures r == when_used(t@),
{
    let p: &[u8] = b"#[verifier::when_used_as_spec(";
    if !starts_pub(t, p) || t.len() < p.len() + 3 || t[t.len() - 2] != 41u8 || t[t.len() - 1] != 93u8 { return false; }
    let mut q: usize = p.len();
    while q < t.len() - 2
        invariant p@ == b"#[verifier::when_used_as_spec("@, p@.len() <= q <= t@.len() - 2, t@.len() >= p@.len() + 3,
            forall|z: int| p@.len() <= z < q ==> ident_byte(#[trigger] t@[z]),
        decreases t.len() - 2 - q,
    {
        let c = t[q];
        if !((48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122) || c == 95) { return false; }
        q += 1;
    }
    true
}

fn x_exec_benign(t: &Vec<u8>) -> (r: bool)
    ensures r == exec_benign(t@),
{
    let s = t.as_slice();
    bytes_eq(s, b"#[verifier::spinoff_prover]") || bytes_eq(s, b"#[verus::internal(verus_macro)]")
}

fn x_ghost_benign(t: &Vec<u8>) -> (r: bool)
    ensures r == ghost_benign(t@),
{
    let s = t.as_slice();
    bytes_eq(s, b"#[verifier::inline]") || bytes_eq(s, b"#[verifier::opaque]") || x_when_used(t)
        || bytes_eq(s, b"#[verus::internal(open)]") || bytes_eq(s, b"#[verus::internal(closed)]") || bytes_eq(s, b"#[verus::internal(spec)]")
        || bytes_eq(s, b"#[verus::internal(spec(checked))]") || bytes_eq(s, b"#[verus::internal(proof)]")
        || bytes_eq(s, b"#[verus::internal(get_field_many_variants)]")
}

/// Why a def's attributes or a missing row fail `chain_ok`: `Escape`, `GhostAttr` (a ghost-only attribute on a def
/// that runs), `NoDecreases`, `NoMarks`, `Cfg`.
pub enum ChainWhy { Escape, GhostAttr, NoDecreases, NoMarks, Cfg }

fn x_cfg_ok(e: &E9Rec, c: &CfgRec) -> (r: bool)
    ensures r ==> cfg_ok(*e, *c),
{
    if bytes_eq(c.kind.as_slice(), b"trace") {
        match &c.pred { Some(p) => crate::e9_lex::x_pred_ok(p), None => false }
    } else if bytes_eq(c.kind.as_slice(), b"macro") {
        match &c.site { Some(s) => crate::e9_lex::x_lexed_at(e, s), None => false }
    } else { bytes_eq(c.kind.as_slice(), b"attr_trace") }
}

fn x_cfgs_ok(e: &E9Rec, r: &Mark) -> (b: bool)
    ensures b ==> cfgs_ok(*e, *r),
{
    match &r.cfgs {
        Some(cs) => {
            let mut q: usize = 0;
            while q < cs.len()
                invariant q <= cs@.len(), r.cfgs == Some(*cs), forall|z: int| 0 <= z < q ==> cfg_ok(*e, #[trigger] cs@[z]),
                decreases cs.len() - q,
            {
                if !x_cfg_ok(e, &cs[q]) { return false; }
                q += 1;
            }
            true
        },
        None => false,
    }
}

/// `Ok` iff `attrs_ok`.
fn x_attrs_ok(a: &Vec<Vec<u8>>, path: &Vec<u8>, ghost: bool) -> (r: Result<(), ChainWhy>)
    ensures r is Ok ==> attrs_ok(a@, path@, ghost),
{
    let mut q: usize = 0;
    while q < a.len()
        invariant q <= a@.len(),
            forall|l: int| 0 <= l < q && vattr(trim_spec((#[trigger] a@[l])@)) ==>
                exec_benign(trim_spec(a@[l]@)) || (ghost && ghost_benign(trim_spec(a@[l]@)))
                    || (nodecr(trim_spec(a@[l]@)) && path@ == b"shell::run"@),
        decreases a.len() - q,
    {
        let t = trim(&a[q]);
        if x_vattr(&t) && !x_exec_benign(&t) && !(ghost && x_ghost_benign(&t)) {
            if x_ghost_benign(&t) { return Err(ChainWhy::GhostAttr); }
            if !bytes_eq(t.as_slice(), b"#[verifier::exec_allows_no_decreases_clause]") { return Err(ChainWhy::Escape); }
            if !bytes_eq(path.as_slice(), b"shell::run") { return Err(ChainWhy::NoDecreases); }
        }
        q += 1;
    }
    Ok(())
}

/// `chain_ok` with fuel `marks.len() + 1`.
pub fn x_chain_ok(e: &E9Rec, d: DefId) -> (r: Result<(), ChainWhy>)
    ensures r is Ok ==> chain_ok(*e, d, e.marks@.len() + 1),
{
    let mut cur = d;
    let mut fuel: usize = if e.marks.len() < usize::MAX { e.marks.len() + 1 } else { return Err(ChainWhy::NoMarks) };
    let ghost f0 = fuel as nat;
    while fuel > 0
        invariant f0 == e.marks@.len() + 1, fuel <= f0, chain_ok(*e, cur, fuel as nat) ==> chain_ok(*e, d, f0),
        decreases fuel,
    {
        let q = match x_mark_at(e, cur) { Some(q) => q, None => { return Err(ChainWhy::NoMarks); } };
        let r = &e.marks[q];
        match &r.attrs {
            Some(a) => { x_attrs_ok(a, &r.path, x_has_mode(r))?; },
            None => { return Err(ChainWhy::NoMarks); },
        }
        if !x_cfgs_ok(e, r) { return Err(ChainWhy::Cfg); }
        match r.parent {
            Some(p) => { cur = p; fuel = fuel - 1; },
            None => { return Ok(()); },
        }
    }
    Err(ChainWhy::NoMarks)
}

fn chain_why(w: ChainWhy) -> &'static [u8] {
    match w {
        ChainWhy::Escape => b"Escape",
        ChainWhy::GhostAttr => b"GhostAttr",
        ChainWhy::NoDecreases => b"NoDecreases",
        ChainWhy::NoMarks => b"NoMarks",
        ChainWhy::Cfg => b"Cfg",
    }
}

/// Each dump's `dsrc` code.
pub fn x_dsrc(ds: &Vec<Dump9>) -> (r: Vec<u8>)
    ensures dsrc_ok(ds@, r@),
{
    let mut r: Vec<u8> = Vec::new();
    let mut y: usize = 0;
    while y < ds.len()
        invariant y <= ds@.len(), r@.len() == y, forall|z: int| 0 <= z < y && r@[z] == 0 ==> dump_src_ok(#[trigger] ds@[z]),
        decreases ds.len() - y,
    {
        let c: u8 = if crate::e9_lex::x_lex_bad(&ds[y].e, 0).is_some() { 1 }
            else if let Err(q) = crate::e9_lex::x_expns_ok(&ds[y].e, &ds[y].m.crate_name) {
                if crate::e9_lex::x_cfg_site_ok(&ds[y].e, &ds[y].e.expns[q]) { 2 } else { 4 }
            }
            else if !crate::e9_lex::x_args_ok(&ds[y].e) { 3 } else { 0 };
        r.push(c);
        y += 1;
    }
    r
}

/// `derived`.
fn x_derived_in(r: &Mark) -> (b: bool)
    ensures b == derived(*r),
{
    match &r.expn {
        Some(es) => match x_mac_at(es, 0) {
            Some(a) => { let _n = es.len(); !x_link_is(&es[a], b"Macro(Bang, \"verus\")", b"verus_builtin_macros") },
            None => false,
        },
        None => false,
    }
}

fn x_adt_in_verus(r: &Mark) -> (b: bool)
    ensures b == adt_in_verus(*r),
{
    match &r.expn {
        Some(es) => match x_mac_at(es, 0) {
            Some(a) => { let _n = es.len(); x_link_is(&es[a], b"Macro(Bang, \"verus\")", b"verus_builtin_macros")
                || (x_link_is(&es[a], b"Macro(Attr, \"derive\")", b"core") && x_verus_after(es, a + 1)) },
            None => false,
        },
        None => false,
    }
}

/// `Ok` iff `self_ok`.
fn x_self_ok(e: &E9Rec, r: &Mark) -> (res: Result<(), ChainWhy>)
    ensures res is Ok ==> self_ok(*e, *r),
{
    let p = match r.parent { Some(p) => p, None => { return Err(ChainWhy::NoMarks); } };
    let iq = match x_mark_at(e, p) { Some(q) => q, None => { return Err(ChainWhy::NoMarks); } };
    let a = match e.marks[iq].self_adt { Some(a) => a, None => { return Err(ChainWhy::NoMarks); } };
    let aq = match x_mark_at(e, a) { Some(q) => q, None => { return Err(ChainWhy::NoMarks); } };
    if !x_adt_in_verus(&e.marks[aq]) { return Err(ChainWhy::Escape); }
    x_chain_ok(e, a)
}

/// Why `insts[j]` of dump `x` is not `marked`, or `None` when it is.
/// `dsrc[y]`: 0 when dump `y` is `dump_src_ok`, 1 when its lex is not, 2 when an expansion's macro is not accepted,
/// 4 when a `cfg!`/`cfg_select!` expansion is at no lexed `cfg !` (`CfgSite`), 3 when its arguments are not.
pub open spec fn dsrc_ok(ds: Seq<Dump9>, dsrc: Seq<u8>) -> bool {
    dsrc.len() == ds.len() && forall|y: int| 0 <= y < ds.len() && dsrc[y] == 0 ==> dump_src_ok(#[trigger] ds[y])
}

pub fn x_marked(ds: &Vec<Dump9>, x: usize, j: usize, dsrc: &Vec<u8>) -> (r: Option<&'static [u8]>)
    requires x < ds@.len(), j < ds@[x as int].m.insts@.len(), dsrc_ok(ds@, dsrc@),
    ensures r is None ==> marked(ds@, x as nat, j as nat),
{
    if !x_in_ws(ds, &ds[x].m.insts[j].krate) { return None; }
    match x_def_row(ds, x, j) {
        Some((y, q)) => {
            let r = &ds[y].e.marks[q];
            if !x_in_verus(r) { return Some(if x_derived(r) { b"Derive" } else { b"Unmarked" }); }
            if x_has_mode(r) { return Some(b"GhostMode"); }
            match x_chain_ok(&ds[y].e, r.def) {
                Ok(()) => {},
                Err(w) => { return Some(chain_why(w)); },
            }
            if x_derived_in(r) {
                match x_self_ok(&ds[y].e, r) { Ok(()) => {}, Err(ChainWhy::NoMarks) => { return Some(b"DeriveNoSelf"); }, Err(_) => { return Some(b"DeriveSelf"); } }
            }
            if dsrc[y] == 1 { return Some(b"Lex"); }
            if dsrc[y] == 2 { return Some(b"Macro"); }
            if dsrc[y] == 4 { return Some(b"CfgSite"); }
            if dsrc[y] != 0 { return Some(b"Args"); }
            None
        },
        None => Some(b"NoMarks"),
    }
}

// ------------------------------------------------------------------ stubs

pub fn x_calls_to(m: &MirCrate, f: &Operand) -> (r: Option<usize>)
    ensures match r { Some(t) => calls_to(*m, *f) == Some(t as nat) && t < m.insts@.len(), None => calls_to(*m, *f) is None },
{
    match x_callee_of(m, f) {
        Some((t, _)) => {
            proof {
                let id = m.calls@[find(m.calls@, |r: Call| r.fn_ty == f->Constant_0.const_.ty)->Some_0 as int].resolved->Some_0;
                crate::sem_subset::lemma_find(m.insts@, |x: Inst| x.id == id, 0);
            }
            Some(t)
        },
        None => None,
    }
}

fn x_panic_body(m: &MirCrate, k: usize) -> (r: bool)
    requires k < m.insts@.len(),
    ensures r == panic_body(*m, k as nat),
{
    match &m.insts[k].body {
        Some(b) => {
            if b.blocks.len() < 1 { return false; }
            let head = match &b.blocks[0].terminator.kind {
                TerminatorKind::Call { func, target: None, .. } => match x_calls_to(m, func) {
                    Some(t) => bytes_eq(m.insts[t].key.as_slice(), b"core::panicking::panic"),
                    None => false,
                },
                _ => false,
            };
            if !head { return false; }
            let mut q: usize = 1;
            while q < b.blocks.len()
                invariant 1 <= q <= b.blocks@.len(), k < m.insts@.len(), m.insts@[k as int].body == Some(*b),
                    b.blocks@[0].terminator.kind is Call && b.blocks@[0].terminator.kind->Call_target is None
                        && (match calls_to(*m, b.blocks@[0].terminator.kind->Call_func) {
                            Some(t) => m.insts@[t as int].key@ == b"core::panicking::panic"@,
                            None => false,
                        }),
                    forall|z: int| 1 <= z < q ==> (#[trigger] b.blocks@[z]).terminator.kind is Drop || b.blocks@[z].terminator.kind is Resume,
                decreases b.blocks.len() - q,
            {
                match &b.blocks[q].terminator.kind {
                    TerminatorKind::Drop { .. } | TerminatorKind::Resume => {},
                    _ => {
                        proof { assert(!(b.blocks@[q as int].terminator.kind is Drop || b.blocks@[q as int].terminator.kind is Resume)); }
                        return false;
                    },
                }
                q += 1;
            }
            true
        },
        None => false,
    }
}

fn x_builtin_term(m: &MirCrate, b: &Body, t: &TerminatorKind) -> (r: bool)
    ensures r == builtin_term(*m, *b, *t),
{
    match t {
        TerminatorKind::Call { func, .. } => match x_call_target(m, b, func) {
            Some(a) => bytes_eq(m.insts[a].krate.as_slice(), b"verus_builtin"),
            None => false,
        },
        TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } | TerminatorKind::Return | TerminatorKind::Drop { .. }
            | TerminatorKind::Resume | TerminatorKind::Assert { .. } | TerminatorKind::Unreachable => true,
        _ => false,
    }
}

fn x_builtin_body(m: &MirCrate, k: usize) -> (r: bool)
    requires k < m.insts@.len(),
    ensures r == builtin_body(*m, k as nat),
{
    let b = match &m.insts[k].body { Some(b) => b, None => { return false; } };
    if b.blocks.len() < 1 || !matches!(b.blocks[0].terminator.kind, TerminatorKind::Call { .. }) { return false; }
    let mut q: usize = 0;
    while q < b.blocks.len()
        invariant q <= b.blocks@.len(), k < m.insts@.len(), m.insts@[k as int].body == Some(*b),
            b.blocks@.len() >= 1 && b.blocks@[0].terminator.kind is Call,
            forall|z: int| 0 <= z < q ==> builtin_term(*m, *b, (#[trigger] b.blocks@[z]).terminator.kind),
        decreases b.blocks.len() - q,
    {
        if !x_builtin_term(m, b, &b.blocks[q].terminator.kind) {
            proof { assert(!builtin_term(*m, *b, b.blocks@[q as int].terminator.kind)); }
            return false;
        }
        q += 1;
    }
    true
}

fn x_panic_if_body(m: &MirCrate, k: usize) -> (r: bool)
    requires k < m.insts@.len(),
    ensures r == panic_if_body(*m, k as nat),
{
    m.insts[k].body.is_none() || x_panic_body(m, k)
}

fn x_has_mode(r: &Mark) -> (b: bool)
    ensures b == has_mode(*r),
{
    match &r.attrs {
        Some(v) => {
            let mut q: usize = 0;
            while q < v.len()
                invariant q <= v@.len(), r.attrs == Some(*v), forall|l: int| 0 <= l < q ==> !ghost_mode(trim_spec((#[trigger] v@[l])@)),
                decreases v.len() - q,
            {
                let t = trim(&v[q]);
                if starts_pub(&t, b"#[verus::internal(spec") || starts_pub(&t, b"#[verus::internal(proof") {
                    proof { let w = r.attrs->Some_0; assert(w@[q as int] == v@[q as int]); }
                    return true;
                }
                q += 1;
            }
            false
        },
        None => false,
    }
}

fn x_unit_sig(m: &MirCrate, k: usize) -> (r: bool)
    requires k < m.insts@.len(),
    ensures r == unit_sig(*m, k as nat),
{
    match &m.insts[k].fn_sig {
        Some(s) => s.inputs_and_output.len() == 1 && match x_rigid(m, s.inputs_and_output[0]) {
            Some(RigidTy::Tuple(ts)) => ts.len() == 0,
            _ => false,
        },
        None => false,
    }
}

/// `stub_a || stub_b`, and `stub_c`.
pub fn x_stub_abc(ds: &Vec<Dump9>, x: usize, k: usize) -> (r: (bool, bool))
    requires x < ds@.len(), k < ds@[x as int].m.insts@.len(),
    ensures r.0 == (stub_a(ds@, x as nat, k as nat) || stub_b(ds@, x as nat, k as nat)), r.1 == stub_c(ds@, x as nat, k as nat),
{
    let m = &ds[x].m;
    match x_def_row(ds, x, k) {
        Some((y, q)) => {
            let r = &ds[y].e.marks[q];
            let iv = x_in_verus(r);
            let pib = x_panic_if_body(m, k);
            let gb = x_builtin_body(m, k);
            let a = (pib || gb) && iv && x_has_mode(r);
            let item = matches!(m.insts[k].kind, InstanceKind::Item);
            let pb = item && x_panic_body(m, k);
            let only = match &r.attrs {
                Some(v) => v.len() == 1 && { let t = trim(&v[0]); bytes_eq(t.as_slice(), b"#[allow(unused_imports)]") },
                None => false,
            };
            let b = item && x_unit_sig(m, k) && pib && iv && only;
            let c = pb && iv && bytes_eq(r.kind.as_slice(), b"Closure");
            (a || b, c)
        },
        None => (false, false),
    }
}

/// `ghost_closure_ty(t)`, given `cs[c] == stub_c(c)`.
pub fn x_ghost_closure_ty(ds: &Vec<Dump9>, x: usize, t: Ty, cs: &Vec<bool>) -> (r: bool)
    requires x < ds@.len(), cs@.len() == ds@[x as int].m.insts@.len(),
        forall|c: int| 0 <= c < cs@.len() ==> cs@[c] == stub_c(ds@, x as nat, c as nat),
    ensures r == ghost_closure_ty(ds@, x as nat, t),
{
    let m = &ds[x].m;
    match x_rigid(m, t) {
        Some(RigidTy::Closure(cd, _a)) => {
            let mut c: usize = 0;
            while c < m.insts.len()
                invariant c <= m.insts@.len(), m == ds@[x as int].m, rigid(*m, t) == Some(RigidTy::Closure(*cd, *_a)),
                    x < ds@.len(), cs@.len() == m.insts@.len(),
                    forall|l: int| 0 <= l < cs@.len() ==> cs@[l] == stub_c(ds@, x as nat, l as nat),
                    forall|l: int| 0 <= l < c ==> !((#[trigger] m.insts@[l]).def == *cd && stub_c(ds@, x as nat, l as nat)),
                decreases m.insts.len() - c,
            {
                if m.insts[c].def == *cd && cs[c] {
                    proof { assert(m.insts@[c as int].def == *cd && stub_c(ds@, x as nat, c as nat)); }
                    return true;
                }
                c += 1;
            }
            false
        },
        _ => false,
    }
}

/// `stub_r(k)`, given `gct[y] == ghost_closure_ty(reifies[y].fn_ty)`.
pub fn x_stub_r(ds: &Vec<Dump9>, x: usize, k: usize, gct: &Vec<bool>) -> (r: bool)
    requires x < ds@.len(), k < ds@[x as int].m.insts@.len(), gct@.len() == ds@[x as int].e.reifies@.len(),
        forall|y: int| 0 <= y < gct@.len() ==> gct@[y] == ghost_closure_ty(ds@, x as nat, ds@[x as int].e.reifies@[y].fn_ty),
    ensures r == stub_r(ds@, x as nat, k as nat),
{
    let e = &ds[x].e;
    let id = ds[x].m.insts[k].id;
    let mut y: usize = 0;
    while y < e.reifies.len()
        invariant y <= e.reifies@.len(), e == ds@[x as int].e, id == ds@[x as int].m.insts@[k as int].id,
            x < ds@.len(), gct@.len() == e.reifies@.len(),
            forall|l: int| 0 <= l < gct@.len() ==> gct@[l] == ghost_closure_ty(ds@, x as nat, e.reifies@[l].fn_ty),
            forall|l: int| 0 <= l < y ==> !((#[trigger] e.reifies@[l]).inst == Some(id) && ghost_closure_ty(ds@, x as nat, e.reifies@[l].fn_ty)),
        decreases e.reifies.len() - y,
    {
        if e.reifies[y].inst == Some(id) && gct[y] {
            proof { assert(e.reifies@[y as int].inst == Some(id) && ghost_closure_ty(ds@, x as nat, e.reifies@[y as int].fn_ty)); }
            return true;
        }
        y += 1;
    }
    false
}

// ------------------------------------------------------------------ edges

/// Pushes the `insts` index of each id of `us` (complete for `in_ids`).
fn push_ids(m: &MirCrate, us: &Vec<usize>, out: &mut Vec<usize>)
    requires forall|t: int| 0 <= t < old(out)@.len() ==> old(out)@[t] < m.insts@.len(),
    ensures
        forall|t: int| 0 <= t < final(out)@.len() ==> final(out)@[t] < m.insts@.len(),
        forall|k: usize| old(out)@.contains(k) ==> final(out)@.contains(k),
        forall|k: nat| in_ids(*m, us@, k) ==> final(out)@.contains(k as usize),
{
    let ghost o = out@;
    let mut y: usize = 0;
    while y < us.len()
        invariant y <= us@.len(),
            forall|t: int| 0 <= t < out@.len() ==> out@[t] < m.insts@.len(),
            forall|k: usize| o.contains(k) ==> out@.contains(k),
            forall|l: int| 0 <= l < y ==> (inst_idx(*m, #[trigger] us@[l]) matches Some(k) ==> out@.contains(k as usize)),
        decreases us.len() - y,
    {
        match x_inst_idx(m, us[y]) {
            Some(k) => {
                let ghost p = out@;
                out.push(k);
                proof {
                    assert(out@[p.len() as int] == k);
                    assert forall|kk: usize| p.contains(kk) implies out@.contains(kk) by {
                        let t = choose|t: int| 0 <= t < p.len() && p[t] == kk;
                        assert(out@[t] == kk);
                    }
                }
            },
            None => {},
        }
        y += 1;
    }
    proof {
        assert forall|k: nat| in_ids(*m, us@, k) implies out@.contains(k as usize) by {
            let l = choose|l: int| 0 <= l < us@.len() && inst_idx(*m, #[trigger] us@[l]) == Some(k);
        }
    }
}

proof fn lemma_push_keeps(p: Seq<usize>, v: usize)
    ensures forall|kk: usize| p.contains(kk) ==> p.push(v).contains(kk), p.push(v).contains(v),
{
    assert(p.push(v)[p.len() as int] == v);
    assert forall|kk: usize| p.contains(kk) implies p.push(v).contains(kk) by {
        let t = choose|t: int| 0 <= t < p.len() && p[t] == kk;
        assert(p.push(v)[t] == kk);
    }
}

/// Every instance `insts[j]` of dump `x` has an edge to (a superset).
pub fn x_succs(ds: &Vec<Dump9>, x: usize, j: usize) -> (r: Vec<usize>)
    requires x < ds@.len(), j < ds@[x as int].m.insts@.len(),
    ensures
        forall|t: int| 0 <= t < r@.len() ==> r@[t] < ds@[x as int].m.insts@.len(),
        forall|k: nat| edge(ds@, x as nat, j as nat, k) ==> r@.contains(k as usize),
{
    let m = &ds[x].m;
    let e = &ds[x].e;
    let mut out: Vec<usize> = Vec::new();
    match x_mono_row(e, m.insts[j].id) {
        Some(q) => {
            match &e.mono[q].uses { Some(us) => push_ids(m, us, &mut out), None => {} }
            match &e.mono[q].mentions { Some(us) => push_ids(m, us, &mut out), None => {} }
            push_ids(m, &e.mono[q].raw, &mut out);
            let ghost o0 = out@;
            let ss = &e.mono[q].statics;
            let mut y: usize = 0;
            while y < ss.len()
                invariant y <= ss@.len(), m == ds@[x as int].m, e == ds@[x as int].e, *ss == e.mono@[q as int].statics,
                    forall|t: int| 0 <= t < out@.len() ==> out@[t] < m.insts@.len(),
                    forall|kk: usize| o0.contains(kk) ==> out@.contains(kk),
                    forall|z: int, kk: nat| 0 <= z < y && #[trigger] static_reach(*m, *e, ss@[z], kk) ==> out@.contains(kk as usize),
                decreases ss.len() - y,
            {
                match x_static_row(e, ss[y]) { Some(sq) => push_ids(m, &e.statics[sq].raw, &mut out), None => {} }
                y += 1;
            }
        },
        None => {},
    }
    let ghost o1 = out@;
    proof {
        assert forall|k: nat| edge_u(ds@, x as nat, j as nat, k) implies out@.contains(k as usize) by {
            let r = mono_row(*e, m.insts@[j as int].id)->Some_0;
            if via_statics(*m, *e, r.statics@, k) {
                let y = choose|y: int| 0 <= y < r.statics@.len() && #[trigger] static_reach(*m, *e, r.statics@[y], k);
            }
        }
    }
    match &m.insts[j].body {
        Some(b) => {
            let mut bi: usize = 0;
            while bi < b.blocks.len()
                invariant bi <= b.blocks@.len(), m == ds@[x as int].m, e == ds@[x as int].e, m.insts@[j as int].body == Some(*b),
                    forall|t: int| 0 <= t < out@.len() ==> out@[t] < m.insts@.len(),
                    forall|kk: usize| o1.contains(kk) ==> out@.contains(kk),
                    forall|l: int| 0 <= l < bi && (#[trigger] b.blocks@[l]).terminator.kind is Call ==>
                        (call_target(*m, *b, b.blocks@[l].terminator.kind->Call_func) matches Some(k) ==> out@.contains(k as usize)),
                    forall|l: int, s: int| 0 <= l < bi && 0 <= s < b.blocks@[l].statements@.len() ==>
                        (#[trigger] reify_at(*m, *e, b.blocks@[l].statements@[s]) matches Some(k) ==> out@.contains(k as usize)),
                decreases b.blocks.len() - bi,
            {
                let blk = &b.blocks[bi];
                match &blk.terminator.kind {
                    TerminatorKind::Call { func, .. } => match x_call_target(m, b, func) {
                        Some(k) => { proof { lemma_push_keeps(out@, k); } out.push(k); },
                        None => {},
                    },
                    _ => {},
                }
                let mut si: usize = 0;
                while si < blk.statements.len()
                    invariant si <= blk.statements@.len(), blk == b.blocks@[bi as int], bi < b.blocks@.len(),
                        m == ds@[x as int].m, e == ds@[x as int].e, m.insts@[j as int].body == Some(*b),
                        forall|t: int| 0 <= t < out@.len() ==> out@[t] < m.insts@.len(),
                        forall|kk: usize| o1.contains(kk) ==> out@.contains(kk),
                        forall|l: int| 0 <= l <= bi && (#[trigger] b.blocks@[l]).terminator.kind is Call ==>
                            (call_target(*m, *b, b.blocks@[l].terminator.kind->Call_func) matches Some(k) ==> out@.contains(k as usize)),
                        forall|l: int, s: int| 0 <= l < bi && 0 <= s < b.blocks@[l].statements@.len() ==>
                            (#[trigger] reify_at(*m, *e, b.blocks@[l].statements@[s]) matches Some(k) ==> out@.contains(k as usize)),
                        forall|s: int| 0 <= s < si ==>
                            (#[trigger] reify_at(*m, *e, b.blocks@[bi as int].statements@[s]) matches Some(k) ==> out@.contains(k as usize)),
                    decreases blk.statements.len() - si,
                {
                    match x_reify_const(m, e, &blk.statements[si]) {
                        Some(k) => { proof { lemma_push_keeps(out@, k); } out.push(k); },
                        None => {},
                    }
                    si += 1;
                }
                bi += 1;
            }
            proof {
                assert forall|k: nat| edge(ds@, x as nat, j as nat, k) implies out@.contains(k as usize) by {
                    if edge_c(*m, j as nat, k) {
                        let l = choose|l: int| 0 <= l < b.blocks@.len() && (#[trigger] b.blocks@[l]).terminator.kind is Call
                            && call_target(*m, *b, b.blocks@[l].terminator.kind->Call_func) == Some(k);
                    } else if edge_r(ds@, x as nat, j as nat, k) {
                        let (l, s) = choose|l: int, s: int| 0 <= l < b.blocks@.len() && 0 <= s < b.blocks@[l].statements@.len()
                            && #[trigger] reify_at(*m, *e, b.blocks@[l].statements@[s]) == Some(k);
                    }
                }
            }
        },
        None => {},
    }
    out
}

/// The index of the instance a `ReifyFnPointer`/`ClosureFnPointer` cast of a constant reifies to.
pub fn x_reify_const(m: &MirCrate, e: &E9Rec, s: &Statement) -> (r: Option<usize>)
    ensures match r { Some(k) => k < m.insts@.len() && reify_at(*m, *e, *s) == Some(k as nat), None => reify_at(*m, *e, *s) is None },
{
    match &s.kind {
        StatementKind::Assign(_, Rvalue::Cast(CastKind::PointerCoercion(pc), Operand::Constant(c), _)) => {
            if !(matches!(pc, PointerCoercion::ReifyFnPointer(_)) || matches!(pc, PointerCoercion::ClosureFnPointer(_))) { return None; }
            x_reify_to(m, e, c.const_.ty)
        },
        _ => None,
    }
}

pub fn x_reify_to(m: &MirCrate, e: &E9Rec, t: Ty) -> (r: Option<usize>)
    ensures match r { Some(k) => k < m.insts@.len() && reify_to(*m, *e, t) == Some(k as nat), None => reify_to(*m, *e, t) is None },
{
    let mut y: usize = 0;
    while y < e.reifies.len()
        invariant y <= e.reifies@.len(), forall|l: int| 0 <= l < y ==> (#[trigger] e.reifies@[l]).fn_ty != t,
        decreases e.reifies.len() - y,
    {
        if e.reifies[y].fn_ty == t {
            proof { lemma_find(e.reifies@, |r: ReifyRow| r.fn_ty == t, y as nat); }
            return match e.reifies[y].inst {
                Some(id) => {
                    let r = x_inst_idx(m, id);
                    r
                },
                None => None,
            };
        }
        y += 1;
    }
    proof { lemma_find(e.reifies@, |r: ReifyRow| r.fn_ty == t, y as nat); }
    None
}

// ------------------------------------------------------------------ the allowed mention

pub fn x_t_op(m: &MirCrate, o: &Operand, t: Ty) -> (r: bool)
    ensures r == t_op(*m, *o, t),
{
    match o {
        Operand::Constant(c) => c.const_.ty == t || match x_rigid(m, c.const_.ty) { Some(RigidTy::Ref(_, u, _)) => *u == t, _ => false },
        _ => false,
    }
}

fn x_ops_any(m: &MirCrate, os: &Vec<Operand>, t: Ty) -> (r: bool)
    ensures !r ==> forall|q: int| 0 <= q < os@.len() ==> !t_op(*m, #[trigger] os@[q], t),
{
    let mut q: usize = 0;
    while q < os.len()
        invariant q <= os@.len(), forall|l: int| 0 <= l < q ==> !t_op(*m, #[trigger] os@[l], t),
        decreases os.len() - q,
    {
        if x_t_op(m, &os[q], t) { return true; }
        q += 1;
    }
    false
}

/// Some operand of `rv` is a constant of type `t` or `&t` (complete).
fn x_rv_any(m: &MirCrate, rv: &Rvalue, t: Ty) -> (r: bool)
    ensures !r ==> forall|q: int| 0 <= q < rv_ops(*rv).len() ==> !t_op(*m, #[trigger] rv_ops(*rv)[q], t),
{
    match rv {
        Rvalue::Aggregate(_, os) => x_ops_any(m, os, t),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            let r = x_t_op(m, a, t) || x_t_op(m, b, t);
            proof { if !r { assert forall|q: int| 0 <= q < rv_ops(*rv).len() implies !t_op(*m, #[trigger] rv_ops(*rv)[q], t) by {
                if q == 0 { assert(rv_ops(*rv)[q] == *a); } else { assert(rv_ops(*rv)[q] == *b); } } } }
            r
        },
        Rvalue::Cast(_, a, _) | Rvalue::Repeat(a, _) | Rvalue::UnaryOp(_, a) | Rvalue::Use(a, _) => {
            let r = x_t_op(m, a, t);
            proof { if !r { assert forall|q: int| 0 <= q < rv_ops(*rv).len() implies !t_op(*m, #[trigger] rv_ops(*rv)[q], t) by {
                assert(rv_ops(*rv)[q] == *a); } } }
            r
        },
        _ => false,
    }
}

fn x_ends(k: &[u8], t: &[u8]) -> (r: bool)
    ensures r == ends(k@, t@),
{
    if t.len() > k.len() { return false; }
    let off = k.len() - t.len();
    let mut q: usize = 0;
    while q < t.len()
        invariant off + t@.len() == k@.len(), q <= t@.len(), k@.len() == k.len(), forall|l: int| 0 <= l < q ==> k@[off + l] == t@[l],
        decreases t.len() - q,
    {
        if k[off + q] != t[q] {
            proof { assert(k@.subrange(off as int, k@.len() as int)[q as int] == k@[off + q]); }
            return false;
        }
        q += 1;
    }
    proof { assert(k@.subrange(off as int, k@.len() as int) =~= t@); }
    true
}

fn x_calls_no_ptr(m: &MirCrate, a: usize) -> (r: bool)
    requires a < m.insts@.len(),
    ensures r ==> calls_no_ptr(*m, a as nat),
{
    let b = match &m.insts[a].body { Some(b) => b, None => { return false; } };
    let mut q: usize = 0;
    while q < b.blocks.len()
        invariant q <= b.blocks@.len(), m.insts@[a as int].body == Some(*b),
            forall|z: int| 0 <= z < q && (#[trigger] b.blocks@[z]).terminator.kind is Call ==> b.blocks@[z].terminator.kind->Call_func is Constant,
        decreases b.blocks.len() - q,
    {
        match &b.blocks[q].terminator.kind {
            TerminatorKind::Call { func: Operand::Constant(_), .. } => {},
            TerminatorKind::Call { .. } => { return false; },
            _ => {},
        }
        q += 1;
    }
    true
}

fn x_anf_call(m: &MirCrate, k: &TerminatorKind, l: Local) -> (r: bool)
    ensures r ==> anf_call(*m, *k, l),
{
    match k {
        TerminatorKind::Call { func, args, .. } => match x_calls_to(m, func) {
            Some(a) => {
                let key = m.insts[a].key.as_slice();
                (x_ends(key, b"::Ghost::assume_new_fallback") || x_ends(key, b"::Tracked::assume_new_fallback"))
                    && bytes_eq(m.insts[a].krate.as_slice(), b"verus_builtin") && x_calls_no_ptr(m, a) && args.len() == 1
                    && match &args[0] { Operand::Move(p) => p.local == l && p.projection.len() == 0, _ => false }
            },
            None => false,
        },
        _ => false,
    }
}

fn x_anf_site(m: &MirCrate, b: &Body, bi: usize, si: usize, t: Ty) -> (r: bool)
    requires bi < b.blocks@.len(), si < b.blocks@[bi as int].statements@.len(),
    ensures r ==> anf_site(*m, *b, bi as int, si as int, t),
{
    let blk = &b.blocks[bi];
    si == blk.statements.len() - 1 && match &blk.statements[si].kind {
        StatementKind::Assign(p, Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_)), Operand::Constant(c), _)) =>
            c.const_.ty == t && p.projection.len() == 0 && x_anf_call(m, &blk.terminator.kind, p.local),
        _ => false,
    }
}

fn x_term_t_ok(m: &MirCrate, k: &TerminatorKind, t: Ty) -> (r: bool)
    ensures r ==> term_t_ok(*m, *k, t),
{
    match k {
        TerminatorKind::SwitchInt { discr, .. } | TerminatorKind::Assert { cond: discr, .. } => {
            let r = !x_t_op(m, discr, t);
            proof { if r { assert forall|q: int| 0 <= q < term_ops(*k).len() implies !t_op(*m, #[trigger] term_ops(*k)[q], t) by {
                assert(term_ops(*k)[q] == *discr); } } }
            r
        },
        TerminatorKind::Call { func, args, .. } => {
            let r = !x_t_op(m, func, t) && !x_ops_any(m, args, t);
            proof { if r { assert forall|q: int| 0 <= q < term_ops(*k).len() implies !t_op(*m, #[trigger] term_ops(*k)[q], t) by {
                if q == 0 { assert(term_ops(*k)[q] == *func); } else { assert(term_ops(*k)[q] == args@[q - 1]); } } } }
            r
        },
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => false,
        _ => true,
    }
}

fn x_stmt_t_ok(m: &MirCrate, b: &Body, bi: usize, si: usize, t: Ty, cd: DefId) -> (r: bool)
    requires bi < b.blocks@.len(), si < b.blocks@[bi as int].statements@.len(),
    ensures r ==> stmt_t_ok(*m, *b, bi as int, si as int, t, cd),
{
    match &b.blocks[bi].statements[si].kind {
        StatementKind::Assign(_, rv) => {
            if matches!(rv, Rvalue::Unknown(_)) { return false; }
            match rv { Rvalue::Aggregate(AggregateKind::Closure(d, _), _) => if *d == cd { return false; }, _ => {} }
            !x_rv_any(m, rv, t) || x_anf_site(m, b, bi, si, t)
        },
        StatementKind::Unknown(_) => false,
        _ => true,
    }
}

/// `only_anf` (sound).
pub fn x_only_anf(m: &MirCrate, b: &Body, t: Ty, cd: DefId) -> (r: bool)
    ensures r ==> only_anf(*m, *b, t, cd),
{
    let mut l: usize = 0;
    while l < b.locals.len()
        invariant l <= b.locals@.len(), forall|q: int| 0 <= q < l ==> (#[trigger] b.locals@[q]).ty != t,
        decreases b.locals.len() - l,
    {
        if b.locals[l].ty == t { return false; }
        l += 1;
    }
    let mut bi: usize = 0;
    while bi < b.blocks.len()
        invariant bi <= b.blocks@.len(),
            forall|q: int| 0 <= q < b.locals@.len() ==> (#[trigger] b.locals@[q]).ty != t,
            forall|p: int, s: int| 0 <= p < bi && 0 <= s < b.blocks@[p].statements@.len() ==> #[trigger] stmt_t_ok(*m, *b, p, s, t, cd),
            forall|p: int| 0 <= p < bi ==> term_t_ok(*m, (#[trigger] b.blocks@[p]).terminator.kind, t),
        decreases b.blocks.len() - bi,
    {
        if !x_term_t_ok(m, &b.blocks[bi].terminator.kind, t) { return false; }
        let mut si: usize = 0;
        while si < b.blocks[bi].statements.len()
            invariant bi < b.blocks@.len(), si <= b.blocks@[bi as int].statements@.len(),
                forall|s: int| 0 <= s < si ==> #[trigger] stmt_t_ok(*m, *b, bi as int, s, t, cd),
            decreases b.blocks[bi as int].statements@.len() - si,
        {
            if !x_stmt_t_ok(m, b, bi, si, t, cd) { return false; }
            si += 1;
        }
        bi += 1;
    }
    true
}

/// `allowed(j, k)` (sound), given `gct[y] == ghost_closure_ty(reifies[y].fn_ty)`.
pub fn x_allowed(ds: &Vec<Dump9>, x: usize, j: usize, k: usize, gct: &Vec<bool>) -> (r: bool)
    requires x < ds@.len(), j < ds@[x as int].m.insts@.len(), k < ds@[x as int].m.insts@.len(),
        gct@.len() == ds@[x as int].e.reifies@.len(),
        forall|y: int| 0 <= y < gct@.len() ==> gct@[y] == ghost_closure_ty(ds@, x as nat, ds@[x as int].e.reifies@[y].fn_ty),
    ensures r ==> allowed(ds@, x as nat, j as nat, k as nat),
{
    let (m, e) = (&ds[x].m, &ds[x].e);
    let b = match &m.insts[j].body { Some(b) => b, None => { return false; } };
    let id = m.insts[k].id;
    let mut y: usize = 0;
    while y < e.reifies.len()
        invariant y <= e.reifies@.len(), m == ds@[x as int].m, e == ds@[x as int].e, x < ds@.len(), gct@.len() == e.reifies@.len(),
            id == m.insts@[k as int].id, m.insts@[j as int].body == Some(*b),
            forall|l: int| 0 <= l < gct@.len() ==> gct@[l] == ghost_closure_ty(ds@, x as nat, e.reifies@[l].fn_ty),
        decreases e.reifies.len() - y,
    {
        if e.reifies[y].inst == Some(id) && gct[y] {
            let t = e.reifies[y].fn_ty;
            match x_rigid(m, t) {
                Some(RigidTy::Closure(cd, _)) => if x_only_anf(m, b, t, *cd) {
                    proof { assert(allowed_row(ds@, x as nat, *b, k as nat, y as int)); }
                    return true;
                },
                _ => {},
            }
        }
        y += 1;
    }
    false
}

// ------------------------------------------------------------------ local_ok

fn x_is_reify(s: &Statement) -> (r: bool)
    ensures r == reify_cast(*s) is Some,
{
    match &s.kind {
        StatementKind::Assign(_, Rvalue::Cast(CastKind::PointerCoercion(pc), _, _)) =>
            matches!(pc, PointerCoercion::ReifyFnPointer(_)) || matches!(pc, PointerCoercion::ClosureFnPointer(_)),
        _ => false,
    }
}

/// `resolved` (sound).
pub fn x_ty_target(m: &MirCrate, t: Ty) -> (r: Option<usize>)
    ensures match r { Some(k) => k < m.insts@.len() && ty_target(*m, t) == Some(k as nat), None => ty_target(*m, t) is None },
{
    match crate::look::x_call_row(m, t) {
        Some(q) => match m.calls[q].resolved { Some(id) => x_inst_idx(m, id), None => None },
        None => None,
    }
}

pub fn x_call_target(m: &MirCrate, b: &Body, f: &Operand) -> (r: Option<usize>)
    ensures match r { Some(k) => k < m.insts@.len() && call_target(*m, *b, *f) == Some(k as nat), None => call_target(*m, *b, *f) is None },
{
    match f {
        Operand::Constant(c) => x_ty_target(m, c.const_.ty),
        Operand::Copy(p) | Operand::Move(p) => match crate::lower::x_place_ty(m, b, p) {
            Some(t) => if matches!(x_rigid(m, t), Some(RigidTy::FnDef(_, _))) { x_ty_target(m, t) } else { None },
            None => None,
        },
        _ => None,
    }
}

fn x_func_ok(m: &MirCrate, b: &Body, f: &Operand) -> (r: bool)
    ensures r ==> func_ok(*m, *b, *f),
{
    match f {
        Operand::Constant(c) => !matches!(x_rigid(m, c.const_.ty), Some(RigidTy::FnDef(_, _))) || x_call_target(m, b, f).is_some(),
        Operand::Copy(p) | Operand::Move(p) => match crate::lower::x_place_ty(m, b, p) {
            Some(t) => matches!(x_rigid(m, t), Some(RigidTy::FnPtr(_)))
                || (matches!(x_rigid(m, t), Some(RigidTy::FnDef(_, _))) && x_call_target(m, b, f).is_some()),
            None => false,
        },
        _ => false,
    }
}

fn x_resolved(m: &MirCrate, e: &E9Rec, j: usize) -> (r: bool)
    requires j < m.insts@.len(),
    ensures r ==> resolved(*m, *e, j as nat),
{
    let b = match &m.insts[j].body { Some(b) => b, None => { return true; } };
    let mut bi: usize = 0;
    while bi < b.blocks.len()
        invariant bi <= b.blocks@.len(), m.insts@[j as int].body == Some(*b),
            forall|l: int| 0 <= l < bi ==> !((#[trigger] b.blocks@[l]).terminator.kind is Unknown)
                && (b.blocks@[l].terminator.kind is Call ==> func_ok(*m, *b, b.blocks@[l].terminator.kind->Call_func)),
            forall|l: int, s: int| 0 <= l < bi && 0 <= s < b.blocks@[l].statements@.len()
                && #[trigger] reify_cast(b.blocks@[l].statements@[s]) is Some ==> reify_at(*m, *e, b.blocks@[l].statements@[s]) is Some,
        decreases b.blocks.len() - bi,
    {
        match &b.blocks[bi].terminator.kind {
            TerminatorKind::Call { func, .. } => { if !x_func_ok(m, b, func) { return false; } },
            TerminatorKind::Unknown(_) => { return false; },
            _ => {},
        }
        let mut si: usize = 0;
        while si < b.blocks[bi].statements.len()
            invariant bi < b.blocks@.len(), si <= b.blocks@[bi as int].statements@.len(),
                forall|s: int| 0 <= s < si && #[trigger] reify_cast(b.blocks@[bi as int].statements@[s]) is Some
                    ==> reify_at(*m, *e, b.blocks@[bi as int].statements@[s]) is Some,
            decreases b.blocks[bi as int].statements@.len() - si,
        {
            if x_is_reify(&b.blocks[bi].statements[si]) && x_reify_const(m, e, &b.blocks[bi].statements[si]).is_none() { return false; }
            si += 1;
        }
        bi += 1;
    }
    true
}

/// Why `insts[j]` of dump `x` is not `local_ok`, or `None` when it is, given its edge targets `succ` (complete), the
/// stub flags and the reify rows' `ghost_closure_ty`.
pub fn x_local(ds: &Vec<Dump9>, x: usize, j: usize, succ: &Vec<usize>, stubs: &Vec<bool>, gct: &Vec<bool>, dsrc: &Vec<u8>) -> (r: Option<&'static [u8]>)
    requires x < ds@.len(), j < ds@[x as int].m.insts@.len(), dsrc_ok(ds@, dsrc@),
        stubs@.len() == ds@[x as int].m.insts@.len(), forall|k: int| 0 <= k < stubs@.len() ==> stubs@[k] == stub(ds@, x as nat, k as nat),
        forall|t: int| 0 <= t < succ@.len() ==> succ@[t] < ds@[x as int].m.insts@.len(),
        forall|k: nat| k < ds@[x as int].m.insts@.len() && edge(ds@, x as nat, j as nat, k) ==> succ@.contains(k as usize),
        gct@.len() == ds@[x as int].e.reifies@.len(),
        forall|y: int| 0 <= y < gct@.len() ==> gct@[y] == ghost_closure_ty(ds@, x as nat, ds@[x as int].e.reifies@[y].fn_ty),
    ensures r is None ==> local_ok(ds@, x as nat, j as nat),
{
    let (m, e) = (&ds[x].m, &ds[x].e);
    match x_marked(ds, x, j, dsrc) { Some(w) => { return Some(w); }, None => {} }
    match x_mono_row(e, m.insts[j].id) {
        Some(q) => {
            if e.mono[q].uses.is_none() || e.mono[q].mentions.is_none() { return Some(b"NoUses"); }
            let ss = &e.mono[q].statics;
            let mut y: usize = 0;
            while y < ss.len()
                invariant y <= ss@.len(), forall|z: int| 0 <= z < y ==> static_row(*e, #[trigger] ss@[z]) is Some,
                decreases ss.len() - y,
            {
                if x_static_row(e, ss[y]).is_none() { return Some(b"Statics"); }
                y += 1;
            }
        },
        None => {},
    }
    if !x_resolved(m, e, j) { return Some(b"Unresolved"); }
    let mut t: usize = 0;
    while t < succ.len()
        invariant t <= succ@.len(), x < ds@.len(), j < ds@[x as int].m.insts@.len(),
            stubs@.len() == ds@[x as int].m.insts@.len(), forall|k: int| 0 <= k < stubs@.len() ==> stubs@[k] == stub(ds@, x as nat, k as nat),
            forall|tt: int| 0 <= tt < succ@.len() ==> succ@[tt] < ds@[x as int].m.insts@.len(),
            gct@.len() == ds@[x as int].e.reifies@.len(),
            forall|y: int| 0 <= y < gct@.len() ==> gct@[y] == ghost_closure_ty(ds@, x as nat, ds@[x as int].e.reifies@[y].fn_ty),
            forall|q: int| 0 <= q < t && #[trigger] stub(ds@, x as nat, succ@[q] as nat) ==> allowed(ds@, x as nat, j as nat, succ@[q] as nat),
        decreases succ.len() - t,
    {
        let k = succ[t];
        if stubs[k] && !x_allowed(ds, x, j, k, gct) { return Some(b"StubReached"); }
        t += 1;
    }
    let _n = m.insts.len();
    proof {
        assert forall|k: nat| k < ds@[x as int].m.insts@.len() && #[trigger] edge(ds@, x as nat, j as nat, k) && stub(ds@, x as nat, k)
            implies allowed(ds@, x as nat, j as nat, k) by {
            assert(k < _n);
            assert(succ@.contains(k as usize));
            let q = choose|q: int| 0 <= q < succ@.len() && succ@[q] == k as usize;
            assert(succ@[q] as nat == k);
        }
    }
    None
}

} // verus!
