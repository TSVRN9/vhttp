//! The secret-reach check's deep tables (CT-PROVE9): the specs and the extended claim (exec: `taint_dx`, `taint_dcall`,
//! `taint_dw`, `taint_dterm`, `taint_dround`, `taint_dflow`).
//! They carry CTP8-R2 (typed provenance), CTP8-R3 (per-call-site summaries) and CTP8-R4 (object identity apart from the
//! numeric address; nullness apart from both), plus two parts the measurement showed the route
//! needs (CT-PROVE9 report): an index is checked on its own bytes, and an excluded fn changes only the memory it writes.
//!
//! **Paths.** A place's path (`dpath`) is its projection as typed steps: a `Deref`, a field under its parent type, a
//! variant. Indexes, constant indexes, subslices and opaque casts take no step: an array's elements are one (smashed), so
//! a thin pointer to `T` and a fat pointer to `[T]` share their paths below a `Deref`. A path stops at a step the mirror
//! does not know and at `dlim` steps: a fact at a path covers every extension of it. Two paths are apart (`ddisj`) only
//! where they first differ in two fields of one struct, tuple or enum type; everything else overlaps (`dov`). So a
//! union's fields overlap, a variant overlaps every other variant (a write under one `Downcast` can be read under
//! another), and a view of memory under another type overlaps whatever was written under the first. That is the typed
//! provenance of CTP8-R2: a pointer cast does not move paths; a read or a write under a type the memory was not written
//! under overlaps everything below the step where the types part, so a pun is never typed by its view.
//!
//! **Facts.** Each (fn, local) holds a set of facts `DF { p, k, l }`: the subtree of the local's value at path `p` may
//! carry kind `k` from source `l`. Paths with a `Deref` describe the memory the local's pointers reach (a pointer copy
//! copies them; a write through an alias flows back by the link facts below). The kinds:
//! - `O`: a byte that is no address may be secret; `N`: a numeric address byte may be secret; `Z`: whether the value is
//!   zero may be secret (every rule that makes `O` or `N` makes `Z`, except the casts that keep a value's bits, which keep
//!   `Z` as it is; an allocation's result carries `Z` from what enters, since the model's allocator may fail with null
//!   by the heap's shape and the request);
//! - `I`: the pointer's object identity or its offset within the object may be secret (`dloc`: where a place lies). A
//!   fresh allocation's identity is public, and a root's result's identity follows its arguments' (ct-check's MIR model
//!   has no pointer selection, so a root can select only by a branch or an index it is checked for). Identity is a
//!   value's own bits wherever one is decided on: a comparison, a cast to an integer, a branch, an index all read it;
//! - `K`: an enum tag may be secret;
//! - `M`: the pointer may sit at an offset that is no element boundary of its object's type, so a byte copy through it
//!   does not keep paths (an `Offset`); a block's base, a borrow, an allocator result and a pointer made from an integer
//!   (which may access no memory: `taint_org` fails exposed provenance) carry none;
//! - links (`A`, `C`, `X`, `Y`), whose source names a location `(local, path)` of the same fn: `A`, the pointer at `p`
//!   points at that location; `C`, the subtree at `p` is a copy of that location's (its pointers point where those do);
//!   `X`, the subtree may hold a pointer to anywhere below that location (an opaque callee's result); `Y`, as `X`, but
//!   the pointer may also lie in memory the subtree reaches (a link a node cut to stay small covers its own and deeper
//!   links: `dcover`). A write through the linked pointer lands at the location (`dback`).
//!
//! A secrecy fact's source is `Src`, the secret; a link's names its location. A read carries no links (CTP9-R10): a
//! copy links to its source, a borrow to its place, and `dback` follows the chain, so the closure is implied, not stored.
//!
//! **Instances** (CTP9-R9, the tabulation approach to per-call-site summaries, CTP8-R3). A fn is analysed once per
//! context: an instance is (fn, context), the context holding each parameter's (path, kind) pairs on entry. A call runs
//! an instance of its callee whose context holds the arguments' facts (`dctx_ok`), and takes its result and what it
//! writes through its parameters from that instance's exit facts, links to the parameters moved onto the arguments'
//! places (`dret`). So a shared helper's result follows its own call site's arguments, not the union over every caller.
//! Every analysed fn has an instance; the concrete table `c` holds every instance's pairs per (fn, local), so a shared
//! fn's own decisions are checked against every context it runs in. A node may cut a secrecy fact's path shorter (a
//! fact covers its subtree: `dheld`), which keeps nodes small and lets contexts merge; so every rule that takes the
//! memory below a pointer also takes a fact at the pointer or above it, to the whole memory (CTP9-R12), and a link whose
//! path is cut becomes an `X` link. A callee's exit link keeps its target only where that is a parameter's location
//! reached by the pointers the parameter was handed; one into the callee's frame dies; any other becomes `X` links to
//! every argument's place and the destination's (`dret1`, CTP9-R11).
//!
//! **Calls.** A followed callee: by its instance (result, writes back through the arguments, links). A root (ct-check
//! runs it): its result carries `O`, `N`, `Z`, `M` and every deep kind from what enters it, `I` from its arguments'
//! identities and `K` from their tags (CTP7-R1; a `verdict` root's accept bits none); where it may write (`w`), its
//! arguments' memory takes every kind of what enters. A fn the heap model has a row for: by the model, excluded or not
//! (`lemma_heap_fresh`): an allocation's result carries the numeric address bits of what enters and nothing else; a
//! reallocation's, the old block's memory at the same paths (the block's base by its contract) and the numeric address
//! bits; `write_bytes`, its value's bits over the destination's memory. Any other callee (excluded, bodiless and not
//! modeled, or unknown): its result carries every kind of what enters and may point anywhere its arguments reach (`X`);
//! it writes through its arguments only when a write it may make is observed after the call (`dwr_call`: the fn writes
//! through a pointer, transitively, and then returns into the call's target, or unwinds where the call's unwind action
//! may lead; an excluded fn's implicit flows change only what it writes). What enters a call is every source of its arguments' facts, and `Src` when the callee
//! may originate a secret (`call_orig`).
//!
//! **The claim.** `taint_sound_d` is `taint::taint_sound` with closed deep tables beside the others (`d_closed`) and a
//! reached fn also allowed when its flows are clean on the concrete table (`dflow_ok`). `lemma_d_top` shows a closed
//! table always exists (the full one), and `lemma_sound_d` that the shipped claim implies the extended one: the
//! extension only adds a way to be allowed. Neither is a soundness proof: like `taint_sound`'s, the claim's force lies in
//! the rules matching the MIR semantics, which the statement fixes and the coordinator accepts. `taint_vd::taint_pipeline`
//! does not use them (it ensures `taint_sound`): on the shipped dumps they retire none of the excludes (CT-PROVE9), so
//! they stay the base the next rules (heap addresses, fail-stop branches, tags apart from payloads) build on.
#[allow(unused_imports)]
use crate::mir::*;
use crate::json::Json;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::fn_path;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_kind::*;
#[cfg(verus_keep_ghost)]
use crate::taint_acc::{acc_ty, vacc, aown};
#[cfg(verus_keep_ghost)]
use crate::taint_org::{ptr_free, pfuel};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ paths

/// A typed step of a path.
#[derive(PartialEq, Eq)]
pub enum DStep { Deref, Field(Ty, FieldIdx), Var(VariantIdx) }

/// A fact's kind (module doc).
#[derive(PartialEq, Eq)]
pub enum DK { O, N, Z, I, K, M, A, C, X, Y }

/// A kind of secrecy (not a link).
pub open spec fn dsk(k: DK) -> bool { k is O || k is N || k is Z || k is I || k is K || k is M }

/// An information kind: a secrecy kind other than `M`. `M` is structural (CTP9-R14): it marks a pointer that may sit off
/// an element boundary, made at every `Offset` whatever its operands, so it carries nothing of the secret; the channels
/// that turn one kind into another (a pun's tag, a punned write, the sources entering a call) count information kinds only.
pub open spec fn dik(k: DK) -> bool { dsk(k) && !(k is M) }

pub open spec fn dlim() -> nat { 24 }

pub open spec fn dcut(s: Seq<DStep>) -> Seq<DStep> { if s.len() > dlim() { s.take(dlim() as int) } else { s } }

/// The projection's `n`-th step is one the mirror knows, from type `t`, and so are those before it.
pub open spec fn dok(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> bool
    decreases n,
{
    if n == 0 { true } else if n > ps.len() { false } else {
        dok(m, t, ps, (n - 1) as nat) && match ps[n - 1] {
            ProjectionElem::Field(_, _) => ttys_along(m, t, ps, (n - 1) as nat) is Some,
            ProjectionElem::Unknown(_) => false,
            _ => true,
        }
    }
}

/// The typed steps of the first `n` projections (stopping at the first one not known).
pub open spec fn dsteps(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> Seq<DStep>
    decreases n,
{
    if n == 0 || n > ps.len() { seq![] } else if !dok(m, t, ps, n) { dsteps(m, t, ps, (n - 1) as nat) } else {
        let pre = dsteps(m, t, ps, (n - 1) as nat);
        match ps[n - 1] {
            ProjectionElem::Deref => pre.push(DStep::Deref),
            ProjectionElem::Field(f, _) => match ttys_along(m, t, ps, (n - 1) as nat) {
                Some(u) => pre.push(DStep::Field(u, f)),
                None => pre,
            },
            ProjectionElem::Downcast(v) => pre.push(DStep::Var(v)),
            _ => pre,
        }
    }
}

/// Place `p`'s steps, uncut.
pub open spec fn dfull(m: MirCrate, b: Body, p: Place) -> Seq<DStep> {
    if p.local < b.locals@.len() { dsteps(m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len()) } else { seq![] }
}

/// Place `p`'s path.
pub open spec fn dpath(m: MirCrate, b: Body, p: Place) -> Seq<DStep> { dcut(dfull(m, b, p)) }

/// Some step of `p` is not on its path (one the mirror does not know, or past `dlim`).
pub open spec fn dtrunc(m: MirCrate, b: Body, p: Place) -> bool {
    p.local >= b.locals@.len() || !dok(m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len()) || dfull(m, b, p).len() > dlim()
}

/// Fields of the type are disjoint storage: a tuple, a struct, an enum (under one variant).
pub open spec fn fdisj(m: MirCrate, u: Ty) -> bool {
    match rigid(m, u) {
        Some(RigidTy::Tuple(_)) => true,
        Some(RigidTy::Adt(_, _)) => adt_row(m, u) matches Some(a) && (a.kind is Struct || a.kind is Enum),
        _ => false,
    }
}

/// Two steps are two disjoint fields of one type.
pub open spec fn fsep(m: MirCrate, x: DStep, y: DStep) -> bool {
    match (x, y) {
        (DStep::Field(u, f), DStep::Field(w, g)) => u == w && f != g && fdisj(m, u),
        _ => false,
    }
}

/// **Two paths are apart**: they agree up to a step where they are two disjoint fields of one type.
pub open spec fn ddisj(m: MirCrate, a: Seq<DStep>, b: Seq<DStep>) -> bool {
    exists|j: int| 0 <= j < a.len() && j < b.len() && a.take(j) == b.take(j) && #[trigger] fsep(m, a[j], b[j])
}

/// Two paths may name overlapping storage.
pub open spec fn dov(m: MirCrate, a: Seq<DStep>, b: Seq<DStep>) -> bool { !ddisj(m, a, b) }

/// `a` is a prefix of `b`.
pub open spec fn dpre(a: Seq<DStep>, b: Seq<DStep>) -> bool { a.len() <= b.len() && b.take(a.len() as int) == a }

pub open spec fn has_deref(s: Seq<DStep>) -> bool { exists|j: int| 0 <= j < s.len() && s[j] == DStep::Deref }

/// Cutting is idempotent, and a cut path is a prefix of the path.
pub proof fn lemma_dcut(s: Seq<DStep>)
    ensures dcut(dcut(s)) == dcut(s), dpre(dcut(s), s), dcut(s).len() <= dlim(),
{
    if s.len() > dlim() { assert(s.take(dcut(s).len() as int) == dcut(s)); } else { assert(s.take(s.len() as int) == s); }
}

// ------------------------------------------------------------------ facts

/// A fact's source: the secret (`src`), or kind `k` at path `p` of local `l` on entry (a parameter; for a link, the
/// location `(l, p)` of the same fn).
pub ghost struct DL { pub src: bool, pub l: nat, pub p: Seq<DStep>, pub k: DK }

/// The subtree at path `p` may carry kind `k` from source `l`.
pub ghost struct DF { pub p: Seq<DStep>, pub k: DK, pub l: DL }

pub open spec fn dsrc() -> DL { DL { src: true, l: 0, p: seq![], k: DK::O } }

pub open spec fn dlab(l: nat, p: Seq<DStep>, k: DK) -> DL { DL { src: false, l, p: dcut(p), k } }

/// A fact at path `p`, cut at `dlim` steps. A link whose path is cut becomes a `Y` link: the pointer it named lies
/// somewhere below the cut path.
pub open spec fn df(p: Seq<DStep>, k: DK, l: DL) -> DF { DF { p: dcut(p), k: if p.len() > dlim() && !dsk(k) { DK::Y } else { k }, l } }

/// A source read at a deeper path: an entry source names the deeper subtree.
pub open spec fn lext(l: DL, r: Seq<DStep>) -> DL { if l.src { l } else { dlab(l.l, l.p + r, l.k) } }

/// Fact `f` as seen from a value read at path `r` (where the paths overlap): its path below `r`; or, where `f` covers
/// `r` or the two part by type, the whole value.
pub open spec fn drebase(f: DF, r: Seq<DStep>) -> DF {
    if dpre(r, f.p) { DF { p: f.p.skip(r.len() as int), k: f.k, l: f.l } }
    else if dpre(f.p, r) { DF { p: seq![], k: f.k, l: lext(f.l, r.skip(f.p.len() as int)) } }
    else { DF { p: seq![], k: f.k, l: f.l } }
}

/// One instance of a fn (CTP9-R9, the tabulation approach): fn `j` analysed under context `ctx`, each parameter's
/// (path, kind) pairs on entry; its facts `f` per local; and, per block, the instance its call or drop runs (`cs`).
pub ghost struct DInst {
    pub j: nat,
    pub ctx: Seq<ISet<(Seq<DStep>, DK)>>,
    pub f: Seq<ISet<DF>>,
    pub cs: Seq<nat>,
}

/// The deep tables of one dump: the instances `ins`, the concrete pairs `c` per (fn, local) (every instance's), and the
/// write effect `(wr, wu)` per fn (it may write through a pointer it was handed, transitively, and then return or unwind).
pub ghost struct DTabs {
    pub ins: Seq<DInst>,
    pub c: Seq<Seq<ISet<(Seq<DStep>, DK)>>>,
    pub wr: Seq<bool>,
    pub wu: Seq<bool>,
}

pub open spec fn dnode(f: Seq<ISet<DF>>, l: nat) -> ISet<DF> {
    if l < f.len() { f[l as int] } else { ISet::empty() }
}

/// A secrecy fact at path `p` is held at `p` or at a prefix of it (a fact covers its subtree: a node may cut its paths
/// shorter to stay small); a link as it is, or by a `Y` link that covers it (`dcover`).
pub open spec fn dheld(n: ISet<DF>, g: DF) -> bool {
    if dsk(g.k) { exists|j: int| 0 <= j <= g.p.len() && #[trigger] n.contains(DF { p: g.p.take(j), k: g.k, l: g.l }) }
    else { n.contains(g) || exists|e: DF| #[trigger] n.contains(e) && dcover(e, g) }
}

/// Link `e` covers link `g`: a `Y` link at a prefix of its path, to the same local at a prefix of its location.
pub open spec fn dcover(e: DF, g: DF) -> bool {
    e.k == DK::Y && !e.l.src && !g.l.src && e.l.l == g.l.l && dpre(e.p, g.p) && dpre(e.l.p, g.l.p)
}

/// Node `l` holds fact `g` (vacuous for a node the instance has no row for: no place names it).
pub open spec fn dhas(f: Seq<ISet<DF>>, l: nat, g: DF) -> bool {
    l < f.len() ==> dheld(f[l as int], g)
}

/// A context holds pair `x` (at its path or a prefix).
pub open spec fn cheld(n: ISet<(Seq<DStep>, DK)>, x: (Seq<DStep>, DK)) -> bool {
    exists|j: int| 0 <= j <= x.0.len() && #[trigger] n.contains((x.0.take(j), x.1))
}

pub open spec fn chas(c: Seq<Seq<ISet<(Seq<DStep>, DK)>>>, i: nat, l: nat, x: (Seq<DStep>, DK)) -> bool {
    i < c.len() && l < c[i as int].len() ==> c[i as int][l as int].contains(x)
}

pub open spec fn ctab(c: Seq<Seq<ISet<(Seq<DStep>, DK)>>>, i: nat, l: nat) -> ISet<(Seq<DStep>, DK)> {
    if i < c.len() && l < c[i as int].len() { c[i as int][l as int] } else { ISet::empty() }
}

// ------------------------------------------------------------------ reads

/// The sources a location may depend on (local `z`, full steps `r`, projection `ps`, `tr`: steps lost): an identity
/// fact on a pointer's own bytes at a `Deref` of the path (any identity fact of the local when steps were lost), or a
/// fact on an index local's own bytes (spec D7 keeps lengths public; an index is a `usize` read by value).
pub open spec fn dloc_r(m: MirCrate, f: Seq<ISet<DF>>, i: nat, z: nat, r: Seq<DStep>, ps: Seq<ProjectionElem>, tr: bool) -> ISet<DL> {
    ISet::new(|l: DL|
        (exists|h: DF| #[trigger] dnode(f, z).contains(h) && h.k == DK::I && h.l == l && dloc_hit(m, h.p, r, tr))
        || (exists|q: int, h: DF| 0 <= q < idx_locals(ps).len() && #[trigger] dnode(f, idx_locals(ps)[q]).contains(h)
            && down(h) && dbits(h.k) && h.l == l))
}

/// An identity fact at path `hp` bears on the location with steps `r`: steps were lost (`tr`), or it overlaps the path
/// up to one of its `Deref`s without lying below that `Deref` (`dloc_at`).
pub open spec fn dloc_hit(m: MirCrate, hp: Seq<DStep>, r: Seq<DStep>, tr: bool) -> bool {
    tr || exists|j: int| 0 <= j < r.len() && #[trigger] dloc_at(m, hp, r, j)
}

pub open spec fn dloc_at(m: MirCrate, hp: Seq<DStep>, r: Seq<DStep>, j: int) -> bool {
    r[j] == DStep::Deref && dov(m, hp, r.take(j)) && !(dpre(r.take(j), hp) && has_deref(hp.skip(j)))
}

pub open spec fn dloc(m: MirCrate, b: Body, f: Seq<ISet<DF>>, i: nat, p: Place) -> ISet<DL> {
    dloc_r(m, f, i, p.local as nat, dfull(m, b, p), p.projection@, dtrunc(m, b, p))
}

/// Every secrecy kind from source `l`, at path `p`.
pub open spec fn dall(p: Seq<DStep>, l: DL) -> ISet<DF> { ISet::new(|g: DF| g.p == dcut(p) && dsk(g.k) && g.l == l) }

/// Every secrecy kind from each source of `ls`, at path `p`.
pub open spec fn dalls(p: Seq<DStep>, ls: ISet<DL>) -> ISet<DF> { ISet::new(|g: DF| g.p == dcut(p) && dsk(g.k) && ls.contains(g.l)) }

/// What a read of place `p` yields: the secrecy facts of its local that overlap its path, rebased; every kind from what
/// its location depends on; and, for a buffer's length (spec D7), only its index locals'. A read carries no links
/// (CTP9-R10): a copy links to its source (`dcopy`), and `dback` follows the chain.
pub open spec fn dread(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, p: Place) -> ISet<DF> {
    let r = dpath(m, b, p);
    let loc = dalls(seq![], dloc(m, b, f, i, p));
    if len_place(m, tp, b, p) { ISet::new(|g: DF| g.p == seq![] && dsk(g.k) && exists|q: int, h: DF| 0 <= q < idx_locals(p.projection@).len()
        && #[trigger] dnode(f, idx_locals(p.projection@)[q]).contains(h) && down(h) && dbits(h.k) && h.l == g.l) }
    else { ISet::new(|g: DF| exists|h: DF| #[trigger] dnode(f, p.local as nat).contains(h) && dsk(h.k) && dov(m, h.p, r) && g == drebase(h, r)).union(loc) }
}

pub open spec fn dop(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, o: Operand) -> ISet<DF> {
    match o { Operand::Copy(p) => dread(m, tp, b, f, i, p), Operand::Move(p) => dread(m, tp, b, f, i, p), _ => ISet::empty() }
}

/// The value's own bytes (no `Deref` on the path).
pub open spec fn down(g: DF) -> bool { !has_deref(g.p) }

/// A kind of a value's own bytes: content, address, nullness, or a pointer's identity (a pointer compared or cast to an
/// integer shows which object it points at).
pub open spec fn dbits(k: DK) -> bool { k is O || k is N || k is Z || k is I }

/// The sources of a value's own facts of kinds `O`, `N`, `Z` or `I`: what a computed scalar carries.
pub open spec fn dscal(s: ISet<DF>) -> ISet<DL> {
    ISet::new(|l: DL| exists|h: DF| #[trigger] s.contains(h) && down(h) && dbits(h.k) && h.l == l)
}

pub open spec fn dkind_srcs(s: ISet<DF>, k: DK) -> ISet<DL> { ISet::new(|l: DL| exists|h: DF| #[trigger] s.contains(h) && h.k == k && h.l == l) }

/// Every source of the set's information facts (`dik`).
pub open spec fn dsrcs(s: ISet<DF>) -> ISet<DL> { ISet::new(|l: DL| exists|h: DF| #[trigger] s.contains(h) && dik(h.k) && h.l == l) }

/// A computed scalar: `O`, `N` and `Z` from the operands' own `O`, `N`, `Z`; tags from their tags (as `kbin`).
pub open spec fn dbin(s: ISet<DF>) -> ISet<DF> {
    ISet::new(|g: DF| g.p == seq![] && ((g.k == DK::O || g.k == DK::N || g.k == DK::Z) && dscal(s).contains(g.l)
        || g.k == DK::K && dkind_srcs(s, DK::K).contains(g.l)))
}

/// A link of kind `k` at path `p` to location `(q, r)`.
pub open spec fn dlink(p: Seq<DStep>, k: DK, q: nat, r: Seq<DStep>) -> DF { df(p, k, dlab(q, r, k)) }

/// The copy link of an operand: the value is a copy of the place's subtree.
pub open spec fn dcopy(m: MirCrate, b: Body, o: Operand, p: Seq<DStep>) -> ISet<DF> {
    match o {
        Operand::Copy(q) => iset![dlink(p, DK::C, q.local as nat, dpath(m, b, q))],
        Operand::Move(q) => iset![dlink(p, DK::C, q.local as nat, dpath(m, b, q))],
        _ => ISet::empty(),
    }
}

/// A cast from a pointer to a pointer: it keeps identity as identity.
pub open spec fn cptr(k: CastKind) -> bool { k is PtrToPtr || k is PointerCoercion }

/// A cast keeps the value's bits (and so its nullness).
pub open spec fn ckeep(k: CastKind) -> bool { k is Transmute || k is PtrToPtr || k is PointerExposeAddress || k is PointerCoercion }

/// What a cast yields: the memory its pointers reach as it was (a pointer cast moves no path); its own facts at the
/// whole value: `O`, `N` mixed, and from identity unless the cast is from a pointer to a pointer; `Z` kept by a cast
/// that keeps the bits (and from identity likewise), else from `O`, `N`, `Z`, `I`; identity kept, and from
/// the integer an exposed-provenance cast makes a pointer of; `M` and links kept; tags kept, and every secrecy source
/// when the cast is a pun (`taint_kind::pun`); and a copy link.
pub open spec fn dcast(m: MirCrate, b: Body, ck: CastKind, o: Operand, ty: Ty, x: ISet<DF>) -> ISet<DF> {
    let pn = pun(m, b, o, ty);
    ISet::new(|g: DF| exists|h: DF| #[trigger] x.contains(h) && h.l == g.l && (
        (!down(h) && g == h)
        || (down(h) && g.p == seq![] && (
            ((g.k == DK::O || g.k == DK::N) && (h.k == DK::O || h.k == DK::N || (h.k == DK::I && !cptr(ck))))
            || (g.k == DK::Z && (if ckeep(ck) { h.k == DK::Z || (h.k == DK::I && !cptr(ck)) } else { dbits(h.k) }))
            || (g.k == DK::I && (h.k == DK::I || (ck is PointerWithExposedProvenance && (h.k == DK::O || h.k == DK::N))))
            || (g.k == h.k && (h.k == DK::M || h.k == DK::A || h.k == DK::C || h.k == DK::X || h.k == DK::Y || h.k == DK::K))
            || (g.k == DK::K && pn && dik(h.k))))))
    .union(dcopy(m, b, o, seq![]))
}

/// The step an aggregate puts its operand `k` under (`None`: a raw pointer or a union, a whole-value pun).
pub open spec fn dagg_step(m: MirCrate, b: Body, ak: AggregateKind, p: Place, k: nat) -> Option<Seq<DStep>> {
    if agg_pun(m, b, ak, p) { None } else {
        match tplace_ty(m, b, p) {
            Some(u) => match ak {
                AggregateKind::Adt(_, v, _, _, _) => if adt_row(m, u) matches Some(a) && a.kind is Enum {
                    Some(seq![DStep::Var(v), DStep::Field(u, k as usize)])
                } else { Some(seq![DStep::Field(u, k as usize)]) },
                _ => Some(seq![DStep::Field(u, k as usize)]),
            },
            None => None,
        }
    }
}

/// What an aggregate yields: each operand's facts under its field (and a copy link); for a raw pointer, the data
/// pointer's memory as it was and the parts' own facts at the whole value; for a union or a type not known, the
/// operands' facts at the whole value, and their sources as tags (`agg_pun`).
pub open spec fn dagg(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, ak: AggregateKind, os: Seq<Operand>, p: Place) -> ISet<DF> {
    ISet::new(|g: DF| exists|k: int, h: DF| 0 <= k < os.len() && #[trigger] dop(m, tp, b, f, i, os[k]).contains(h) && h.l == g.l
        && match dagg_step(m, b, ak, p, k as nat) {
            Some(s) => g == df(s + h.p, h.k, h.l),
            None => (ak is RawPtr && k == 0 && !down(h) && g == h)
                || (g.p == seq![] && (g.k == h.k || g.k == DK::K && dik(h.k))),
        })
    .union(ISet::new(|g: DF| exists|k: int| 0 <= k < os.len() && #[trigger] dagg_copy(m, b, ak, os, p, k).contains(g)))
}

/// An `X` link at the whole value to the operand's place (a pun: its pointers lie somewhere in the value).
pub open spec fn dxlink(m: MirCrate, b: Body, o: Operand) -> ISet<DF> {
    match o {
        Operand::Copy(q) => iset![dlink(seq![], DK::X, q.local as nat, dpath(m, b, q))],
        Operand::Move(q) => iset![dlink(seq![], DK::X, q.local as nat, dpath(m, b, q))],
        _ => ISet::empty(),
    }
}

/// Operand `k`'s copy link under its field (a pun's, an `X` link at the whole value).
pub open spec fn dagg_copy(m: MirCrate, b: Body, ak: AggregateKind, os: Seq<Operand>, p: Place, k: int) -> ISet<DF> {
    match dagg_step(m, b, ak, p, k as nat) {
        Some(s) => dcopy(m, b, os[k], s),
        None => if ak is RawPtr && k == 0 { dcopy(m, b, os[k], seq![]) } else { dxlink(m, b, os[k]) },
    }
}

/// What a borrow of place `q` yields: a link to its location, its memory as seen through the pointer, and its location's
/// sources as identity and numeric address bits.
pub open spec fn dref(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, q: Place) -> ISet<DF> {
    let ls = dloc(m, b, f, i, q);
    iset![dlink(seq![], DK::A, q.local as nat, dpath(m, b, q))]
        .union(ISet::new(|g: DF| exists|h: DF| #[trigger] dread(m, tp, b, f, i, q).contains(h) && g == df(seq![DStep::Deref] + h.p, h.k, h.l)))
        .union(dlocf(ls))
}

/// A location's sources as a pointer's identity and numeric address bits.
pub open spec fn dlocf(ls: ISet<DL>) -> ISet<DF> { ISet::new(|g: DF| g.p == seq![] && (g.k == DK::I || g.k == DK::N) && ls.contains(g.l)) }

/// What rvalue `rv`, assigned to `p`, yields.
pub open spec fn drv(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, rv: Rvalue, p: Place) -> ISet<DF> {
    match rv {
        Rvalue::Use(o, _) => dop(m, tp, b, f, i, o).union(dcopy(m, b, o, seq![])),
        Rvalue::Repeat(o, _) => dop(m, tp, b, f, i, o).union(dcopy(m, b, o, seq![])),
        Rvalue::CopyForDeref(q) => dread(m, tp, b, f, i, q).union(dcopy(m, b, Operand::Copy(q), seq![])),
        Rvalue::Cast(ck, o, ty) => dcast(m, b, ck, o, ty, dop(m, tp, b, f, i, o)),
        Rvalue::UnaryOp(UnOp::PtrMetadata, o) => ISet::new(|g: DF| g.p == seq![] && (g.k == DK::O || g.k == DK::N || g.k == DK::Z)
            && exists|q: int, h: DF| 0 <= q < op_idx(o).len() && #[trigger] dnode(f, op_idx(o)[q]).contains(h)
                && down(h) && dbits(h.k) && h.l == g.l),
        Rvalue::UnaryOp(_, o) => dbin(dop(m, tp, b, f, i, o)),
        Rvalue::BinaryOp(op, x, y) => if op is Offset {
            dop(m, tp, b, f, i, x).union(dcopy(m, b, x, seq![])).union(iset![df(seq![], DK::M, dsrc())])
                .union(ISet::new(|g: DF| g.p == seq![] && (g.k == DK::I || g.k == DK::N || g.k == DK::Z) && dscal(dop(m, tp, b, f, i, y)).contains(g.l)))
        } else { dbin(dop(m, tp, b, f, i, x).union(dop(m, tp, b, f, i, y))) },
        Rvalue::CheckedBinaryOp(_, x, y) => dbin(dop(m, tp, b, f, i, x).union(dop(m, tp, b, f, i, y))),
        Rvalue::Aggregate(ak, os) => dagg(m, tp, b, f, i, ak, os@, p),
        Rvalue::Ref(_, _, q) => dref(m, tp, b, f, i, q),
        Rvalue::AddressOf(_, q) => dref(m, tp, b, f, i, q),
        Rvalue::Reborrow(_, _, q) => dref(m, tp, b, f, i, q),
        Rvalue::Discriminant(q) => ISet::new(|g: DF| g.p == seq![] && (g.k == DK::O || g.k == DK::N || g.k == DK::Z)
            && exists|h: DF| #[trigger] dread(m, tp, b, f, i, q).contains(h) && h.p == seq![] && h.k == DK::K && h.l == g.l),
        Rvalue::Len(q) => ISet::new(|g: DF| g.p == seq![] && (g.k == DK::O || g.k == DK::N || g.k == DK::Z)
            && exists|r: int, h: DF| 0 <= r < idx_locals(q.projection@).len() && #[trigger] dnode(f, idx_locals(q.projection@)[r]).contains(h)
                && down(h) && dbits(h.k) && h.l == g.l),
        Rvalue::ThreadLocalRef(_) => ISet::empty(),
        Rvalue::Unknown(_) => dall(seq![], dsrc()),
    }
}

// ------------------------------------------------------------------ the rules

/// A write of value facts `v` at path `r` of local `z`: each lands under the path; a pun write (`pn`) gives every
/// secrecy kind of each source; and the location's sources (`ls`) give every secrecy kind there. A public node
/// (`pub_node`) takes nothing: no value enters it (its `public` entry's claim).
pub open spec fn dwr(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat, r: Seq<DStep>, pn: bool, ls: ISet<DL>, v: ISet<DF>) -> bool {
    !pub_node(m, tp, i, z) ==> {
        &&& forall|g: DF| #[trigger] v.contains(g) ==> dhas(f, z, df(r + g.p, g.k, g.l))
        &&& pn ==> forall|g: DF, k: DK| v.contains(g) && dik(g.k) && dsk(k) ==> #[trigger] dhas(f, z, df(r, k, g.l))
        &&& forall|l: DL, k: DK| #[trigger] ls.contains(l) && dsk(k) ==> #[trigger] dhas(f, z, df(r, k, l))
    }
}

/// A write into place `p` (`taint_kind::wpun`: a pun).
pub open spec fn dwrite(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, p: Place, v: ISet<DF>) -> bool {
    dwr(m, tp, f, i, p.local as nat, dpath(m, b, p), wpun(m, b, p), dloc(m, b, f, i, p), v)
}

/// A write through pointer place `q` (into `*q`), bytewise.
pub open spec fn dwrite_thru(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, q: Place, v: ISet<DF>) -> bool {
    let r = dfull(m, b, q).push(DStep::Deref);
    dwr(m, tp, f, i, q.local as nat, dcut(r), false, dloc_r(m, f, i, q.local as nat, r, q.projection@, dtrunc(m, b, q)), v)
}

/// Two paths are on one line (one is a prefix of the other).
pub open spec fn dcmp(a: Seq<DStep>, b: Seq<DStep>) -> bool { dpre(a, b) || dpre(b, a) }

/// The links of local `z` carry back what lies below them (`a` the link, `g` a fact of the same node):
/// - a secrecy fact below an `A` link's `Deref`, or below a `C` link's path, lands at the same path below the location;
///   any other secrecy fact on the link's line (at its path, above it, or below an `X` or `Y` link's), on the whole
///   location (a fact covers its subtree, memory included; a node may cut paths);
/// - a link below an `A` link's `Deref`, or below a `Deref` under a `C` link's path, lands at the same path below the
///   location; a link below a `Deref` under an `X` or `Y` link's path, and any link on the line of a `Y` link (either
///   being one), lands on the whole location as a `Y` link.
pub open spec fn dback(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat) -> bool {
    forall|a: DF, g: DF| #[trigger] dnode(f, z).contains(a) && #[trigger] dnode(f, z).contains(g) && !dsk(a.k) && !a.l.src
        && !pub_node(m, tp, i, a.l.l) ==> {
        let xa = a.k == DK::X || a.k == DK::Y;
        let base = if a.k == DK::A { a.p.push(DStep::Deref) } else { a.p };
        &&& dsk(g.k) && !xa && dpre(base, g.p) ==> dhas(f, a.l.l, df(a.l.p + g.p.skip(base.len() as int), g.k, g.l))
        &&& dsk(g.k) && (xa || !dpre(base, g.p)) && dcmp(g.p, a.p) ==> dhas(f, a.l.l, df(a.l.p, g.k, g.l))
        &&& !dsk(g.k) && !xa && dpre(base, g.p) && (a.k == DK::A || has_deref(g.p.skip(base.len() as int)))
            ==> dhas(f, a.l.l, df(a.l.p + g.p.skip(base.len() as int), g.k, g.l))
        &&& !dsk(g.k) && (xa && dpre(a.p, g.p) && has_deref(g.p.skip(a.p.len() as int)) || (g.k == DK::Y || a.k == DK::Y) && dcmp(g.p, a.p))
            ==> dhas(f, a.l.l, df(a.l.p, DK::Y, g.l))
    }
}

/// A `copy_nonoverlapping` (`*dst = *src`, bytewise): the source's memory lands in the destination's at the same paths
/// when neither pointer may be off an element boundary, else at its whole subtree; and the count's sources (which bytes
/// are overwritten) give every kind there.
pub open spec fn dcno(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, x: CopyNonOverlapping) -> bool {
    let s = dop(m, tp, b, f, i, x.src);
    let mis = dmis(m, tp, b, f, i, x.src) || dmis(m, tp, b, f, i, x.dst);
    match x.dst {
        Operand::Copy(q) => dcno_into(m, tp, b, f, i, q, s, mis, dscal(dop(m, tp, b, f, i, x.count)), dmem_link(m, b, seq![], x.src, mis)),
        Operand::Move(q) => dcno_into(m, tp, b, f, i, q, s, mis, dscal(dop(m, tp, b, f, i, x.count)), dmem_link(m, b, seq![], x.src, mis)),
        _ => true,
    }
}

pub open spec fn dcno_into(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, q: Place, s: ISet<DF>, mis: bool, cnt: ISet<DL>, lk: ISet<DF>) -> bool {
    &&& dwrite_thru(m, tp, b, f, i, q, ISet::new(|g: DF| exists|h: DF| #[trigger] s.contains(h) && h.p.len() > 0 && h.p[0] == DStep::Deref
        && (if mis { g == DF { p: seq![], k: h.k, l: h.l } } else { g == DF { p: h.p.skip(1), k: h.k, l: h.l } })))
    &&& dwrite_thru(m, tp, b, f, i, q, ISet::new(|g: DF| exists|h: DF| #[trigger] s.contains(h) && h.p == Seq::<DStep>::empty() && dsk(h.k) && g == h))
    &&& dwrite_thru(m, tp, b, f, i, q, lk)
    &&& dwrite_thru(m, tp, b, f, i, q, dalls(seq![], cnt))
}

/// A link at path `p` to the memory pointer operand `o` points at: a copy of it (`C`), or, when the copy may be off an
/// element boundary (`mis`) or the pointer's path lost steps, may point anywhere below the pointer's place (`X`).
pub open spec fn dmem_link(m: MirCrate, b: Body, p: Seq<DStep>, o: Operand, mis: bool) -> ISet<DF> {
    match o {
        Operand::Copy(q) => if mis || dtrunc(m, b, q) { iset![dlink(p, DK::X, q.local as nat, dpath(m, b, q))] }
            else { iset![dlink(p, DK::C, q.local as nat, dfull(m, b, q).push(DStep::Deref))] },
        Operand::Move(q) => if mis || dtrunc(m, b, q) { iset![dlink(p, DK::X, q.local as nat, dpath(m, b, q))] }
            else { iset![dlink(p, DK::C, q.local as nat, dfull(m, b, q).push(DStep::Deref))] },
        _ => ISet::empty(),
    }
}

/// The operand may be off an element boundary (concretely).
pub open spec fn dmis(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, o: Operand) -> bool {
    exists|h: DF| #[trigger] dop(m, tp, b, f, i, o).contains(h) && down(h) && h.k == DK::M
}

pub open spec fn d_stmt(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => dwrite(m, tp, b, f, i, p, drv(m, tp, b, f, i, rv, p)),
        StatementKind::SetDiscriminant { place, variant_index: _ } => dwrite(m, tp, b, f, i, place, ISet::empty()),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => dcno(m, tp, b, f, i, x),
        _ => true,
    }
}

// ------------------------------------------------------------------ calls

/// The sources entering a call: every source of its arguments' facts, and the secret when the callee may originate one.
pub open spec fn denter(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, func: Operand, args: Seq<Operand>) -> ISet<DL> {
    ISet::new(|l: DL| (exists|k: int| 0 <= k < args.len() && #[trigger] dsrcs(dop(m, tp, b, f, i, args[k])).contains(l))
        || (call_orig(m, o, func) && l == dsrc()))
}

/// Some link of a callee's parameter node lies on the way to location `lp` (at or above a `Deref` on it): the parameter's
/// pointers there may not be those it was handed.
pub open spec fn dredir(n: ISet<DF>, lp: Seq<DStep>) -> bool {
    exists|e: DF| #[trigger] n.contains(e) && !dsk(e.k) && dpre(e.p, lp) && has_deref(lp.skip(e.p.len() as int))
}

/// `X` links at path `p` to every argument's place and the destination's.
pub open spec fn dopq(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place, p: Seq<DStep>) -> ISet<DF> {
    ISet::new(|x: DF| x == dlink(p, DK::X, dest.local as nat, dpath(m, b, dest)) || exists|k: int| 0 <= k < args.len() && match #[trigger] args[k] {
        Operand::Copy(q) => x == dlink(p, DK::X, q.local as nat, dpath(m, b, q)),
        Operand::Move(q) => x == dlink(p, DK::X, q.local as nat, dpath(m, b, q)),
        _ => false,
    })
}

/// A callee instance's exit fact `g` (its nodes `fy`) as the caller sees it:
/// - a secrecy fact, as it is;
/// - a link to parameter `k + 1`'s location `lp`, when the parameter's pointers on the way to it are those it was handed
///   (`dredir`), a link to the argument's place below it;
/// - a link to a location with no `Deref` on its path otherwise (the callee's frame), nothing: it dies with the call;
/// - any other link (to memory the callee reached, by its own pointers), `X` links to every argument's place and the
///   destination's (`dopq`): what a callee can reach after it returns lies below what it was handed or what it returns.
pub open spec fn dret1(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place, fy: Seq<ISet<DF>>, g: DF) -> ISet<DF> {
    if dsk(g.k) { iset![g] }
    else if g.l.src { ISet::empty() }
    else if 1 <= g.l.l <= args.len() && !dredir(dnode(fy, g.l.l), g.l.p) && match args[g.l.l - 1] {
        Operand::Copy(q) => !dtrunc(m, b, q),
        Operand::Move(q) => !dtrunc(m, b, q),
        _ => false,
    } {
        match args[g.l.l - 1] {
            Operand::Copy(q) => iset![df(g.p, g.k, dlab(q.local as nat, dfull(m, b, q) + g.l.p, g.k))],
            Operand::Move(q) => iset![df(g.p, g.k, dlab(q.local as nat, dfull(m, b, q) + g.l.p, g.k))],
            _ => ISet::empty(),
        }
    }
    else if g.k == DK::A && !has_deref(g.l.p) { ISet::empty() }
    else { dopq(m, b, args, dest, g.p) }
}

pub open spec fn dret(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place, fy: Seq<ISet<DF>>, s: ISet<DF>) -> ISet<DF> {
    ISet::new(|x: DF| exists|g: DF| #[trigger] s.contains(g) && dret1(m, b, args, dest, fy, g).contains(x))
}

/// What instance nodes `fy` write back through parameter `l`: its secrecy facts (one at a path with no `Deref` covers
/// the memory below), and its links below a `Deref`.
pub open spec fn dback_set(fy: Seq<ISet<DF>>, l: nat) -> ISet<DF> {
    ISet::new(|g: DF| dnode(fy, l).contains(g) && (dsk(g.k) || has_deref(g.p)))
}

/// Instance `y` of fn `j` runs this call: its context holds every argument's secrecy facts as pairs.
pub open spec fn dctx_ok(m: MirCrate, tp: TPol, b: Body, dt: DTabs, f: Seq<ISet<DF>>, i: nat, j: nat, y: nat, args: Seq<Operand>) -> bool {
    &&& y < dt.ins.len() && dt.ins[y as int].j == j && dt.ins[y as int].ctx.len() == args.len()
    &&& forall|k: int, h: DF| 0 <= k < args.len() && #[trigger] dop(m, tp, b, f, i, args[k]).contains(h) && dsk(h.k)
        ==> cheld(dt.ins[y as int].ctx[k], (h.p, h.k))
}

/// The unwind action leaves no path out of the call (`Unreachable`, `Terminate`): a write the callee makes before it
/// unwinds is never observed.
pub open spec fn unw_none(u: Json) -> bool {
    match u { Json::Str(x) => x@ == b"Unreachable"@ || x@ == b"Terminate"@, _ => false }
}

/// The callee's write effect `(r, u)`: it may write through what it was handed and then return (`r`), or then unwind
/// (`u`). A fn with a body: its table bits; a heap-model fn: the model (a reallocation and `write_bytes` write); any
/// other fn with no body: it writes when an argument may hold a pointer; an unknown callee writes.
pub open spec fn dcw(m: MirCrate, b: Body, dt: DTabs, func: Operand, args: Seq<Operand>) -> (bool, bool) {
    match call_target(m, func, args.len()) {
        Some(j) => match inst_body(m, j) {
            Some(_) => (j < dt.wr.len() && dt.wr[j as int], j < dt.wu.len() && dt.wu[j as int]),
            None => match hmod(m, j) {
                Some(h) => (h is Realloc || h is WriteBytes, h is Realloc || h is WriteBytes),
                None => {
                    let w = exists|k: int| 0 <= k < args.len() && !(match #[trigger] crate::taint::op_ty(m, b, args[k]) { Some(u) => ptr_free(m, u, pfuel()), None => false });
                    (w, w)
                },
            },
        },
        None => (true, true),
    }
}

/// A write the callee makes is observed after the call: it returns into `target`, or unwinds where the unwind may lead.
pub open spec fn dwr_call(m: MirCrate, b: Body, dt: DTabs, func: Operand, args: Seq<Operand>, target: Option<BasicBlockIdx>, unwind: Json) -> bool {
    (dcw(m, b, dt, func, args).0 && target is Some) || (dcw(m, b, dt, func, args).1 && !unw_none(unwind))
}

pub open spec fn pl_deref(p: Place) -> bool { exists|j: int| 0 <= j < p.projection@.len() && p.projection@[j] is Deref }

/// Fn body `b` writes through a pointer itself, or after a call that returns: an assignment or `SetDiscriminant` below a
/// `Deref`, a `copy_nonoverlapping`, a drop (its glue), inline assembly, a statement or a terminator the mirror does not
/// know, or a call whose callee writes and returns.
pub open spec fn dwrites(m: MirCrate, dt: DTabs, b: Body) -> bool {
    ||| exists|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len() && match (#[trigger] b.blocks@[bb].statements@[k]).kind {
        StatementKind::Assign(p, _) => pl_deref(p),
        StatementKind::SetDiscriminant { place, variant_index: _ } => pl_deref(place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => true,
        StatementKind::Unknown(_) => true,
        _ => false,
    }
    ||| exists|bb: int| 0 <= bb < b.blocks@.len() && match (#[trigger] b.blocks@[bb].terminator).kind {
        TerminatorKind::Call { func, args, target, .. } => dcw(m, b, dt, func, args@).0 && target is Some,
        TerminatorKind::Drop { .. } => true,
        TerminatorKind::InlineAsm { .. } => true,
        TerminatorKind::Unknown(_) => true,
        _ => false,
    }
}

/// Fn body `b` may unwind out after a callee's write: a call whose callee writes and unwinds, where the unwind may lead.
pub open spec fn dwrites_u(m: MirCrate, dt: DTabs, b: Body) -> bool {
    exists|bb: int| 0 <= bb < b.blocks@.len() && match (#[trigger] b.blocks@[bb].terminator).kind {
        TerminatorKind::Call { func, args, unwind, .. } => dcw(m, b, dt, func, args@).1 && !unw_none(unwind),
        _ => false,
    }
}

/// The write effect is closed: a fn that writes (`dwrites`) may then return or unwind; one whose callee's write may
/// unwind through it may unwind.
pub open spec fn w_closed(m: MirCrate, dt: DTabs) -> bool {
    &&& dt.wr.len() == m.insts@.len() && dt.wu.len() == m.insts@.len()
    &&& forall|j: nat| j < m.insts@.len() && #[trigger] inst_body(m, j) is Some && dwrites(m, dt, inst_body(m, j)->Some_0) ==> dt.wr[j as int] && dt.wu[j as int]
    &&& forall|j: nat| j < m.insts@.len() && #[trigger] inst_body(m, j) is Some && dwrites_u(m, dt, inst_body(m, j)->Some_0) ==> dt.wu[j as int]
}

/// Each operand's place, as a location to write through: every kind of `ls` over its whole subtree.
pub open spec fn dpollute(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, args: Seq<Operand>, ls: ISet<DL>) -> bool {
    forall|k: int| 0 <= k < args.len() ==> match #[trigger] args[k] {
        Operand::Copy(q) => dwrite(m, tp, b, f, i, q, dalls(seq![], ls)),
        Operand::Move(q) => dwrite(m, tp, b, f, i, q, dalls(seq![], ls)),
        _ => true,
    }
}

/// `X` links from the result to every argument's place.
pub open spec fn dxlinks(m: MirCrate, b: Body, args: Seq<Operand>) -> ISet<DF> {
    ISet::new(|g: DF| exists|k: int| 0 <= k < args.len() && match #[trigger] args[k] {
        Operand::Copy(q) => g == dlink(seq![], DK::X, q.local as nat, dpath(m, b, q)),
        Operand::Move(q) => g == dlink(seq![], DK::X, q.local as nat, dpath(m, b, q)),
        _ => false,
    })
}

/// A root's result: every kind of what enters (`O`, `N`, `Z`, `M` and the memory it reaches), identity from the
/// arguments' identities, tags from their tags (CTP7-R1); a `verdict` root's bool, nothing; an accept tuple's
/// (`taint_acc::vacc`), its fields that hold no bool only.
pub open spec fn droot_ret(m: MirCrate, pol: Policy, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, j: nat,
    func: Operand, args: Seq<Operand>) -> ISet<DF>
{
    let en = denter(m, tp, b, f, o, i, func, args);
    let ids = ISet::new(|l: DL| exists|k: int| 0 <= k < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[k]), DK::I).contains(l));
    let tags = ISet::new(|l: DL| exists|k: int| 0 <= k < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[k]), DK::K).contains(l));
    let all = ISet::new(|g: DF| g.p == seq![] && dsk(g.k) && (if g.k == DK::I { ids.contains(g.l) } else if g.k == DK::K { tags.contains(g.l) } else { en.contains(g.l) }));
    if vroot(m, pol, tp, j) { ISet::empty() }
    else if vacc(m, pol, tp, j) {
        ISet::new(|g: DF| exists|h: DF, q: int| #[trigger] all.contains(h) && #[trigger] dacc_field(m, inst_body(m, j)->Some_0.locals@[0].ty, q)
            && g == df(seq![DStep::Field(inst_body(m, j)->Some_0.locals@[0].ty, q as usize)], h.k, h.l))
    } else { all }
}

/// Field `q` of accept tuple `u` holds no bool.
pub open spec fn dacc_field(m: MirCrate, u: Ty, q: int) -> bool {
    acc_ty(m, u) && match rigid(m, u) {
        Some(RigidTy::Tuple(ts)) => 0 <= q < ts@.len() && rigid(m, ts@[q]) != Some(RigidTy::Bool),
        _ => false,
    }
}

/// A heap-model fn's result and effects (`sem_heap`, `lemma_heap_fresh`): an allocation's result, the numeric address
/// and nullness bits of what enters (its identity is a fresh block's, its memory not initialised); a
/// reallocation's, those and the old block's memory at the same paths (a fact at the old pointer covers it), its
/// pointers linked to the old block's; `write_bytes`, its value's every kind over the
/// destination's memory; the others nothing.
pub open spec fn dheap(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, h: crate::sem_heap::HeapFn,
    func: Operand, args: Seq<Operand>, dest: Place) -> bool
{
    let en = denter(m, tp, b, f, o, i, func, args);
    let nb = ISet::new(|g: DF| g.p == seq![] && (g.k == DK::N || g.k == DK::Z) && en.contains(g.l));
    match h {
        crate::sem_heap::HeapFn::Alloc => dwrite(m, tp, b, f, i, dest, nb),
        crate::sem_heap::HeapFn::AllocZeroed => dwrite(m, tp, b, f, i, dest, nb),
        crate::sem_heap::HeapFn::Realloc => args.len() >= 1 ==> dwrite(m, tp, b, f, i, dest, nb.union(ISet::new(|g: DF|
            exists|x: DF| #[trigger] dop(m, tp, b, f, i, args[0]).contains(x) && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x
                || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l))))
            .union(dmem_link(m, b, seq![DStep::Deref], args[0], false))),
        crate::sem_heap::HeapFn::WriteBytes => args.len() >= 2 ==> match args[0] {
            Operand::Copy(q) => dwrite_thru(m, tp, b, f, i, q, dalls(seq![], dscal(dop(m, tp, b, f, i, args[1])))),
            Operand::Move(q) => dwrite_thru(m, tp, b, f, i, q, dalls(seq![], dscal(dop(m, tp, b, f, i, args[1])))),
            _ => true,
        },
        _ => true,
    }
}

/// A call: its effects on the caller (`d_call_eff`); and a callee the reach analyses but does not follow (an excluded fn)
/// still runs an instance whose context holds the arguments' facts (`dctx_ok`), so what it calls is judged with the
/// secret it was handed (its result and writes stay opaque: every kind of what enters). Without it an excluded fn ran
/// only its entry instance, which holds no secret, and every fn reached only through it passed the deep test
/// (docs/rca/2026-12-09-taint-deep-excluded-context.md).
pub open spec fn d_call(m: MirCrate, pol: Policy, tp: TPol, b: Body, dt: DTabs, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, y: nat,
    func: Operand, args: Seq<Operand>, dest: Place, target: Option<BasicBlockIdx>, unwind: Json) -> bool
{
    &&& d_call_eff(m, pol, tp, b, dt, f, o, i, y, func, args, dest, target, unwind)
    &&& match call_target(m, func, args.len()) {
        Some(j) => analysed(m, pol, j) && !follows(m, pol, tp, j) ==> dctx_ok(m, tp, b, dt, f, i, j, y, args),
        None => true,
    }
}

pub open spec fn d_call_eff(m: MirCrate, pol: Policy, tp: TPol, b: Body, dt: DTabs, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, y: nat,
    func: Operand, args: Seq<Operand>, dest: Place, target: Option<BasicBlockIdx>, unwind: Json) -> bool
{
    let en = denter(m, tp, b, f, o, i, func, args);
    match call_target(m, func, args.len()) {
        Some(j) => if follows(m, pol, tp, j) {
            // instance `y` of the callee: the result, and what it writes through its parameters lands in the arguments'
            &&& dctx_ok(m, tp, b, dt, f, i, j, y, args)
            &&& dwrite(m, tp, b, f, i, dest, dret(m, b, args, dest, dt.ins[y as int].f, dnode(dt.ins[y as int].f, 0)))
            &&& forall|k: int| 0 <= k < args.len() ==> match #[trigger] args[k] {
                Operand::Copy(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, dt.ins[y as int].f, dback_set(dt.ins[y as int].f, (k + 1) as nat))),
                Operand::Move(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, dt.ins[y as int].f, dback_set(dt.ins[y as int].f, (k + 1) as nat))),
                _ => true,
            }
        } else if root_fn(m, pol, j) {
            &&& dwrite(m, tp, b, f, i, dest, droot_ret(m, pol, tp, b, f, o, i, j, func, args).union(dxlinks(m, b, args)))
            &&& dwr_call(m, b, dt, func, args, target, unwind) ==> dpollute(m, tp, b, f, i, args, en)
        } else if hmod(m, j) is Some {
            dheap(m, tp, b, f, o, i, hmod(m, j)->Some_0, func, args, dest)
        } else {
            &&& dwrite(m, tp, b, f, i, dest, dalls(seq![], en).union(dxlinks(m, b, args)))
            &&& dwr_call(m, b, dt, func, args, target, unwind) ==> dpollute(m, tp, b, f, i, args, en)
        },
        None => {
            &&& dwrite(m, tp, b, f, i, dest, dalls(seq![], en).union(dxlinks(m, b, args)))
            &&& dpollute(m, tp, b, f, i, args, en)
        },
    }
}

/// A drop: instance `y` of its glue runs it, and the glue's parameter (a pointer to the place) holds the place's facts
/// below its `Deref`, and the place's location as identity and numeric address bits.
pub open spec fn d_drop(m: MirCrate, tp: TPol, b: Body, dt: DTabs, f: Seq<ISet<DF>>, i: nat, y: nat, p: Place) -> bool {
    match drop_target(m, b, p) {
        Some(Some(g)) => inst_body(m, g) is Some ==> {
            &&& y < dt.ins.len() && dt.ins[y as int].j == g
            &&& dt.ins[y as int].ctx.len() >= 1 ==> forall|h: DF| #[trigger] dread(m, tp, b, f, i, p).contains(h) && dsk(h.k)
                ==> cheld(dt.ins[y as int].ctx[0], (dcut(seq![DStep::Deref] + h.p), h.k))
            &&& dt.ins[y as int].ctx.len() >= 1 ==> forall|h: DF| #[trigger] dlocf(dloc(m, b, f, i, p)).contains(h)
                ==> cheld(dt.ins[y as int].ctx[0], (h.p, h.k))
        },
        _ => true,
    }
}

pub open spec fn d_term(m: MirCrate, pol: Policy, tp: TPol, b: Body, dt: DTabs, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, y: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, target, unwind } => d_call(m, pol, tp, b, dt, f, o, i, y, func, args@, destination, target, unwind),
        TerminatorKind::Drop { place, .. } => d_drop(m, tp, b, dt, f, i, y, place),
        _ => true,
    }
}

/// Instance `x` (of fn `i`, body `b`) is closed: its statements and terminators, its links, its parameters' entry facts
/// (its context's pairs, from the secret), and the fn's concrete pairs hold its secrecy facts.
pub open spec fn d_inst(m: MirCrate, pol: Policy, tp: TPol, dt: DTabs, o: Seq<bool>, x: nat, i: nat, b: Body) -> bool {
    let f = dt.ins[x as int].f;
    let cs = dt.ins[x as int].cs;
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> d_stmt(m, tp, b, f, i, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> d_term(m, pol, tp, b, dt, f, o, i, cs[bb], #[trigger] b.blocks@[bb].terminator.kind)
    &&& forall|z: nat| z < b.locals@.len() ==> #[trigger] dback(m, tp, f, i, z)
    &&& forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= b.arg_count && !pub_node(m, tp, i, l) && #[trigger] dt.ins[x as int].ctx[l - 1].contains(x2)
        ==> dhas(f, l, df(x2.0, x2.1, dsrc()))
    &&& forall|l: nat, k: DK| src_node(m, tp, i, l) && dsk(k) ==> #[trigger] dhas(f, l, df(seq![], k, dsrc()))
    &&& forall|l: nat, g: DF| #[trigger] dnode(f, l).contains(g) && dsk(g.k) ==> chas(dt.c, i, l, (g.p, g.k))
}

/// The tables have a row for every local of every fn with a body, and every instance one per local, block and
/// parameter of its fn.
pub open spec fn dshape(m: MirCrate, dt: DTabs) -> bool {
    &&& dt.c.len() == m.insts@.len()
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] inst_body(m, i) is Some ==> dt.c[i as int].len() == inst_body(m, i)->Some_0.locals@.len()
    &&& forall|x: int| 0 <= x < dt.ins.len() && #[trigger] inst_body(m, dt.ins[x].j) is Some ==> {
        let b = inst_body(m, dt.ins[x].j)->Some_0;
        dt.ins[x].f.len() == b.locals@.len() && dt.ins[x].cs.len() == b.blocks@.len() && dt.ins[x].ctx.len() == b.arg_count
    }
}

/// **The deep tables are closed**: the write effect is closed, every analysed fn has an instance (its own entry, from
/// no caller), and every instance of an analysed fn is closed under the rules.
pub open spec fn d_closed(m: MirCrate, pol: Policy, tp: TPol, o: Seq<bool>, dt: DTabs) -> bool {
    &&& dshape(m, dt) && w_closed(m, dt)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> exists|x: int| 0 <= x < dt.ins.len() && #[trigger] dt.ins[x].j == i
    &&& forall|x: int| 0 <= x < dt.ins.len() && #[trigger] analysed(m, pol, dt.ins[x].j)
        ==> d_inst(m, pol, tp, dt, o, x as nat, dt.ins[x].j, inst_body(m, dt.ins[x].j)->Some_0)
}

// ------------------------------------------------------------------ the flow test on the concrete table

/// An operand's own bytes may be secret in some instance of fn `i` (a decision reads its own bytes; `zero`: only
/// whether it is zero).
pub open spec fn dcown(m: MirCrate, tp: TPol, b: Body, dt: DTabs, i: nat, o: Operand, zero: bool) -> bool {
    exists|x: int, h: DF| 0 <= x < dt.ins.len() && dt.ins[x].j == i && #[trigger] dop(m, tp, b, dt.ins[x].f, i, o).contains(h)
        && !has_deref(h.p) && (if zero { h.k == DK::Z || h.k == DK::I } else { dbits(h.k) })
}

/// An index local's value may be secret: a concrete pair on its own bytes (E2: an index is a `usize` read by value, so
/// its own bytes are its whole value).
pub open spec fn dix(dt: DTabs, i: nat, l: nat) -> bool {
    exists|x: (Seq<DStep>, DK)| #[trigger] ctab(dt.c, i, l).contains(x) && !has_deref(x.0) && dbits(x.1)
}

pub open spec fn didx_ok(dt: DTabs, i: nat, ps: Seq<ProjectionElem>) -> bool {
    forall|k: int| 0 <= k < ps.len() && (#[trigger] ps[k]) is Index ==> !dix(dt, i, ps[k]->Index_0 as nat)
}

pub open spec fn dop_iok(dt: DTabs, i: nat, o: Operand) -> bool {
    match o { Operand::Copy(p) => didx_ok(dt, i, p.projection@), Operand::Move(p) => didx_ok(dt, i, p.projection@), _ => true }
}

pub open spec fn drv_iok(dt: DTabs, i: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => didx_ok(dt, i, p.projection@),
        Rvalue::CopyForDeref(p) => didx_ok(dt, i, p.projection@),
        Rvalue::Discriminant(p) => didx_ok(dt, i, p.projection@),
        Rvalue::Len(p) => didx_ok(dt, i, p.projection@),
        Rvalue::Ref(_, _, p) => didx_ok(dt, i, p.projection@),
        Rvalue::Reborrow(_, _, p) => didx_ok(dt, i, p.projection@),
        Rvalue::Aggregate(_, os) => forall|k: int| 0 <= k < os@.len() ==> dop_iok(dt, i, #[trigger] os@[k]),
        Rvalue::BinaryOp(_, x, y) => dop_iok(dt, i, x) && dop_iok(dt, i, y),
        Rvalue::CheckedBinaryOp(_, x, y) => dop_iok(dt, i, x) && dop_iok(dt, i, y),
        Rvalue::Cast(_, o, _) => dop_iok(dt, i, o),
        Rvalue::Repeat(o, _) => dop_iok(dt, i, o),
        Rvalue::UnaryOp(_, o) => dop_iok(dt, i, o),
        Rvalue::Use(o, _) => dop_iok(dt, i, o),
        _ => true,
    }
}

pub open spec fn dbin_ok(m: MirCrate, tp: TPol, b: Body, dt: DTabs, i: nat, op: BinOp, x: Operand, y: Operand) -> bool {
    &&& (op is Div || op is Rem || op is Unknown) ==> !dcown(m, tp, b, dt, i, x, false) && !dcown(m, tp, b, dt, i, y, false)
    &&& (op is Shl || op is ShlUnchecked || op is Shr || op is ShrUnchecked || op is Offset) ==> !dcown(m, tp, b, dt, i, y, false)
}

pub open spec fn dstmt_flow_ok(m: MirCrate, tp: TPol, b: Body, dt: DTabs, i: nat, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => didx_ok(dt, i, p.projection@) && drv_iok(dt, i, rv) && match rv {
            Rvalue::BinaryOp(op, x, y) => dbin_ok(m, tp, b, dt, i, op, x, y),
            Rvalue::CheckedBinaryOp(op, x, y) => dbin_ok(m, tp, b, dt, i, op, x, y),
            Rvalue::Cast(k, o, ty) => cast_vt(m, b, k, o, ty) ==> !dcown(m, tp, b, dt, i, o, false),
            _ => true,
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } => didx_ok(dt, i, place.projection@),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => dop_iok(dt, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) =>
            dop_iok(dt, i, c.src) && dop_iok(dt, i, c.dst) && dop_iok(dt, i, c.count) && !dcown(m, tp, b, dt, i, c.count, false),
        _ => true,
    }
}

/// A switch whose only listed value is 0 asks only whether its operand is zero.
pub open spec fn zero_only(t: SwitchTargets) -> bool { t.branches@.len() == 1 && t.branches@[0].0 == 0 }

pub open spec fn dterm_flow_ok(m: MirCrate, tp: TPol, b: Body, dt: DTabs, i: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::SwitchInt { discr, targets } => dop_iok(dt, i, discr) && !dcown(m, tp, b, dt, i, discr, zero_only(targets)),
        TerminatorKind::Assert { cond, .. } => dop_iok(dt, i, cond) && !dcown(m, tp, b, dt, i, cond, false),
        TerminatorKind::Call { func, args, destination, .. } =>
            dop_iok(dt, i, func) && didx_ok(dt, i, destination.projection@) && forall|k: int| 0 <= k < args@.len() ==> dop_iok(dt, i, #[trigger] args@[k]),
        TerminatorKind::Drop { place, .. } => didx_ok(dt, i, place.projection@),
        _ => true,
    }
}

/// **Fn `i`'s flows are clean on the concrete deep table**: no opaque statement, and no value whose own bytes may be
/// secret concretely decides a branch or an assert (a switch on zero alone: whether it is zero), feeds a `dbin_ok` or
/// `cast_vt` operand or a copy's count, or indexes a place.
pub open spec fn dflow_ok(m: MirCrate, tp: TPol, dt: DTabs, i: nat, b: Body) -> bool {
    &&& !body_opq(b)
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> dstmt_flow_ok(m, tp, b, dt, i, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> dterm_flow_ok(m, tp, b, dt, i, #[trigger] b.blocks@[bb].terminator.kind)
}

// ------------------------------------------------------------------ the deep flow test against the shallow one

/// The deep table covers the shallow one at an index: a tainted index local has a secret own pair (E2: the deep test
/// reads the index's own bits where the shallow one reads `t`).
pub open spec fn dcov_ix(t: Seq<Seq<bool>>, dt: DTabs, i: nat, ps: Seq<ProjectionElem>) -> bool {
    forall|k: int| 0 <= k < ps.len() && (#[trigger] ps[k]) is Index && in_t(t, i as int, ps[k]->Index_0 as int) ==> dix(dt, i, ps[k]->Index_0 as nat)
}

pub open spec fn dcov_oix(t: Seq<Seq<bool>>, dt: DTabs, i: nat, o: Operand) -> bool {
    match o { Operand::Copy(p) => dcov_ix(t, dt, i, p.projection@), Operand::Move(p) => dcov_ix(t, dt, i, p.projection@), _ => true }
}

pub open spec fn dcov_rix(t: Seq<Seq<bool>>, dt: DTabs, i: nat, rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => dcov_ix(t, dt, i, p.projection@),
        Rvalue::CopyForDeref(p) => dcov_ix(t, dt, i, p.projection@),
        Rvalue::Discriminant(p) => dcov_ix(t, dt, i, p.projection@),
        Rvalue::Len(p) => dcov_ix(t, dt, i, p.projection@),
        Rvalue::Ref(_, _, p) => dcov_ix(t, dt, i, p.projection@),
        Rvalue::Reborrow(_, _, p) => dcov_ix(t, dt, i, p.projection@),
        Rvalue::Aggregate(_, os) => forall|k: int| 0 <= k < os@.len() ==> dcov_oix(t, dt, i, #[trigger] os@[k]),
        Rvalue::BinaryOp(_, x, y) => dcov_oix(t, dt, i, x) && dcov_oix(t, dt, i, y),
        Rvalue::CheckedBinaryOp(_, x, y) => dcov_oix(t, dt, i, x) && dcov_oix(t, dt, i, y),
        Rvalue::Cast(_, o, _) => dcov_oix(t, dt, i, o),
        Rvalue::Repeat(o, _) => dcov_oix(t, dt, i, o),
        Rvalue::UnaryOp(_, o) => dcov_oix(t, dt, i, o),
        Rvalue::Use(o, _) => dcov_oix(t, dt, i, o),
        _ => true,
    }
}

/// The deep table covers the shallow one at a value sink: an operand whose own bytes the kind tables hold secret has a
/// secret own pair.
pub open spec fn dcov_v(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, dt: DTabs, i: nat, o: Operand) -> bool {
    kown(m, tp, b, t, kt, i, o) ==> dcown(m, tp, b, dt, i, o, false)
}

pub open spec fn dcov_bin(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, dt: DTabs, i: nat, op: BinOp, x: Operand, y: Operand) -> bool {
    &&& (op is Div || op is Rem || op is Unknown) ==> dcov_v(m, tp, b, t, kt, dt, i, x) && dcov_v(m, tp, b, t, kt, dt, i, y)
    &&& (op is Shl || op is ShlUnchecked || op is Shr || op is ShrUnchecked || op is Offset) ==> dcov_v(m, tp, b, t, kt, dt, i, y)
}

pub open spec fn dcov_stmt(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, dt: DTabs, i: nat, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => dcov_ix(t, dt, i, p.projection@) && dcov_rix(t, dt, i, rv) && match rv {
            Rvalue::BinaryOp(op, x, y) => dcov_bin(m, tp, b, t, kt, dt, i, op, x, y),
            Rvalue::CheckedBinaryOp(op, x, y) => dcov_bin(m, tp, b, t, kt, dt, i, op, x, y),
            Rvalue::Cast(k, o, ty) => cast_vt(m, b, k, o, ty) ==> dcov_v(m, tp, b, t, kt, dt, i, o),
            _ => true,
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } => dcov_ix(t, dt, i, place.projection@),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => dcov_oix(t, dt, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) =>
            dcov_oix(t, dt, i, c.src) && dcov_oix(t, dt, i, c.dst) && dcov_oix(t, dt, i, c.count) && dcov_v(m, tp, b, t, kt, dt, i, c.count),
        _ => true,
    }
}

/// At a decision: a decided value whose bytes (a bool's: its bool byte) the shallow tables hold secret has a secret own
/// pair; for a switch on zero alone, a secret nullness or identity pair (the deep test asks only whether it is zero).
pub open spec fn dcov_term(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, dt: DTabs, i: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::SwitchInt { discr, targets } => dcov_oix(t, dt, i, discr)
            && (aown(m, tp, b, t, kt, at, i, discr) ==> dcown(m, tp, b, dt, i, discr, zero_only(targets))),
        TerminatorKind::Assert { cond, .. } => dcov_oix(t, dt, i, cond) && (aown(m, tp, b, t, kt, at, i, cond) ==> dcown(m, tp, b, dt, i, cond, false)),
        TerminatorKind::Call { func, args, destination, .. } =>
            dcov_oix(t, dt, i, func) && dcov_ix(t, dt, i, destination.projection@) && forall|k: int| 0 <= k < args@.len() ==> dcov_oix(t, dt, i, #[trigger] args@[k]),
        TerminatorKind::Drop { place, .. } => dcov_ix(t, dt, i, place.projection@),
        _ => true,
    }
}

/// **The deep table covers the shallow one at every sink of fn `i`.** The places it is weaker than equality of the
/// two tests are named: an index (E2), and a switch on zero alone (nullness).
pub open spec fn dcov(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, dt: DTabs, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> dcov_stmt(m, tp, b, t, kt, dt, i, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> dcov_term(m, tp, b, t, kt, at, dt, i, #[trigger] b.blocks@[bb].terminator.kind)
}

proof fn lemma_dcov_ix(t: Seq<Seq<bool>>, dt: DTabs, i: nat, ps: Seq<ProjectionElem>)
    requires didx_ok(dt, i, ps), dcov_ix(t, dt, i, ps),
    ensures idx_ok(t, i, ps),
{
}

proof fn lemma_dcov_oix(t: Seq<Seq<bool>>, dt: DTabs, i: nat, o: Operand)
    requires dop_iok(dt, i, o), dcov_oix(t, dt, i, o),
    ensures op_iok(t, i, o),
{
}

proof fn lemma_dcov_rix(t: Seq<Seq<bool>>, dt: DTabs, i: nat, rv: Rvalue)
    requires drv_iok(dt, i, rv), dcov_rix(t, dt, i, rv),
    ensures rv_iok(t, i, rv),
{
    match rv {
        Rvalue::Aggregate(_, os) => {
            assert forall|k: int| 0 <= k < os@.len() implies op_iok(t, i, #[trigger] os@[k]) by { lemma_dcov_oix(t, dt, i, os@[k]); }
        },
        Rvalue::BinaryOp(_, x, y) => { lemma_dcov_oix(t, dt, i, x); lemma_dcov_oix(t, dt, i, y); },
        Rvalue::CheckedBinaryOp(_, x, y) => { lemma_dcov_oix(t, dt, i, x); lemma_dcov_oix(t, dt, i, y); },
        Rvalue::Cast(_, o, _) => lemma_dcov_oix(t, dt, i, o),
        Rvalue::Repeat(o, _) => lemma_dcov_oix(t, dt, i, o),
        Rvalue::UnaryOp(_, o) => lemma_dcov_oix(t, dt, i, o),
        Rvalue::Use(o, _) => lemma_dcov_oix(t, dt, i, o),
        _ => {},
    }
}

proof fn lemma_dcov_stmt(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, dt: DTabs, i: nat, s: Statement)
    requires dstmt_flow_ok(m, tp, b, dt, i, s), dcov_stmt(m, tp, b, t, kt, dt, i, s),
    ensures kstmt_flow_ok(m, tp, b, t, kt, i, s),
{
    match s.kind {
        StatementKind::Assign(p, rv) => { lemma_dcov_ix(t, dt, i, p.projection@); lemma_dcov_rix(t, dt, i, rv); },
        StatementKind::SetDiscriminant { place, variant_index: _ } => lemma_dcov_ix(t, dt, i, place.projection@),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(o)) => lemma_dcov_oix(t, dt, i, o),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => {
            lemma_dcov_oix(t, dt, i, c.src); lemma_dcov_oix(t, dt, i, c.dst); lemma_dcov_oix(t, dt, i, c.count);
        },
        _ => {},
    }
}

proof fn lemma_dcov_term(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, dt: DTabs, i: nat, tk: TerminatorKind)
    requires dterm_flow_ok(m, tp, b, dt, i, tk), dcov_term(m, tp, b, t, kt, at, dt, i, tk),
    ensures kterm_flow_ok(m, tp, b, t, kt, at, i, tk),
{
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => {
            lemma_dcov_oix(t, dt, i, func); lemma_dcov_ix(t, dt, i, destination.projection@);
            assert forall|k: int| 0 <= k < args@.len() implies op_iok(t, i, #[trigger] args@[k]) by { lemma_dcov_oix(t, dt, i, args@[k]); }
        },
        TerminatorKind::Drop { place, .. } => lemma_dcov_ix(t, dt, i, place.projection@),
        _ => {},
    }
}

/// **Where the deep table covers the shallow one, the deep flow test implies the shallow one** (CTP9-R7, condition 1):
/// the deep test checks every sink the shallow one checks, on the same operands, with no sink of its own left out. So a
/// fn the deep test passes and the shallow one fails is one where some secret the shallow tables hold has no deep pair:
/// a path the typed paths separate, a provenance rule (identity, nullness, per-site substitution, the write effect), or
/// one of the two named exceptions `dcov` states.
pub proof fn lemma_dflow_kflow(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, dt: DTabs, i: nat, b: Body)
    requires dflow_ok(m, tp, dt, i, b), dcov(m, tp, t, kt, at, dt, i, b),
    ensures kflow_ok(m, tp, t, kt, at, i, b),
{
    assert forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        implies kstmt_flow_ok(m, tp, b, t, kt, i, #[trigger] b.blocks@[bb].statements@[k]) by {
        lemma_dcov_stmt(m, tp, b, t, kt, dt, i, b.blocks@[bb].statements@[k]);
    }
    assert forall|bb: int| 0 <= bb < b.blocks@.len() implies kterm_flow_ok(m, tp, b, t, kt, at, i, #[trigger] b.blocks@[bb].terminator.kind) by {
        lemma_dcov_term(m, tp, b, t, kt, at, dt, i, b.blocks@[bb].terminator.kind);
    }
}

// ------------------------------------------------------------------ the extended claim

/// `taint::allowed`, with a fn with a body also allowed when its flows are clean on the deep table.
pub open spec fn allowed_d(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>,
    dt: DTabs, i: nat) -> bool
{
    allowed(m, pol, tp, rt, t, kt, at, i) || (!root_path(pol, fn_path(m, i)) && match inst_body(m, i) { Some(b) => dflow_ok(m, tp, dt, i, b), None => false })
}

pub open spec fn verdict_d(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>,
    g: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, dt: DTabs) -> bool
{
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] reached(t, h, i) ==> allowed_d(m, pol, tp, rt, t, kt, at, dt, i)
    &&& forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) ==> sites_ok(m, pol, tp, t, o, g, i, inst_body(m, i)->Some_0)
        && crate::taint_heap::hsites_ok(m, tp, t, kt, i, inst_body(m, i)->Some_0)
}

pub ghost struct TWitD {
    pub w: TWit,
    pub ds: Seq<DTabs>,
}

pub open spec fn taint_wit_d(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool, x: TWitD) -> bool {
    let w = x.w;
    let (ms, pol, tp, rt, ts, os, hs, gs, ks, ats) = (w.ms, w.pol, w.tp, w.rt, w.ts, w.os, w.hs, w.gs, w.ks, w.ats);
    &&& dumps_are(dumps, ms) && policy_of(manifests, pol) && tpol_of(tfile, tp)
    &&& forall|r: int| 0 <= r < rt.len() ==> root_entry(ms, pol, #[trigger] rt[r])
    &&& ts.len() == ms.len() && os.len() == ms.len() && hs.len() == ms.len() && gs.len() == ms.len() && ks.len() == ms.len() && ats.len() == ms.len()
        && x.ds.len() == ms.len()
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] t_closed(ms[y], pol, tp, ts[y], os[y], hs[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] crate::taint_org::g_closed(ms[y], tp, gs[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] k_closed(ms[y], pol, tp, ts[y], os[y], ks[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] crate::taint_acc::a_closed(ms[y], pol, tp, ts[y], os[y], ks[y], ats[y])
    &&& forall|y: int| 0 <= y < ms.len() ==> #[trigger] d_closed(ms[y], pol, tp, os[y], x.ds[y])
    &&& ok ==> sources_found(ms, tp) && forall|y: int| 0 <= y < ms.len()
        ==> #[trigger] verdict_d(ms[y], pol, tp, rt, ts[y], os[y], hs[y], gs[y], ks[y], ats[y], x.ds[y])
}

/// **What the extended check claims**: `taint_sound`'s statement, with closed deep tables per dump and a reached fn also
/// allowed when its flows are clean on them.
pub open spec fn taint_sound_d(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool) -> bool {
    exists|x: TWitD| #[trigger] taint_wit_d(dumps, tfile, manifests, ok, x)
}

// ------------------------------------------------------------------ consistency

/// The instance a block's call or drop runs in the full table: its target fn's own.
pub open spec fn dtop_cs(m: MirCrate, b: Body, bb: int) -> nat {
    match b.blocks@[bb].terminator.kind {
        TerminatorKind::Call { func, args, .. } => match call_target(m, func, args@.len()) { Some(j) => j, None => 0 },
        TerminatorKind::Drop { place, .. } => match drop_target(m, b, place) { Some(Some(g)) => g, _ => 0 },
        _ => 0,
    }
}

/// The full table: one instance per fn (its index), every fact and every pair at every node, and every fn writes.
pub open spec fn dtop(m: MirCrate) -> DTabs {
    DTabs {
        ins: Seq::new(m.insts@.len(), |i: int| match inst_body(m, i as nat) {
            Some(b) => DInst { j: i as nat, ctx: Seq::new(b.arg_count as nat, |l: int| ISet::full()), f: Seq::new(b.locals@.len(), |l: int| ISet::full()),
                cs: Seq::new(b.blocks@.len(), |bb: int| dtop_cs(m, b, bb)) },
            None => DInst { j: i as nat, ctx: seq![], f: seq![], cs: seq![] },
        }),
        c: Seq::new(m.insts@.len(), |i: int| Seq::new(match inst_body(m, i as nat) { Some(b) => b.locals@.len(), None => 0nat }, |l: int| ISet::full())),
        wr: Seq::new(m.insts@.len(), |i: int| true),
        wu: Seq::new(m.insts@.len(), |i: int| true),
    }
}

/// Every node of a full instance holds every fact.
pub proof fn lemma_full_has(f: Seq<ISet<DF>>)
    requires forall|l: int| 0 <= l < f.len() ==> #[trigger] f[l] == ISet::<DF>::full(),
    ensures forall|l: nat, g: DF| #[trigger] dhas(f, l, g),
{
    assert forall|l: nat, g: DF| #[trigger] dhas(f, l, g) by {
        if l < f.len() && dsk(g.k) { assert(g.p.take(g.p.len() as int) == g.p); assert(f[l as int].contains(DF { p: g.p.take(g.p.len() as int), k: g.k, l: g.l })); }
    }
}

/// The full table's instances hold every fact and every context pair, and its concrete table every pair.
pub proof fn lemma_dtop_has(m: MirCrate)
    ensures
        forall|x: int, l: nat, g: DF| 0 <= x < dtop(m).ins.len() ==> #[trigger] dhas(dtop(m).ins[x].f, l, g),
        forall|x: int, k: int, y: (Seq<DStep>, DK)| 0 <= x < dtop(m).ins.len() && 0 <= k < dtop(m).ins[x].ctx.len() ==> #[trigger] cheld(dtop(m).ins[x].ctx[k], y),
        forall|i: nat, l: nat, x: (Seq<DStep>, DK)| #[trigger] chas(dtop(m).c, i, l, x),
{
    assert forall|x: int, l: nat, g: DF| 0 <= x < dtop(m).ins.len() implies #[trigger] dhas(dtop(m).ins[x].f, l, g) by {
        lemma_full_has(dtop(m).ins[x].f);
    }
    assert forall|x: int, k: int, y: (Seq<DStep>, DK)| 0 <= x < dtop(m).ins.len() && 0 <= k < dtop(m).ins[x].ctx.len()
        implies #[trigger] cheld(dtop(m).ins[x].ctx[k], y) by {
        assert(y.0.take(y.0.len() as int) == y.0);
        assert(dtop(m).ins[x].ctx[k].contains((y.0.take(y.0.len() as int), y.1)));
    }
}

/// Every write into a full instance holds.
pub proof fn lemma_dwr_top(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>)
    requires forall|l: nat, g: DF| #[trigger] dhas(f, l, g),
    ensures forall|i: nat, z: nat, r: Seq<DStep>, pn: bool, ls: ISet<DL>, v: ISet<DF>| #[trigger] dwr(m, tp, f, i, z, r, pn, ls, v),
{
}

/// **A closed deep table always exists** (the rules ask only for facts, pairs and write bits to be present).
pub proof fn lemma_d_top(m: MirCrate, pol: Policy, tp: TPol, o: Seq<bool>)
    ensures d_closed(m, pol, tp, o, dtop(m)),
{
    let dt = dtop(m);
    lemma_dtop_has(m);
    assert(dshape(m, dt));
    assert(w_closed(m, dt));
    assert forall|i: nat| i < m.insts@.len() && #[trigger] analysed(m, pol, i) implies exists|x: int| 0 <= x < dt.ins.len() && #[trigger] dt.ins[x].j == i by {
        assert(dt.ins[i as int].j == i);
    }
    assert forall|x: int| 0 <= x < dt.ins.len() && #[trigger] analysed(m, pol, dt.ins[x].j)
        implies d_inst(m, pol, tp, dt, o, x as nat, dt.ins[x].j, inst_body(m, dt.ins[x].j)->Some_0) by {
        let i = dt.ins[x].j;
        let b = inst_body(m, i)->Some_0;
        let f = dt.ins[x].f;
        assert(i == x);
        assert forall|l: nat, g: DF| #[trigger] dhas(f, l, g) by {}
        lemma_dwr_top(m, tp, f);
        assert forall|z: nat| z < b.locals@.len() implies #[trigger] dback(m, tp, f, i, z) by {}
        assert forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
            implies d_stmt(m, tp, b, f, i, #[trigger] b.blocks@[bb].statements@[k]) by {
            match b.blocks@[bb].statements@[k].kind {
                StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => {
                    match x.dst { Operand::Copy(q) => {}, Operand::Move(q) => {}, _ => {} }
                },
                _ => {},
            }
        }
        assert forall|bb: int| 0 <= bb < b.blocks@.len() implies d_term(m, pol, tp, b, dt, f, o, i, dt.ins[x].cs[bb], #[trigger] b.blocks@[bb].terminator.kind) by {
            assert(dt.ins[x].cs[bb] == dtop_cs(m, b, bb));
            match b.blocks@[bb].terminator.kind {
                TerminatorKind::Call { func, args, destination, target, unwind } => lemma_dcall_top(m, pol, tp, b, o, i, dt.ins[x].cs[bb], func, args@, destination, target, unwind),
                _ => {},
            }
        }
    }
}

proof fn lemma_dcall_top(m: MirCrate, pol: Policy, tp: TPol, b: Body, o: Seq<bool>, i: nat, y: nat, func: Operand, args: Seq<Operand>, dest: Place,
    target: Option<BasicBlockIdx>, unwind: Json)
    requires
        i < m.insts@.len() && inst_body(m, i) == Some(b),
        call_target(m, func, args.len()) matches Some(j) ==> y == j,
    ensures d_call(m, pol, tp, b, dtop(m), dtop(m).ins[i as int].f, o, i, y, func, args, dest, target, unwind),
{
    let dt = dtop(m);
    let f = dt.ins[i as int].f;
    lemma_dtop_has(m);
    lemma_dwr_top(m, tp, f);
    let en = denter(m, tp, b, f, o, i, func, args);
    assert(dpollute(m, tp, b, f, i, args, en)) by {
        assert forall|k: int| 0 <= k < args.len() implies match #[trigger] args[k] {
            Operand::Copy(q) => dwrite(m, tp, b, f, i, q, dalls(seq![], en)),
            Operand::Move(q) => dwrite(m, tp, b, f, i, q, dalls(seq![], en)),
            _ => true,
        } by { match args[k] { Operand::Copy(q) => {}, Operand::Move(q) => {}, _ => {} } }
    }
    match call_target(m, func, args.len()) {
        Some(j) => {
            if analysed(m, pol, j) { assert(dctx_ok(m, tp, b, dt, f, i, j, y, args)); }
            if follows(m, pol, tp, j) {
                assert forall|k: int| 0 <= k < args.len() implies match #[trigger] args[k] {
                    Operand::Copy(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, dt.ins[y as int].f, dback_set(dt.ins[y as int].f, (k + 1) as nat))),
                    Operand::Move(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, dt.ins[y as int].f, dback_set(dt.ins[y as int].f, (k + 1) as nat))),
                    _ => true,
                } by { match args[k] { Operand::Copy(q) => {}, Operand::Move(q) => {}, _ => {} } }
            } else if !root_fn(m, pol, j) && hmod(m, j) is Some {
                match hmod(m, j)->Some_0 {
                    crate::sem_heap::HeapFn::WriteBytes => {
                        if args.len() >= 2 { match args[0] { Operand::Copy(q) => {}, Operand::Move(q) => {}, _ => {} } }
                    },
                    _ => {},
                }
            }
        },
        None => {},
    }
}

/// **The extension is conservative**: what the shipped check claims implies the extended claim.
pub proof fn lemma_sound_d(dumps: Seq<Seq<u8>>, tfile: Seq<u8>, manifests: Seq<Seq<u8>>, ok: bool)
    requires taint_sound(dumps, tfile, manifests, ok),
    ensures taint_sound_d(dumps, tfile, manifests, ok),
{
    let w = choose|w: TWit| #[trigger] taint_wit(dumps, tfile, manifests, ok, w);
    let ds = Seq::new(w.ms.len(), |y: int| dtop(w.ms[y]));
    let x = TWitD { w, ds };
    assert forall|y: int| 0 <= y < w.ms.len() implies #[trigger] d_closed(w.ms[y], w.pol, w.tp, w.os[y], x.ds[y]) by {
        lemma_d_top(w.ms[y], w.pol, w.tp, w.os[y]);
    }
    if ok {
        assert forall|y: int| 0 <= y < w.ms.len() implies #[trigger] verdict_d(w.ms[y], w.pol, w.tp, w.rt, w.ts[y], w.os[y], w.hs[y], w.gs[y], w.ks[y], w.ats[y], x.ds[y]) by {
            assert(verdict(w.ms[y], w.pol, w.tp, w.rt, w.ts[y], w.os[y], w.hs[y], w.gs[y], w.ks[y], w.ats[y]));
        }
    }
    assert(taint_wit_d(dumps, tfile, manifests, ok, x));
}

} // verus!
