//! The seed of a root (docs/design/ct-asm.md §7): how `seed::seed_of` assigns the psABI words to the arguments, what a
//! parameter's MIR type contributes (`PKind`), the shape facts a seed has (`seed_wf`, which `seed_wit` needs to build an
//! entry state) and the secrecy lemma (`lemma_seed_secret`). Everything here is sequences, so a witness can run it on
//! concrete inputs without building a dump.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::seed::{abi_of, seed_of, ArgAbi, ArgView, FnAbi, Loc, Seed, ViewLen};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{LayoutRow, MirCrate, RigidTy};
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::declared;
#[cfg(verus_keep_ghost)]
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{find, inst_body, rigid};
use vstd::prelude::*;

verus! {

/// What a parameter's MIR type means to the seed: a scalar-like value (any non-reference type), a reference to a sized
/// type of `size` bytes, or a reference to a slice of `elem_size`-byte elements or a `str` (`elem_size` 1): a pointer
/// and an element count word.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum PKind { Plain, RefSized { size: u64, mutable: bool }, RefElems { elem_size: u64, mutable: bool } }

/// The k-th word of the psABI argument sequence: `rdi, rsi, rdx, rcx, r8, r9`, then `[rsp+8], [rsp+16], ..`.
pub open spec fn loc_n(n: nat) -> Loc {
    if n < 6 {
        Loc::Reg(if n == 0 { Gpr::Rdi } else if n == 1 { Gpr::Rsi } else if n == 2 { Gpr::Rdx } else if n == 3 { Gpr::Rcx } else if n == 4 { Gpr::R8 } else { Gpr::R9 })
    } else {
        Loc::Stack((8 * (n - 5)) as u64)
    }
}

/// `l` is one of words `lo..hi`.
pub open spec fn in_r(l: Loc, lo: nat, hi: nat) -> bool { exists|p: nat| lo <= p < hi && #[trigger] loc_n(p) == l }

/// The words an argument takes.
pub open spec fn words(a: ArgAbi) -> nat {
    match a { ArgAbi::Ignore => 0, ArgAbi::Direct { .. } => 1, ArgAbi::Pair { .. } => 2, ArgAbi::Indirect { .. } => 1, ArgAbi::Cast { .. } => 0 }
}

/// The words the return takes: the sret pointer, first.
pub open spec fn ret_words(r: ArgAbi) -> nat { if r is Indirect { 1 } else { 0 } }

/// The first word of argument `kk`, counting from word `n` at argument `k`.
pub open spec fn wabs(args: Seq<ArgAbi>, n: nat, k: nat, kk: nat) -> nat
    decreases kk - k,
{
    if kk <= k || k >= args.len() { n } else { wabs(args, n + words(args[k as int]), k + 1, kk) }
}

pub open spec fn two40() -> u64 { 0x100_0000_0000 }

/// One argument's contribution at word `n`: its public scalars and its view. `sec` is the declared label.
pub open spec fn step(a: ArgAbi, kd: PKind, sec: bool, n: nat) -> Option<(Seq<(Loc, u8)>, Seq<ArgView>)> {
    match a {
        ArgAbi::Ignore => Some((seq![], seq![])),
        ArgAbi::Direct { size } => match kd {
            PKind::Plain => if size <= 8 {
                Some(if sec { (seq![], seq![]) } else { (seq![(loc_n(n), size as u8)], seq![]) })
            } else { None },
            PKind::RefSized { size: sz, mutable } => if size == 8 && sz < two40() {
                Some((seq![], seq![ArgView { ptr: loc_n(n), len: ViewLen::Fixed(sz), secret: sec, writable: mutable }]))
            } else { None },
            PKind::RefElems { .. } => None,
        },
        ArgAbi::Pair { a: x, b: y } => match kd {
            PKind::Plain => if x <= 8 && y <= 8 {
                Some(if sec { (seq![], seq![]) } else { (seq![(loc_n(n), x as u8), (loc_n(n + 1), y as u8)], seq![]) })
            } else { None },
            PKind::RefElems { elem_size: z, mutable } => if x == 8 && y == 8 && 1 <= z && z < two40() {
                Some((seq![], seq![ArgView { ptr: loc_n(n), len: ViewLen::At(loc_n(n + 1), z), secret: sec, writable: mutable }]))
            } else { None },
            PKind::RefSized { .. } => None,
        },
        ArgAbi::Indirect { size } => match kd {
            PKind::Plain => if size < two40() {
                Some((seq![], seq![ArgView { ptr: loc_n(n), len: ViewLen::Fixed(size), secret: sec, writable: true }]))
            } else { None },
            _ => None,
        },
        // a return mode only: an argument in it is outside §7
        ArgAbi::Cast { .. } => None,
    }
}

/// Arguments `k..` from word `n`: the public scalars, the views and the end word.
pub open spec fn go(args: Seq<ArgAbi>, kinds: Seq<PKind>, d: Seq<bool>, k: nat, n: nat) -> Option<(Seq<(Loc, u8)>, Seq<ArgView>, nat)>
    decreases args.len() - k,
{
    if k >= args.len() || k >= kinds.len() || k >= d.len() {
        Some((seq![], seq![], n))
    } else {
        match step(args[k as int], kinds[k as int], d[k as int], n) {
            None => None,
            Some((p, v)) => match go(args, kinds, d, k + 1, n + words(args[k as int])) {
                None => None,
                Some((p2, v2, e)) => Some((p + p2, v + v2, e)),
            },
        }
    }
}

/// §7 on sequences: the public scalars, the views (the sret view first) and the number of stack slots. `None` when the
/// lengths differ or any argument is outside the modes `step` takes.
pub open spec fn seed_core(args: Seq<ArgAbi>, ret: ArgAbi, kinds: Seq<PKind>, d: Seq<bool>) -> Option<(Seq<(Loc, u8)>, Seq<ArgView>, nat)> {
    if args.len() != kinds.len() || args.len() != d.len() || args.len() >= 0x1_0000 {
        None
    } else {
        let sret: Seq<ArgView> = match ret {
            ArgAbi::Indirect { size } => seq![ArgView { ptr: loc_n(0), len: ViewLen::Fixed(size), secret: true, writable: true }],
            _ => seq![],
        };
        if ret is Indirect && !(ret->Indirect_size < two40()) {
            None
        } else {
            match go(args, kinds, d, 0, ret_words(ret)) {
                None => None,
                Some((p, v, e)) => Some((p, sret + v, if e > 6 { (e - 6) as nat } else { 0 })),
            }
        }
    }
}

// ---- from the dump ----

/// The byte size of type `t`'s layout, if the dump has it.
pub open spec fn layout_size(m: MirCrate, t: ctmir::mir::Ty) -> Option<u64> {
    match find(m.layouts@, |r: LayoutRow| r.ty == t) {
        Some(k) => {
            let nb = m.layouts@[k as int].shape.size.num_bits;
            if nb % 8 == 0 && nb / 8 < 0x100_0000_0000 { Some((nb / 8) as u64) } else { None }
        },
        None => None,
    }
}

/// A parameter type's `PKind`: `None` for a reference to `dyn`, to an unsized or layout-less type, or an unknown
/// mutability.
pub open spec fn param_kind(m: MirCrate, t: ctmir::mir::Ty) -> Option<PKind> {
    match rigid(m, t) {
        Some(RigidTy::Ref(_, q, mu)) => {
            let mutable = mu is Mut;
            if mu is Unknown { None } else {
                match rigid(m, q) {
                    Some(RigidTy::Slice(e)) => match layout_size(m, e) {
                        Some(z) => if z >= 1 { Some(PKind::RefElems { elem_size: z, mutable }) } else { None },
                        None => None,
                    },
                    Some(RigidTy::Str) => Some(PKind::RefElems { elem_size: 1, mutable }),
                    Some(RigidTy::Dynamic(_, _)) => None,
                    _ => match layout_size(m, q) { Some(sz) => Some(PKind::RefSized { size: sz, mutable }), None => None },
                }
            }
        },
        _ => Some(PKind::Plain),
    }
}

/// The `PKind` of each of the root's parameters (the body's locals `1..=arg_count`).
pub open spec fn kinds_of(m: MirCrate, i: nat) -> Option<Seq<PKind>> {
    match inst_body(m, i) {
        Some(b) => if b.locals@.len() > b.arg_count
            && forall|j: int| 0 <= j < b.arg_count ==> #[trigger] param_kind(m, b.locals@[j + 1].ty) is Some {
            Some(Seq::new(b.arg_count as nat, |j: int| param_kind(m, b.locals@[j + 1].ty)->Some_0))
        } else { None },
        None => None,
    }
}

/// `seed_core` over the root's declared labels and parameter kinds.
pub open spec fn seed_spec(m: MirCrate, pol: Policy, i: nat, abi: FnAbi) -> Option<(Seq<(Loc, u8)>, Seq<ArgView>, nat)> {
    match (declared(m, pol, i), kinds_of(m, i)) {
        (Some(Some(d)), Some(ks)) => seed_core(abi.args@, abi.ret, ks, d),
        _ => None,
    }
}

/// The argument words instance `i` of `m` takes in the psABI registers, capped at 6: its dumped FnAbi's (rustc's
/// answer, `abi_of`); 6 if the dump has none in §7's pass modes.
pub open spec fn inst_n(m: MirCrate, i: nat) -> nat {
    match abi_of(m, i) {
        Some(f) => { let w = wabs(f.args@, ret_words(f.ret), 0, f.args@.len()); if w > 6 { 6 } else { w } },
        None => 6,
    }
}

/// `rows` has one row per instance of `m`: its mangled name (empty if none) and `inst_n`.
pub open spec fn term_rows(m: MirCrate, rows: Seq<(Vec<u8>, u64)>) -> bool {
    &&& rows.len() == m.insts@.len()
    &&& forall|j: int| 0 <= j < rows.len() ==> (#[trigger] rows[j]).1 as nat == inst_n(m, j as nat)
        && rows[j].0@ == match m.insts@[j].mangled { Some(x) => x@, None => Seq::<u8>::empty() }
}

/// `s` is the seed `seed_spec` gives, with `m`'s terminal-arity rows.
pub open spec fn seed_is(m: MirCrate, pol: Policy, i: nat, abi: FnAbi, s: Seed) -> bool {
    match seed_spec(m, pol, i, abi) {
        Some((p, v, sa)) => s.pub_bytes@ == p && s.views@ == v && s.stack_args as nat == sa && term_rows(m, s.term_ar@),
        None => false,
    }
}

// ---- the invariant of the views

pub proof fn lemma_loc_n_inj(p: nat, q: nat)
    requires loc_n(p) == loc_n(q), p < 0x1000_0000, q < 0x1000_0000,
    ensures p == q,
{
    if p < 6 && q < 6 {
        assert(p == 0 || p == 1 || p == 2 || p == 3 || p == 4 || p == 5);
        assert(q == 0 || q == 1 || q == 2 || q == 3 || q == 4 || q == 5);
    }
}

/// The words `lo..mid` and `mid..hi` have no location in common.
pub proof fn lemma_in_r_disjoint(l1: Loc, l2: Loc, lo: nat, mid: nat, hi: nat)
    requires in_r(l1, lo, mid), in_r(l2, mid, hi), hi <= 0x1000_0000,
    ensures l1 != l2,
{
    let p = choose|p: nat| lo <= p < mid && loc_n(p) == l1;
    let q = choose|q: nat| mid <= q < hi && loc_n(q) == l2;
    if l1 == l2 { lemma_loc_n_inj(p, q); }
}

pub proof fn lemma_in_r_widen(l: Loc, lo: nat, hi: nat, lo2: nat, hi2: nat)
    requires in_r(l, lo, hi), lo2 <= lo, hi <= hi2,
    ensures in_r(l, lo2, hi2),
{
    let p = choose|p: nat| lo <= p < hi && loc_n(p) == l;
    assert(lo2 <= p < hi2 && loc_n(p) == l);
}

/// Every view sits in words `lo..hi`, a fixed length is under 2^40, no two views share a pointer, and no length word is
/// a pointer.
pub open spec fn inv_v(vs: Seq<ArgView>, lo: nat, hi: nat) -> bool {
    &&& forall|k: int| 0 <= k < vs.len() ==> {
        &&& in_r(#[trigger] vs[k].ptr, lo, hi)
        &&& match vs[k].len { ViewLen::Fixed(n) => n < two40(), ViewLen::At(l, z) => in_r(l, lo, hi) && 1 <= z < two40() }
    }
    &&& forall|j: int, k: int| 0 <= j < vs.len() && 0 <= k < vs.len() && j != k ==> #[trigger] vs[j].ptr != #[trigger] vs[k].ptr
    &&& forall|j: int, k: int| #![trigger vs[j].ptr, vs[k].len]
        0 <= j < vs.len() && 0 <= k < vs.len() && vs[k].len is At ==> vs[k].len->At_0 != vs[j].ptr
}

pub proof fn lemma_inv_v_cat(a: Seq<ArgView>, b: Seq<ArgView>, lo: nat, mid: nat, hi: nat)
    requires inv_v(a, lo, mid), inv_v(b, mid, hi), lo <= mid <= hi, hi <= 0x1000_0000,
    ensures inv_v(a + b, lo, hi),
{
    let c = a + b;
    assert forall|k: int| 0 <= k < c.len() implies {
        &&& in_r(#[trigger] c[k].ptr, lo, hi)
        &&& match c[k].len { ViewLen::Fixed(n) => n < two40(), ViewLen::At(l, z) => in_r(l, lo, hi) && 1 <= z < two40() }
    } by {
        if k < a.len() {
            assert(c[k] == a[k]);
            lemma_in_r_widen(a[k].ptr, lo, mid, lo, hi);
            if let ViewLen::At(l, _) = a[k].len { lemma_in_r_widen(l, lo, mid, lo, hi); }
        } else {
            let k2 = k - a.len();
            assert(c[k] == b[k2]);
            lemma_in_r_widen(b[k2].ptr, mid, hi, lo, hi);
            if let ViewLen::At(l, _) = b[k2].len { lemma_in_r_widen(l, mid, hi, lo, hi); }
        }
    }
    assert forall|j: int, k: int| 0 <= j < c.len() && 0 <= k < c.len() && j != k implies #[trigger] c[j].ptr != #[trigger] c[k].ptr by {
        if j < a.len() && k < a.len() { assert(c[j] == a[j] && c[k] == a[k]); }
        else if j >= a.len() && k >= a.len() { assert(c[j] == b[j - a.len()] && c[k] == b[k - a.len()]); }
        else if j < a.len() {
            assert(c[j] == a[j] && c[k] == b[k - a.len()]);
            lemma_in_r_disjoint(a[j].ptr, b[k - a.len()].ptr, lo, mid, hi);
        } else {
            assert(c[k] == a[k] && c[j] == b[j - a.len()]);
            lemma_in_r_disjoint(a[k].ptr, b[j - a.len()].ptr, lo, mid, hi);
        }
    }
    assert forall|j: int, k: int| #![trigger c[j].ptr, c[k].len]
        0 <= j < c.len() && 0 <= k < c.len() && c[k].len is At implies c[k].len->At_0 != c[j].ptr by {
        if j < a.len() && k < a.len() { assert(c[j] == a[j] && c[k] == a[k]); }
        else if j >= a.len() && k >= a.len() { assert(c[j] == b[j - a.len()] && c[k] == b[k - a.len()]); }
        else if j < a.len() {
            assert(c[j] == a[j] && c[k] == b[k - a.len()]);
            let k2 = k - a.len();
            assert(in_r(b[k2].len->At_0, mid, hi)) by { assert(in_r(b[k2].ptr, mid, hi)); }
            lemma_in_r_disjoint(a[j].ptr, b[k2].len->At_0, lo, mid, hi);
        } else {
            assert(c[k] == a[k] && c[j] == b[j - a.len()]);
            assert(in_r(a[k].len->At_0, lo, mid)) by { assert(in_r(a[k].ptr, lo, mid)); }
            lemma_in_r_disjoint(a[k].len->At_0, b[j - a.len()].ptr, lo, mid, hi);
        }
    }
}

pub proof fn lemma_step(a: ArgAbi, kd: PKind, sec: bool, n: nat)
    requires step(a, kd, sec, n) is Some, n + 2 <= 0x1000_0000,
    ensures ({
        let (p, v) = step(a, kd, sec, n)->Some_0;
        &&& inv_v(v, n, n + words(a))
        &&& forall|x: int| 0 <= x < p.len() ==> in_r(#[trigger] p[x].0, n, n + words(a))
        &&& v.len() <= 1
        &&& sec ==> p.len() == 0 && forall|x: int| 0 <= x < v.len() ==> #[trigger] v[x].secret
    }),
{
    let (p, v) = step(a, kd, sec, n)->Some_0;
    assert(loc_n(n) == loc_n(n));
    if v.len() == 1 {
        assert(in_r(v[0].ptr, n, n + words(a))) by { assert(loc_n(n) == v[0].ptr); }
        if let ViewLen::At(l, _) = v[0].len {
            assert(in_r(l, n, n + words(a))) by { assert(loc_n(n + 1) == l); }
            assert(l != v[0].ptr) by { if l == v[0].ptr { lemma_loc_n_inj(n + 1, n); } }
        }
    }
    if p.len() >= 1 { assert(in_r(p[0].0, n, n + words(a))) by { assert(loc_n(n) == p[0].0); } }
    if p.len() == 2 { assert(in_r(p[1].0, n, n + words(a))) by { assert(loc_n(n + 1) == p[1].0); } }
}

pub proof fn lemma_wabs_ge(args: Seq<ArgAbi>, n: nat, k: nat, kk: nat)
    ensures wabs(args, n, k, kk) >= n,
    decreases kk - k,
{
    if !(kk <= k || k >= args.len()) { lemma_wabs_ge(args, n + words(args[k as int]), k + 1, kk); }
}

/// What `go` gives: the views' invariant over `n..e`, the end word, the sizes, the scalars' words, and, for every
/// argument declared secret, that no scalar sits at its words and its view is secret.
pub proof fn lemma_go(args: Seq<ArgAbi>, kinds: Seq<PKind>, d: Seq<bool>, k: nat, n: nat)
    requires args.len() == kinds.len(), args.len() == d.len(), k <= args.len(), go(args, kinds, d, k, n) is Some,
        n + 2 * (args.len() - k) <= 0x1000_0000,
    ensures ({
        let (p, v, e) = go(args, kinds, d, k, n)->Some_0;
        &&& inv_v(v, n, e)
        &&& n <= e && e == wabs(args, n, k, args.len())
        &&& e <= n + 2 * (args.len() - k)
        &&& v.len() <= args.len() - k
        &&& forall|x: int| 0 <= x < p.len() ==> in_r(#[trigger] p[x].0, n, e)
        &&& forall|kk: nat| #![trigger args[kk as int]] k <= kk < args.len() && d[kk as int] ==> {
            let s = wabs(args, n, k, kk);
            &&& forall|x: int, q: nat| #![trigger p[x].0, loc_n(q)] 0 <= x < p.len() && s <= q < s + words(args[kk as int]) ==> p[x].0 != loc_n(q)
            &&& forall|x: int| 0 <= x < v.len() && v[x].ptr == loc_n(s) && words(args[kk as int]) > 0 ==> #[trigger] v[x].secret
        }
    }),
    decreases args.len() - k,
{
    if k >= args.len() {
        assert(wabs(args, n, k, args.len()) == n);
    } else {
        let w = words(args[k as int]);
        let (p1, v1) = step(args[k as int], kinds[k as int], d[k as int], n)->Some_0;
        let (p2, v2, e) = go(args, kinds, d, k + 1, n + w)->Some_0;
        lemma_step(args[k as int], kinds[k as int], d[k as int], n);
        lemma_go(args, kinds, d, k + 1, n + w);
        lemma_inv_v_cat(v1, v2, n, n + w, e);
        assert(wabs(args, n, k, args.len()) == wabs(args, n + w, k + 1, args.len()));
        let p = p1 + p2;
        let v = v1 + v2;
        assert forall|x: int| 0 <= x < p.len() implies in_r(#[trigger] p[x].0, n, e) by {
            if x < p1.len() { lemma_in_r_widen(p1[x].0, n, n + w, n, e); }
            else { lemma_in_r_widen(p2[x - p1.len()].0, n + w, e, n, e); }
        }
        assert forall|kk: nat| #![trigger args[kk as int]] k <= kk < args.len() && d[kk as int] implies {
            let s = wabs(args, n, k, kk);
            &&& forall|x: int, q: nat| #![trigger p[x].0, loc_n(q)] 0 <= x < p.len() && s <= q < s + words(args[kk as int]) ==> p[x].0 != loc_n(q)
            &&& forall|x: int| 0 <= x < v.len() && v[x].ptr == loc_n(s) && words(args[kk as int]) > 0 ==> #[trigger] v[x].secret
        } by {
            let s = wabs(args, n, k, kk);
            if kk == k {
                assert(s == n);
                assert forall|x: int, q: nat| #![trigger p[x].0, loc_n(q)] 0 <= x < p.len() && s <= q < s + words(args[kk as int]) implies p[x].0 != loc_n(q) by {
                    if x >= p1.len() {
                        let l = p2[x - p1.len()].0;
                        assert(in_r(l, n + w, e));
                        assert(in_r(loc_n(q), n, n + w));
                        lemma_in_r_disjoint(loc_n(q), l, n, n + w, e);
                        assert(p[x] == p2[x - p1.len()]);
                    }
                }
                assert forall|x: int| 0 <= x < v.len() && v[x].ptr == loc_n(s) && words(args[kk as int]) > 0 implies #[trigger] v[x].secret by {
                    if x >= v1.len() {
                        assert(in_r(v2[x - v1.len()].ptr, n + w, e));
                        assert(in_r(loc_n(n), n, n + w));
                        lemma_in_r_disjoint(loc_n(n), v2[x - v1.len()].ptr, n, n + w, e);
                        assert(v[x] == v2[x - v1.len()]);
                    }
                }
            } else {
                assert(s == wabs(args, n + w, k + 1, kk));
                lemma_wabs_ge(args, n + w, k + 1, kk);
                assert forall|x: int, q: nat| #![trigger p[x].0, loc_n(q)] 0 <= x < p.len() && s <= q < s + words(args[kk as int]) implies p[x].0 != loc_n(q) by {
                    if x < p1.len() {
                        let l = p1[x].0;
                        assert(in_r(l, n, n + w));
                        assert(in_r(loc_n(q), n + w, e)) by { assert(loc_n(q) == loc_n(q)); lemma_wabs_end(args, n + w, k + 1, kk); }
                        lemma_in_r_disjoint(l, loc_n(q), n, n + w, e);
                    } else {
                        assert(p[x] == p2[x - p1.len()]);
                    }
                }
                assert forall|x: int| 0 <= x < v.len() && v[x].ptr == loc_n(s) && words(args[kk as int]) > 0 implies #[trigger] v[x].secret by {
                    if x < v1.len() {
                        assert(in_r(v1[x].ptr, n, n + w));
                        assert(in_r(loc_n(s), n + w, e)) by { assert(loc_n(s) == loc_n(s)); lemma_wabs_end(args, n + w, k + 1, kk); }
                        lemma_in_r_disjoint(v1[x].ptr, loc_n(s), n, n + w, e);
                    } else {
                        assert(v[x] == v2[x - v1.len()]);
                    }
                }
            }
        }
    }
}

/// An argument's words `s..s + words` lie below the end word, for the `kk`-th argument starting from `k`.
pub proof fn lemma_wabs_end(args: Seq<ArgAbi>, n: nat, k: nat, kk: nat)
    requires k <= kk, kk < args.len(),
    ensures wabs(args, n, k, kk) + words(args[kk as int]) <= wabs(args, n, k, args.len()),
    decreases kk - k,
{
    if k < kk { lemma_wabs_end(args, n + words(args[k as int]), k + 1, kk); }
    else { assert(wabs(args, n, k, kk) == n); lemma_wabs_next(args, n, k); }
}

pub proof fn lemma_wabs_next(args: Seq<ArgAbi>, n: nat, k: nat)
    requires k < args.len(),
    ensures n + words(args[k as int]) <= wabs(args, n, k, args.len()),
{
    assert(wabs(args, n, k, args.len()) == wabs(args, n + words(args[k as int]), k + 1, args.len()));
    lemma_wabs_ge(args, n + words(args[k as int]), k + 1, args.len());
}

// ---- the shape facts a seed has, for the entry witness

/// A location the entry state can assign: not `rsp`, and a stack slot is an 8-aligned one of the `sa` argument slots.
pub open spec fn loc_ok(l: Loc, sa: nat) -> bool {
    match l { Loc::Reg(r) => r != Gpr::Rsp, Loc::Stack(o) => o % 8 == 0 && 8 <= o && o < 8 + 8 * sa }
}

/// What `seed_wit::lemma_entry_sat_witness` needs of a seed's views: a bounded count, locations an entry state can
/// assign, fixed lengths under 2^40, no two views with one pointer location, and no length word that is a pointer.
pub open spec fn seed_wf(vs: Seq<ArgView>, sa: nat) -> bool {
    &&& vs.len() < 0x10_0000 && sa < 0x10_0000
    &&& forall|k: int| 0 <= k < vs.len() ==> {
        &&& loc_ok(#[trigger] vs[k].ptr, sa)
        &&& match vs[k].len { ViewLen::Fixed(n) => n < two40(), ViewLen::At(l, z) => loc_ok(l, sa) && 1 <= z < two40() }
    }
    &&& forall|j: int, k: int| 0 <= j < vs.len() && 0 <= k < vs.len() && j != k ==> #[trigger] vs[j].ptr != #[trigger] vs[k].ptr
    &&& forall|j: int, k: int| #![trigger vs[j].ptr, vs[k].len]
        0 <= j < vs.len() && 0 <= k < vs.len() && vs[k].len is At ==> vs[k].len->At_0 != vs[j].ptr
}

pub proof fn lemma_loc_ok(l: Loc, e: nat)
    requires in_r(l, 0, e), e <= 0x1000_0000,
    ensures loc_ok(l, if e > 6 { (e - 6) as nat } else { 0 }),
{
    let p = choose|p: nat| 0 <= p < e && loc_n(p) == l;
    if p < 6 {
        assert(loc_n(p) is Reg);
        assert(p == 0 || p == 1 || p == 2 || p == 3 || p == 4 || p == 5);
    } else {
        assert(8 * (p - 5) < 0x1_0000_0000_0000_0000);
        assert((8 * (p - 5)) as u64 % 8 == 0);
    }
}

pub proof fn lemma_core_wf(args: Seq<ArgAbi>, ret: ArgAbi, kinds: Seq<PKind>, d: Seq<bool>)
    requires seed_core(args, ret, kinds, d) is Some,
    ensures ({
        let (p, v, sa) = seed_core(args, ret, kinds, d)->Some_0;
        seed_wf(v, sa)
    }),
{
    let n0 = ret_words(ret);
    let (p, vg, e) = go(args, kinds, d, 0, n0)->Some_0;
    lemma_go(args, kinds, d, 0, n0);
    let sret: Seq<ArgView> = match ret {
        ArgAbi::Indirect { size } => seq![ArgView { ptr: loc_n(0), len: ViewLen::Fixed(size), secret: true, writable: true }],
        _ => seq![],
    };
    assert(inv_v(sret, 0, n0)) by {
        if sret.len() == 1 { assert(loc_n(0) == sret[0].ptr); assert(in_r(sret[0].ptr, 0, n0)); }
    }
    lemma_inv_v_cat(sret, vg, 0, n0, e);
    let v = sret + vg;
    let sa: nat = if e > 6 { (e - 6) as nat } else { 0 };
    assert forall|k: int| 0 <= k < v.len() implies {
        &&& loc_ok(#[trigger] v[k].ptr, sa)
        &&& match v[k].len { ViewLen::Fixed(n) => n < two40(), ViewLen::At(l, z) => loc_ok(l, sa) && 1 <= z < two40() }
    } by {
        lemma_loc_ok(v[k].ptr, e);
        if let ViewLen::At(l, _) = v[k].len { lemma_loc_ok(l, e); }
    }
}

// ---- the secrecy lemma

/// The first word of argument `k`.
pub open spec fn arg_start(abi: FnAbi, k: nat) -> nat { wabs(abi.args@, ret_words(abi.ret), 0, k) }

/// A seed's views are well formed (`seed_wf`).
pub proof fn lemma_seed_wf(m: MirCrate, pol: Policy, i: nat, abi: FnAbi)
    requires seed_of(m, pol, i, abi) is Some,
    ensures ({
        let s = seed_of(m, pol, i, abi)->Some_0;
        seed_wf(s.views@, s.stack_args as nat)
    }),
{
    let s = seed_of(m, pol, i, abi)->Some_0;
    let ghost (p, v, sa) = seed_spec(m, pol, i, abi)->Some_0;
    assert(seed_is(m, pol, i, abi, s));
    let d = declared(m, pol, i)->Some_0->Some_0;
    let ks = kinds_of(m, i)->Some_0;
    lemma_core_wf(abi.args@, abi.ret, ks, d);
}

/// Every argument `declared` marks secret is in no `pub_bytes` entry (no scalar of the seed sits at any of its words),
/// and a view whose pointer is its first word is `secret`: the declared label is what keeps a secret out of the public
/// inputs of H5.
pub proof fn lemma_seed_secret(m: MirCrate, pol: Policy, i: nat, abi: FnAbi, k: nat)
    requires
        seed_of(m, pol, i, abi) is Some,
        declared(m, pol, i) matches Some(Some(d)) && k < d.len() && d[k as int],
    ensures ({
        let s = seed_of(m, pol, i, abi)->Some_0;
        let st = arg_start(abi, k);
        let w = words(abi.args@[k as int]);
        &&& k < abi.args@.len()
        &&& forall|x: int, q: nat| #![trigger s.pub_bytes@[x].0, loc_n(q)] 0 <= x < s.pub_bytes@.len() && st <= q < st + w ==> s.pub_bytes@[x].0 != loc_n(q)
        &&& forall|x: int| 0 <= x < s.views@.len() && s.views@[x].ptr == loc_n(st) && w > 0 ==> #[trigger] s.views@[x].secret
    }),
{
    let s = seed_of(m, pol, i, abi)->Some_0;
    assert(seed_is(m, pol, i, abi, s));
    let d = declared(m, pol, i)->Some_0->Some_0;
    let ks = kinds_of(m, i)->Some_0;
    let args = abi.args@;
    let n0 = ret_words(abi.ret);
    let (p, vg, e) = go(args, ks, d, 0, n0)->Some_0;
    lemma_go(args, ks, d, 0, n0);
    assert(k < args.len());
    let sret: Seq<ArgView> = match abi.ret {
        ArgAbi::Indirect { size } => seq![ArgView { ptr: loc_n(0), len: ViewLen::Fixed(size), secret: true, writable: true }],
        _ => seq![],
    };
    assert(s.views@ == sret + vg);
    assert(s.pub_bytes@ == p);
}

} // verus!
