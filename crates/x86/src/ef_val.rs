//! Bytes of a MIR value as terms (docs/x86/bytes.md §1): a value of `ctmir::sem_eff` is a string of abstract bytes, and here a list of chunks.
//!
//! A chunk says what the **machine** has where MIR has these bytes (`eff_abi::bytes_rep`): an integer chunk is the low bytes of a term, each MIR byte
//! uninitialised or that byte without provenance; a word chunk may be a pointer, whose machine word is not its MIR address. Only a pointer to an
//! object that the machine does not have (`Lie::at` is `None`: LLVM kept it in registers or removed it) has no word: it is `Own`, the object and the
//! offset. Nothing here says that a byte is initialised; code that needs it to be is undefined otherwise, and claims nothing.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::abi_val::rd_le;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, ptr_rep};
use crate::eff_abi::{Known, Lie};
use crate::tv_term::*;
use ctmir::sem_eff::{Mem, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec, dec_pv, over, Prov};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_kept::kept1;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use vstd::prelude::*;

verus! {

/// What the terms are read against: MIR's memory, where the machine has it, and the MIR object that each private object of the symbolic state is.
pub struct Vw { pub kn: Known, pub mem: Mem, pub l: Lie, pub ob: Seq<nat> }

/// `Un`: uninitialised. `Int(t)`: the low bytes of `t`. `Word(t)`: eight bytes, an integer or a pointer that the machine has as `t`. `Own`: a pointer
/// to private object `ob`, `off` (a term) bytes in. `Nil(t)`: eight bytes, the address of a pointer as a number: MIR's, which the machine does not have, but 0 where `t` is. `Any`: nothing is claimed, for a pointer that the machine does not have.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum CK { Un, Int(usize), Word(usize), Own { ob: usize, off: usize }, Nil(usize), Any }

/// `n` bytes.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Ck { pub n: usize, pub k: CK }

/// Each byte is uninitialised or that of `w`, and no part of a pointer.
pub open spec fn ints(bs: Seq<AB>, w: u64) -> bool { forall|i: int| 0 <= i < bs.len() ==> #[trigger] bs[i] is Un || bs[i] == AB::By(byte_of(w, i), None) }

/// The bytes are no part of a pointer, and if they are all there, their number is 0 where `w` is.
pub open spec fn nil_as(bs: Seq<AB>, w: u64) -> bool { (forall|i: int| 0 <= i < bs.len() ==> !has_prov(#[trigger] bs[i])) && (dec(bs) matches Some(x) ==> (x == 0) == (w == 0)) }

/// Every byte that is there is one of a pointer, and if they all are, that is `off` bytes into private object `ob`.
pub open spec fn owns(v: Vw, ob: usize, off: u64, bs: Seq<AB>) -> bool {
    (forall|i: int| 0 <= i < bs.len() ==> #[trigger] bs[i] is Un || has_prov(bs[i])) && (dec_pv(bs) matches Some(p) ==> ob < v.ob.len() && v.ob[ob as int] < v.mem.objs.len() && (p.prov matches Some(Prov::Obj { id, .. }) && id == v.ob[ob as int])
        && p.addr == v.mem.objs[v.ob[ob as int] as int].addr + off)
}

pub open spec fn ck_ok(v: Vw, ns: Seq<Node>, q: Rho, c: Ck, bs: Seq<AB>) -> bool {
    bs.len() == c.n && match c.k {
        CK::Un => forall|i: int| 0 <= i < bs.len() ==> #[trigger] bs[i] is Un,
        CK::Any => true,
        CK::Int(t) => c.n <= 8 && ints(bs, val(ns, q, t)),
        CK::Word(t) => c.n == 8 && bytes_rep(v.kn, v.mem, v.l, bs, 0, |i: int| byte_of(val(ns, q, t), i)),
        CK::Own { ob, off } => c.n == 8 && owns(v, ob, val(ns, q, off), bs),
        CK::Nil(t) => c.n == 8 && nil_as(bs, val(ns, q, t)),
    }
}

/// The chunks `cs` are the bytes `bs`.
pub open spec fn cks_ok(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>) -> bool
    decreases cs.len(),
{
    if cs.len() == 0 { bs.len() == 0 } else {
        cs[0].n <= bs.len() && ck_ok(v, ns, q, cs[0], bs.take(cs[0].n as int)) && cks_ok(v, ns, q, cs.drop_first(), bs.skip(cs[0].n as int))
    }
}

pub open spec fn ck_in(ns: Seq<Node>, c: Ck) -> bool { match c.k { CK::Un | CK::Any => true, CK::Int(t) | CK::Word(t) | CK::Nil(t) => t < ns.len(), CK::Own { off, .. } => off < ns.len() } }

pub open spec fn cks_in(ns: Seq<Node>, cs: Seq<Ck>) -> bool { forall|i: int| 0 <= i < cs.len() ==> ck_in(ns, #[trigger] cs[i]) }

/// The chunks keep their meaning in a larger arena.
pub proof fn lemma_cks_ext(a: Arena, b: Arena, v: Vw, q: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires ext(a, b), cks_in(a.ns@, cs),
    ensures cks_in(b.ns@, cs), cks_ok(v, b.ns@, q, cs, bs) == cks_ok(v, a.ns@, q, cs, bs),
    decreases cs.len(),
{
    hide(byte_rep);
    if cs.len() > 0 {
        lemma_ext(a, b);
        assert(ck_in(a.ns@, cs[0]));
        assert(cks_in(a.ns@, cs.drop_first())) by { assert forall|i: int| 0 <= i < cs.len() - 1 implies ck_in(a.ns@, #[trigger] cs.drop_first()[i]) by { assert(ck_in(a.ns@, cs[i + 1])); } }
        lemma_cks_ext(a, b, v, q, cs.drop_first(), bs.skip(cs[0].n as int));
    }
}

/// Two lists after each other are the bytes after each other.
pub proof fn lemma_cks_cat(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, ds: Seq<Ck>, bs: Seq<AB>, k: int)
    requires 0 <= k <= bs.len(), cks_ok(v, ns, q, cs, bs.take(k)), cks_ok(v, ns, q, ds, bs.skip(k)),
    ensures cks_ok(v, ns, q, cs + ds, bs),
    decreases cs.len(),
{
    hide(ck_ok);
    if cs.len() == 0 {
        assert(cs + ds =~= ds);
        assert(bs.skip(k) =~= bs);
    } else {
        let n = cs[0].n as int;
        assert((cs + ds).drop_first() =~= cs.drop_first() + ds);
        assert(bs.take(k).take(n) =~= bs.take(n));
        assert(bs.skip(n).take(k - n) =~= bs.take(k).skip(n));
        assert(bs.skip(n).skip(k - n) =~= bs.skip(k));
        lemma_cks_cat(v, ns, q, cs.drop_first(), ds, bs.skip(n), k - n);
    }
}

// ---- bytes of words ----

/// Byte `i` of a word by shifts.
proof fn lemma_byte_sh(w: u64, i: int)
    requires 0 <= i < 8,
    ensures byte_of(w, i) == ((w >> (8 * i) as u64) & 0xff) as u8,
    decreases i,
{
    if i == 0 {
        assert((w % 256) as u8 == ((w >> 0u64) & 0xff) as u8) by (bit_vector);
    } else {
        lemma_byte_sh(w / 256, i - 1);
        let j = (i - 1) as u64;
        assert(j < 7 ==> ((w / 256) >> mul(8, j)) & 0xff == (w >> mul(8, add(j, 1))) & 0xff) by (bit_vector);
    }
}

/// Bytes `k ..` of a word are the bytes of the word shifted.
pub proof fn lemma_byte_down(w: u64, k: int, i: int)
    requires 0 <= k < 8, 0 <= i, i + k < 8,
    ensures byte_of(op_val(Op::Shr, w, (8 * k) as u64), i) == byte_of(w, i + k),
{
    crate::tv_step_rot::lemma_shr_val(w, (8 * k) as u64);
    vstd::bits::lemma_u64_shr_is_div(w, (8 * k) as u64);
    let u = w >> (8 * k) as u64;
    lemma_byte_sh(u, i);
    lemma_byte_sh(w, i + k);
    let (a, b) = (k as u64, i as u64);
    assert(a < 8 && b < 8 && add(a, b) < 8 ==> ((w >> mul(8, a)) >> mul(8, b)) & 0xff == (w >> mul(8, add(b, a))) & 0xff) by (bit_vector);
}

/// The low `k` bytes of `x`, then the bytes of `y`.
pub open spec fn glued(x: u64, y: u64, k: int) -> u64 { op_val(Op::Or, op_val(Op::And, x, op_val(Op::Shr, u64::MAX, (64 - 8 * k) as u64)), op_val(Op::Shl, y, (8 * k) as u64)) }

pub proof fn lemma_glued(x: u64, y: u64, k: int, i: int)
    requires 0 < k < 8, 0 <= i < 8,
    ensures byte_of(glued(x, y, k), i) == if i < k { byte_of(x, i) } else { byte_of(y, i - k) },
{
    crate::tv_step_rot::lemma_shr_val(u64::MAX, (64 - 8 * k) as u64);
    vstd::bits::lemma_u64_shr_is_div(u64::MAX, (64 - 8 * k) as u64);
    crate::tv_dshv::lemma_shl_bits(y, (8 * k) as u64);
    lemma_byte_sh(glued(x, y, k), i);
    let (a, b) = (k as u64, i as u64);
    let mk = u64::MAX >> sub(64, mul(8, a));
    if i < k {
        lemma_byte_sh(x, i);
        assert(0 < a && a < 8 && b < a && mk == 0xffff_ffff_ffff_ffffu64 >> sub(64, mul(8, a)) ==> (((x & mk) | (y << mul(8, a))) >> mul(8, b)) & 0xff == (x >> mul(8, b)) & 0xff) by (bit_vector);
    } else {
        lemma_byte_sh(y, i - k);
        assert(0 < a && a < 8 && a <= b && b < 8 && mk == 0xffff_ffff_ffff_ffffu64 >> sub(64, mul(8, a)) ==> (((x & mk) | (y << mul(8, a))) >> mul(8, b)) & 0xff == (y >> mul(8, sub(b, a))) & 0xff) by (bit_vector);
    }
}

// ---- the operations ----

/// The part of `c` from byte `k` on is `d`, the part before it `Ck { n: k, ..c }`: a word that may be a pointer has no parts.
proof fn lemma_cut(v: Vw, ns0: Seq<Node>, ns: Seq<Node>, q: Rho, c: Ck, d: Ck, k: int, bs: Seq<AB>)
    requires
        ck_ok(v, ns0, q, c, bs), 0 < k < c.n, d.n == c.n - k,
        match c.k { CK::Un => d.k is Un, CK::Any => d.k is Any, CK::Int(t) => d.k matches CK::Int(u) && val(ns, q, u) == op_val(Op::Shr, val(ns0, q, t), (8 * k) as u64) && val(ns, q, t) == val(ns0, q, t), _ => false },
    ensures ck_ok(v, ns, q, Ck { n: k as usize, k: c.k }, bs.take(k)), ck_ok(v, ns, q, d, bs.skip(k)),
{
    hide(op_val);
    let (x, y) = (bs.take(k), bs.skip(k));
    assert forall|i: int| 0 <= i < y.len() && c.k is Un implies #[trigger] y[i] is Un by { assert(bs[k + i] is Un); }
    assert forall|i: int| 0 <= i < x.len() && c.k is Un implies #[trigger] x[i] is Un by { assert(bs[i] is Un); }
    if let CK::Int(t) = c.k {
        let w = val(ns0, q, t);
        assert forall|i: int| 0 <= i < y.len() implies #[trigger] y[i] is Un || y[i] == AB::By(byte_of(val(ns, q, d.k->Int_0), i), None) by {
            assert(y[i] == bs[k + i]);
            lemma_byte_down(w, k, i);
            assert(bs[i + k] is Un || bs[i + k] == AB::By(byte_of(w, i + k), None));
        }
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] is Un || x[i] == AB::By(byte_of(w, i), None) by { assert(bs[i] is Un || bs[i] == AB::By(byte_of(w, i), None)); }
    }
}

/// `k` is where the bytes `bs` of `cs` are cut into those of `l` and `r`.
pub open spec fn split_at(ns0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, l: Seq<Ck>, r: Seq<Ck>, k: int) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns0, q, cs, bs) ==> k <= bs.len() && cks_ok(v, ns, q, l, bs.take(k)) && cks_ok(v, ns, q, r, bs.skip(k))
}

/// Numbers for the bytes of an object, `None`: of that byte nothing is claimed; and the machine's place that each private object is to get, 0: none (`ef_state::spots_of`).
pub struct Told { pub f: spec_fn(int) -> Option<u8>, pub pl: Seq<u64> }

/// What `g` says, from byte `o` on, are the bytes of the machine's words in `cs`, and where a pointer to a private object is, those of the word that it will be: the numbers that a read which strips a pointer there gives (`sem_eff_ev::EEnv::num`).
pub open spec fn tells(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, g: Told, o: int) -> bool
    decreases cs.len(),
{
    cs.len() == 0 || word_told(ns, q, cs[0], g, o) && tells(ns, q, cs.drop_first(), g, o + cs[0].n)
}

pub open spec fn word_told(ns: Seq<Node>, q: Rho, c: Ck, g: Told, o: int) -> bool {
    word_of_ck(ns, q, g.pl, c) matches Some(w) ==> forall|i: int| 0 <= i < 8 ==> ((#[trigger] (g.f)(o + i)) matches Some(x) ==> x == byte_of(w, i))
}

/// The machine's word for a chunk that may be a pointer, now or once its object has got its place.
pub open spec fn word_of_ck(ns: Seq<Node>, q: Rho, pl: Seq<u64>, c: Ck) -> Option<u64> {
    match c.k { CK::Word(t) => Some(val(ns, q, t)), CK::Own { ob, off } => if ob < pl.len() && pl[ob as int] != 0 { Some(wrap(pl[ob as int] + val(ns, q, off))) } else { None }, _ => None }
}

/// Such numbers: 0 for the other bytes.
pub open spec fn word_nums(ns: Seq<Node>, q: Rho, pl: Seq<u64>, cs: Seq<Ck>) -> Seq<u8>
    decreases cs.len(),
{
    if cs.len() == 0 { seq![] } else { Seq::new(cs[0].n as nat, |i: int| if let Some(w) = word_of_ck(ns, q, pl, cs[0]) { byte_of(w, i) } else { 0 }) + word_nums(ns, q, pl, cs.drop_first()) }
}

/// They are such.
pub proof fn lemma_word_nums(ns: Seq<Node>, q: Rho, pl: Seq<u64>, cs: Seq<Ck>, g: Told, o: int)
    requires g.pl == pl, forall|i: int| 0 <= i < word_nums(ns, q, pl, cs).len() ==> ((#[trigger] (g.f)(o + i)) matches Some(x) ==> x == word_nums(ns, q, pl, cs)[i]), forall|i: int| 0 <= i < cs.len() ==> ((#[trigger] cs[i]).k is Word || cs[i].k is Own ==> cs[i].n == 8),
    ensures tells(ns, q, cs, g, o),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let (n, d, w) = (cs[0].n as int, word_nums(ns, q, pl, cs.drop_first()), word_nums(ns, q, pl, cs));
        assert forall|i: int| 0 <= i < d.len() implies ((#[trigger] (g.f)(o + n + i)) matches Some(x) ==> x == d[i]) by { assert((g.f)(o + (n + i)) matches Some(x) ==> x == w[n + i]); }
        assert forall|i: int| 0 <= i < cs.len() - 1 implies ((#[trigger] cs.drop_first()[i]).k is Word || cs.drop_first()[i].k is Own ==> cs.drop_first()[i].n == 8) by { assert(cs[i + 1] == cs.drop_first()[i]); }
        lemma_word_nums(ns, q, pl, cs.drop_first(), g, o + n);
        if let Some(z) = word_of_ck(ns, q, pl, cs[0]) { assert forall|i: int| 0 <= i < 8 implies ((#[trigger] (g.f)(o + i)) matches Some(x) ==> x == byte_of(z, i)) by { assert((g.f)(o + i) is Some ==> (g.f)(o + i)->Some_0 == w[i]); } }
    }
}

/// The numbers `h` of a read at byte `d` of an object with the bytes `bs`. They matter only where a pointer is.
pub open spec fn mask(bs: Seq<AB>, h: Seq<u8>, d: nat, pl: Seq<u64>) -> Told { Told { f: |i: int| if d <= i < bs.len() && has_prov(bs[i]) { Some(h[i - d]) } else { None }, pl } }

/// Where less is said, or elsewhere the same.
pub proof fn lemma_tells_part(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, g: Told, o: int, g2: Told, o2: int)
    requires g2.pl == g.pl || g2.pl.len() == 0, cks_ok(v, ns, q, cs, bs), tells(ns, q, cs, g, o), forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] (g2.f)(o2 + i)) is Some ==> (g2.f)(o2 + i) == (g.f)(o + i)),
    ensures tells(ns, q, cs, g2, o2),
    decreases cs.len(),
{
    hide(bytes_rep);
    if cs.len() > 0 {
        let n = cs[0].n as int;
        assert forall|i: int| 0 <= i < bs.len() - n implies ((#[trigger] (g2.f)(o2 + n + i)) is Some ==> (g2.f)(o2 + n + i) == (g.f)(o + n + i)) by { assert((g2.f)(o2 + (n + i)) is Some ==> (g2.f)(o2 + (n + i)) == (g.f)(o + (n + i))); }
        lemma_tells_part(v, ns, q, cs.drop_first(), bs.skip(n), g, o + n, g2, o2 + n);
        if let Some(z) = word_of_ck(ns, q, g2.pl, cs[0]) { assert forall|i: int| 0 <= i < 8 implies ((#[trigger] (g2.f)(o2 + i)) matches Some(x) ==> x == byte_of(z, i)) by { assert((g2.f)(o2 + i) is Some ==> (g.f)(o + i) is Some); } }
    }
}

/// A cut keeps the numbers.
pub open spec fn split_told(ns0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, l: Seq<Ck>, r: Seq<Ck>, k: int) -> bool {
    forall|q: Rho, g: Told, o: int| #[trigger] tells(ns0, q, cs, g, o) ==> tells(ns, q, l, g, o) && tells(ns, q, r, g, o + k)
}

/// They mean the same in a larger arena.
proof fn lemma_told_ext(a: Arena, b: Arena, cs: Seq<Ck>)
    requires ext(a, b), cks_in(a.ns@, cs),
    ensures forall|q: Rho, g: Told, o: int| #[trigger] tells(a.ns@, q, cs, g, o) ==> tells(b.ns@, q, cs, g, o),
{
    assert forall|q: Rho, g: Told, o: int| #[trigger] tells(a.ns@, q, cs, g, o) implies tells(b.ns@, q, cs, g, o) by { lemma_told_ext1(a, b, q, cs, g, o); }
}

pub proof fn lemma_told_ext1(a: Arena, b: Arena, q: Rho, cs: Seq<Ck>, g: Told, o: int)
    requires ext(a, b), cks_in(a.ns@, cs),
    ensures tells(b.ns@, q, cs, g, o) == tells(a.ns@, q, cs, g, o),
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_ext(a, b);
        assert(ck_in(a.ns@, cs[0]));
        lemma_in_skip(a.ns@, cs, 1);
        assert(cs.skip(1) =~= cs.drop_first());
        lemma_told_ext1(a, b, q, cs.drop_first(), g, o + cs[0].n);
    }
}

/// `lemma_split_in` and `lemma_split_on` for the numbers.
proof fn lemma_told_in(ns0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, x: Ck, y: Ck, k: int)
    requires
        cs.len() > 0, y.n == cs[0].n - k, !(x.k is Word || x.k is Own), !(y.k is Word || y.k is Own),
        forall|q: Rho, g: Told, o: int| #[trigger] tells(ns0, q, cs.drop_first(), g, o) ==> tells(ns, q, cs.drop_first(), g, o),
    ensures split_told(ns0, ns, cs, seq![x], seq![y] + cs.drop_first(), k),
{
    let d = seq![y] + cs.drop_first();
    assert(d.drop_first() =~= cs.drop_first());
    assert(seq![x].drop_first() =~= seq![]);
    assert forall|q: Rho, g: Told, o: int| #[trigger] tells(ns0, q, cs, g, o) implies tells(ns, q, seq![x], g, o) && tells(ns, q, d, g, o + k) by {
        assert(tells(ns0, q, cs.drop_first(), g, o + cs[0].n));
        assert(tells(ns, q, seq![], g, o + x.n));
        assert(o + k + y.n == o + cs[0].n);
    }
}

proof fn lemma_told_on(ns0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, l: Seq<Ck>, r: Seq<Ck>, k: int)
    requires
        cs.len() > 0, split_told(ns0, ns, cs.drop_first(), l, r, k - cs[0].n), cs[0].k matches CK::Word(t) ==> forall|q: Rho| #[trigger] val(ns, q, t) == val(ns0, q, t), cs[0].k matches CK::Own { off, .. } ==> forall|q: Rho| #[trigger] val(ns, q, off) == val(ns0, q, off),
    ensures split_told(ns0, ns, cs, seq![cs[0]] + l, r, k),
{
    let d = seq![cs[0]] + l;
    assert(d.drop_first() =~= l);
    assert forall|q: Rho, g: Told, o: int| #[trigger] tells(ns0, q, cs, g, o) implies tells(ns, q, d, g, o) && tells(ns, q, r, g, o + k) by {
        assert(tells(ns0, q, cs.drop_first(), g, o + cs[0].n));
        assert(o + cs[0].n + (k - cs[0].n) == o + k);
        assert(word_told(ns, q, cs[0], g, o));
    }
}

/// The chunks from `from` on.
fn rest(cs: &Vec<Ck>, from: usize) -> (r: Vec<Ck>)
    requires from <= cs@.len(),
    ensures r@ =~= cs@.skip(from as int),
{
    let mut r: Vec<Ck> = Vec::new();
    let mut i = from;
    while i < cs.len()
        invariant from <= i <= cs@.len(), r@ =~= cs@.subrange(from as int, i as int),
        decreases cs@.len() - i,
    {
        r.push(cs[i]);
        i += 1;
    }
    r
}

proof fn lemma_in_skip(ns: Seq<Node>, cs: Seq<Ck>, k: int)
    requires cks_in(ns, cs), 0 <= k <= cs.len(),
    ensures cks_in(ns, cs.skip(k)),
{
    assert forall|i: int| 0 <= i < cs.len() - k implies ck_in(ns, #[trigger] cs.skip(k)[i]) by { assert(ck_in(ns, cs[k + i])); }
}

/// A cut `k` bytes into the first chunk `c`, whose parts are `x` and `y`.
proof fn lemma_split_in(ns0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, x: Ck, y: Ck, k: int)
    requires
        cs.len() > 0, 0 < k < cs[0].n, x == (Ck { n: k as usize, k: cs[0].k }), y.n == cs[0].n - k,
        forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns0, q, cs.drop_first(), bs) ==> cks_ok(v, ns, q, cs.drop_first(), bs),
        match cs[0].k { CK::Un => y.k is Un, CK::Any => y.k is Any, CK::Int(t) => y.k matches CK::Int(u) && forall|q: Rho| #[trigger] val(ns, q, u) == op_val(Op::Shr, val(ns0, q, t), (8 * k) as u64), _ => false },
        cs[0].k matches CK::Int(t) ==> forall|q: Rho| #[trigger] val(ns, q, t) == val(ns0, q, t),
    ensures split_at(ns0, ns, cs, seq![x], seq![y] + cs.drop_first(), k),
{
    hide(ck_ok);
    let n = cs[0].n as int;
    assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns0, q, cs, bs) implies
        k <= bs.len() && cks_ok(v, ns, q, seq![x], bs.take(k)) && cks_ok(v, ns, q, seq![y] + cs.drop_first(), bs.skip(k)) by {
        let c = bs.take(n);
        assert(cks_ok(v, ns0, q, cs.drop_first(), bs.skip(n)));
        lemma_cut(v, ns0, ns, q, cs[0], y, k, c);
        assert(c.take(k) =~= bs.take(k));
        assert(bs.take(k).take(k) =~= bs.take(k));
        assert(seq![x].drop_first() =~= seq![]);
        assert(cks_ok(v, ns, q, seq![], bs.take(k).skip(k)));
        assert(cks_ok(v, ns, q, seq![x], bs.take(k)));
        let d = seq![y] + cs.drop_first();
        assert(d.drop_first() =~= cs.drop_first());
        assert(bs.skip(k).take(n - k) =~= c.skip(k));
        assert(bs.skip(k).skip(n - k) =~= bs.skip(n));
        assert(cks_ok(v, ns, q, d, bs.skip(k)));
    }
}

/// A cut `k` bytes in, in the chunks after the first.
proof fn lemma_split_on(ns0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, l: Seq<Ck>, r: Seq<Ck>, k: int)
    requires
        cs.len() > 0, cs[0].n <= k, split_at(ns0, ns, cs.drop_first(), l, r, k - cs[0].n),
        forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] ck_ok(v, ns0, q, cs[0], bs) ==> ck_ok(v, ns, q, cs[0], bs),
    ensures split_at(ns0, ns, cs, seq![cs[0]] + l, r, k),
{
    hide(ck_ok);
    let n = cs[0].n as int;
    assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns0, q, cs, bs) implies
        k <= bs.len() && cks_ok(v, ns, q, seq![cs[0]] + l, bs.take(k)) && cks_ok(v, ns, q, r, bs.skip(k)) by {
        let e = bs.skip(n);
        assert(cks_ok(v, ns0, q, cs.drop_first(), e));
        assert(ck_ok(v, ns0, q, cs[0], bs.take(n)));
        assert(k - n <= e.len());
        assert(e.take(k - n) =~= bs.take(k).skip(n));
        assert(e.skip(k - n) =~= bs.skip(k));
        assert(bs.take(k).take(n) =~= bs.take(n));
        assert((seq![cs[0]] + l).drop_first() =~= l);
    }
}

/// A chunk keeps its meaning in a larger arena.
pub proof fn lemma_ck_ext(a: Arena, b: Arena, c: Ck)
    requires ext(a, b), ck_in(a.ns@, c),
    ensures ck_in(b.ns@, c), forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] ck_ok(v, a.ns@, q, c, bs) ==> ck_ok(v, b.ns@, q, c, bs),
{
    hide(byte_rep);
    lemma_ext(a, b);
}

pub proof fn lemma_all_ext(a: Arena, b: Arena, cs: Seq<Ck>)
    requires ext(a, b), cks_in(a.ns@, cs),
    ensures cks_in(b.ns@, cs), forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a.ns@, q, cs, bs) ==> cks_ok(v, b.ns@, q, cs, bs),
{
    assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a.ns@, q, cs, bs) implies cks_ok(v, b.ns@, q, cs, bs) by { lemma_cks_ext(a, b, v, q, cs, bs); }
    assert(cks_in(b.ns@, cs)) by { assert forall|i: int| 0 <= i < cs.len() implies ck_in(b.ns@, #[trigger] cs[i]) by { assert(ck_in(a.ns@, cs[i])); } }
}

/// The chunks from `from` on, cut `k` bytes in. `None`: they are fewer bytes, or the cut parts a word that may be a pointer.
pub fn split(a: &mut Arena, cs: &Vec<Ck>, from: usize, k: usize) -> (r: Option<(Vec<Ck>, Vec<Ck>)>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), from <= cs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((x, y)) ==> cks_in(final(a).ns@, x@) && cks_in(final(a).ns@, y@) && split_at(old(a).ns@, final(a).ns@, cs@.skip(from as int), x@, y@, k as int)
            && split_told(old(a).ns@, final(a).ns@, cs@.skip(from as int), x@, y@, k as int),
    decreases cs@.len() - from,
{
    hide(cks_ok);
    hide(ck_ok);
    hide(tells);
    hide(op_val);
    let ghost a0 = *a;
    let ghost cf = cs@.skip(from as int);
    proof { lemma_in_skip(a.ns@, cs@, from as int); }
    if k == 0 {
        let y = rest(cs, from);
        proof {
            assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cf, bs) implies cks_ok(v, a0.ns@, q, seq![], bs.take(0)) && cks_ok(v, a0.ns@, q, y@, bs.skip(0)) by {
                reveal_with_fuel(cks_ok, 1);
                assert(bs.skip(0) =~= bs);
            }
            assert forall|q: Rho, g: Told, o: int| #[trigger] tells(a0.ns@, q, cf, g, o) implies tells(a0.ns@, q, seq![], g, o) && tells(a0.ns@, q, y@, g, o + 0) by { reveal_with_fuel(tells, 1); }
        }
        return Some((Vec::new(), y));
    }
    if from >= cs.len() { return None; }
    let c = cs[from];
    assert(cf[0] == c && cf.drop_first() =~= cs@.skip(from + 1));
    assert(ck_in(a0.ns@, c));
    if c.n <= k {
        let (mut x, y) = match split(a, cs, from + 1, k - c.n) { Some(z) => z, None => return None };
        let ghost l = x@;
        x.insert(0, c);
        proof {
            assert(x@ =~= seq![c] + l);
            lemma_ck_ext(a0, *a, c);
            lemma_split_on(a0.ns@, a.ns@, cf, l, y@, k as int);
            lemma_ext(a0, *a);
            lemma_told_on(a0.ns@, a.ns@, cf, l, y@, k as int);
            assert forall|i: int| 0 <= i < x@.len() implies ck_in(a.ns@, #[trigger] x@[i]) by { if i > 0 { assert(x@[i] == l[i - 1]); } }
        }
        return Some((x, y));
    }
    let d = match c.k {
        CK::Un | CK::Any => Ck { n: c.n - k, k: c.k },
        CK::Int(t) => if k >= 8 { return None } else { Ck { n: c.n - k, k: CK::Int(bin_c(a, Op::Shr, t, 8 * k as u64, 8)) } },
        _ => return None,
    };
    let e = Ck { n: k, k: c.k };
    let mut x: Vec<Ck> = Vec::new();
    x.push(e);
    let mut y = rest(cs, from + 1);
    let ghost l = y@;
    y.insert(0, d);
    proof {
        lemma_ext(a0, *a);
        assert(l =~= cf.drop_first());
        lemma_in_skip(a0.ns@, cs@, from + 1);
        lemma_all_ext(a0, *a, l);
        lemma_split_in(a0.ns@, a.ns@, cf, e, d, k as int);
        lemma_told_ext(a0, *a, l);
        lemma_told_in(a0.ns@, a.ns@, cf, e, d, k as int);
        assert(x@ =~= seq![e] && y@ =~= seq![d] + l);
        assert forall|i: int| 0 <= i < y@.len() implies ck_in(a.ns@, #[trigger] y@[i]) by { if i > 0 { assert(y@[i] == l[i - 1]); } }
    }
    Some((x, y))
}

/// `src` laid over `dst` from `off`: `sem_eff::over`, for bytes that fit.
pub fn overlay(a: &mut Arena, dst: &Vec<Ck>, off: usize, src: &Vec<Ck>, n: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cks_in(old(a).ns@, dst@), cks_in(old(a).ns@, src@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> cks_in(final(a).ns@, x@) && forall|v: Vw, q: Rho, bs: Seq<AB>, ss: Seq<AB>|
            #[trigger] cks_ok(v, old(a).ns@, q, dst@, bs) && #[trigger] cks_ok(v, old(a).ns@, q, src@, ss) && ss.len() == n ==> cks_ok(v, final(a).ns@, q, x@, over(bs, off as nat, ss)),
{
    hide(cks_ok);
    let ghost a0 = *a;
    let (mut x, y) = match split(a, dst, 0, off) { Some(z) => z, None => return None };
    let ghost a1 = *a;
    let (_, mut z) = match split(a, &y, 0, n) { Some(z) => z, None => return None };
    let mut s1 = rest(src, 0);
    let ghost (l, m) = (x@, z@);
    x.append(&mut s1);
    x.append(&mut z);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_all_ext(a1, *a, l);
        lemma_all_ext(a0, *a, src@);
        assert(dst@.skip(0) =~= dst@ && y@.skip(0) =~= y@ && src@.skip(0) =~= src@);
        assert(x@ =~= l + (src@ + m));
        assert forall|v: Vw, q: Rho, bs: Seq<AB>, ss: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, dst@, bs) && #[trigger] cks_ok(v, a0.ns@, q, src@, ss) && ss.len() == n
            implies cks_ok(v, a.ns@, q, x@, over(bs, off as nat, ss)) by {
            let o = over(bs, off as nat, ss);
            let e = bs.skip(off as int);
            assert(cks_ok(v, a1.ns@, q, y@, e));
            assert(o.take(off as int) =~= bs.take(off as int));
            assert(o.skip(off as int).take(n as int) =~= ss);
            assert(o.skip(off as int).skip(n as int) =~= e.skip(n as int));
            lemma_cks_cat(v, a.ns@, q, src@, m, o.skip(off as int), n as int);
            lemma_cks_cat(v, a.ns@, q, l, src@ + m, o, off as int);
        }
        assert forall|i: int| 0 <= i < x@.len() implies ck_in(a.ns@, #[trigger] x@[i]) by {
            if i < l.len() { assert(x@[i] == l[i]); } else if i < l.len() + src@.len() { assert(x@[i] == src@[i - l.len()]); } else { assert(x@[i] == m[i - l.len() - src@.len()]); }
        }
    }
    Some(x)
}

// ---- reading a scalar ----

proof fn lemma_glue(v: Vw, ns0: Seq<Node>, ns: Seq<Node>, q: Rho, c: Ck, t: usize, y: u64, bs: Seq<AB>)
    requires c.n < 8, 0 < c.n <= bs.len() <= 8, ck_ok(v, ns0, q, c, bs.take(c.n as int)), ints(bs.skip(c.n as int), y), match c.k { CK::Un => true, CK::Int(u) => u == t, _ => false },
    ensures ints(bs, glued(val(ns0, q, t), y, c.n as int)),
{
    hide(glued);
    let (k, x) = (c.n as int, val(ns0, q, t));
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] is Un || bs[i] == AB::By(byte_of(glued(x, y, k), i), None) by {
        lemma_glued(x, y, k, i);
        if i < k { assert(bs.take(k)[i] == bs[i]); } else { assert(bs.skip(k)[i - k] == bs[i]); }
    }
}

/// One term for at most eight bytes from chunk `from` on, `n` their number. `None`: more, or one may be a pointer.
pub fn joined(a: &mut Arena, cs: &Vec<Ck>, from: usize, n: usize) -> (r: Option<usize>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@), from <= cs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|v: Vw, q: Rho, bs: Seq<AB>|
            #[trigger] cks_ok(v, old(a).ns@, q, cs@.skip(from as int), bs) && bs.len() == n ==> n <= 8 && ints(bs, val(final(a).ns@, q, t)),
    decreases cs@.len() - from,
{
    hide(op_val);
    let ghost a0 = *a;
    let ghost cf = cs@.skip(from as int);
    if n > 8 { return None; }
    if n == 0 || from >= cs.len() { return Some(konst(a, 0)); }
    let c = cs[from];
    assert(cf[0] == c && cf.drop_first() =~= cs@.skip(from + 1));
    assert(ck_in(a0.ns@, c));
    let t = match c.k { CK::Un => konst(a, 0), CK::Int(t) => t, _ => return None };
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    if c.n == n {
        proof {
            assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cf, bs) && bs.len() == n implies ints(bs, val(a1.ns@, q, t)) by {
                assert(bs.take(n as int) =~= bs);
                assert(ck_ok(v, a0.ns@, q, c, bs));
            }
        }
        return Some(t);
    }
    if c.n == 0 || c.n >= n { return None; }
    proof { lemma_all_ext(a0, a1, cs@); }
    let y = match joined(a, cs, from + 1, n - c.n) { Some(y) => y, None => return None };
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let k = c.n as u64;
    let ghost a3 = *a;
    let mk = crate::tv_term::op_x(Op::Shr, u64::MAX, 64 - 8 * k);
    let lo = bin_c(a, Op::And, t, mk, 8);
    let ghost a4 = *a;
    let hi = bin_c(a, Op::Shl, y, 8 * k, 8);
    let ghost a5 = *a;
    let r = bin(a, Op::Or, lo, hi, 8);
    proof {
        lemma_ext(a2, a3); lemma_ext(a3, a4); lemma_ext(a4, a5); lemma_ext(a5, *a);
        lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a0, a4, a5); lemma_ext_trans(a0, a5, *a);
        lemma_in_skip(a0.ns@, cs@, from + 1);
        lemma_all_ext(a0, a1, cf.drop_first());
        lemma_ck_ext(a0, a1, c);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cf, bs) && bs.len() == n implies ints(bs, val(a.ns@, q, r)) by {
            assert(cks_ok(v, a0.ns@, q, cf.drop_first(), bs.skip(c.n as int)));
            assert(cks_ok(v, a1.ns@, q, cf.drop_first(), bs.skip(c.n as int)));
            lemma_glue(v, a1.ns@, a1.ns@, q, c, t, val(a2.ns@, q, y), bs);
        }
    }
    Some(r)
}

/// The number that bytes of a word hold.
pub proof fn lemma_ints_dec(bs: Seq<AB>, w: u64)
    requires ints(bs, w), bs.len() <= 8, dec(bs) is Some,
    ensures dec(bs) == Some(w as nat % pow2(8 * bs.len())), forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is By,
    decreases bs.len(),
{
    lemma2_to64();
    if bs.len() > 0 {
        let (d, u) = (bs.drop_first(), w / 256);
        let k = (8 * (bs.len() - 1)) as nat;
        assert(bs[0] is Un || bs[0] == AB::By(byte_of(w, 0), None));
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] is Un || d[i] == AB::By(byte_of(u, i), None) by { assert(bs[i + 1] is Un || bs[i + 1] == AB::By(byte_of(w, i + 1), None)); }
        lemma_ints_dec(d, u);
        lemma_pow2_adds(8, k);
        lemma_pow2_pos(k);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(w as int, 256, pow2(k) as int);
        assert forall|i: int| 0 <= i < bs.len() implies (#[trigger] bs[i]) is By by { if i > 0 { assert(d[i - 1] is By); } }
    } else { assert(w as nat % 1 == 0); }
}

pub open spec fn n_scalar(n: usize) -> bool { n == 1 || n == 2 || n == 4 || n == 8 }

/// The number in the `n` bytes of `cs`, if they are all there.
pub fn number(a: &mut Arena, cs: &Vec<Ck>, n: usize) -> (r: Option<usize>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> n_scalar(n) && final(a).has(t) && forall|v: Vw, q: Rho, bs: Seq<AB>|
            #[trigger] cks_ok(v, old(a).ns@, q, cs@, bs) && bs.len() == n ==> (dec(bs) matches Some(x) ==> x == val(final(a).ns@, q, t)),
{
    if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    let ghost a0 = *a;
    let t = match joined(a, cs, 0, n) { Some(t) => t, None => return None };
    let ghost a1 = *a;
    let r = match as_const(a, t) {
        Some(c) => {
            assert(c & 0xff == c % 0x100 && c & 0xffff == c % 0x1_0000 && c & 0xffff_ffff == c % 0x1_0000_0000 && c & 0xffff_ffff_ffff_ffff == c) by (bit_vector);
            proof { vstd::arithmetic::div_mod::lemma_small_mod(c as nat, 0x1_0000_0000_0000_0000); }
            konst(a, c & mask_of(n as u8))
        },
        None => low(a, n as u8, t),
    };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert(cs@.skip(0) =~= cs@);
        lemma2_to64();
        assert(pow2(8 * n as nat) == bmod(n as u8));
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) && bs.len() == n implies (dec(bs) matches Some(x) ==> x == val(a.ns@, q, r)) by {
            if dec(bs) is Some { lemma_ints_dec(bs, val(a1.ns@, q, t)); }
        }
    }
    Some(r)
}

/// What eight bytes are as a pointer: the machine's word, or a private object and an offset.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum PK { Word(usize), Own { ob: usize, off: usize } }

/// The pointer `p` is `k`.
pub open spec fn pk_ok(v: Vw, ns: Seq<Node>, q: Rho, k: PK, p: PV) -> bool {
    match k {
        PK::Word(t) => ptr_rep(v.kn, v.mem, v.l, p, val(ns, q, t) as nat),
        PK::Own { ob, off } => ob < v.ob.len() && v.ob[ob as int] < v.mem.objs.len() && (p.prov matches Some(Prov::Obj { id, .. }) && id == v.ob[ob as int])
            && p.addr == v.mem.objs[v.ob[ob as int] as int].addr + val(ns, q, off),
    }
}

pub proof fn lemma_word_rd(w: u64)
    ensures rd_le(|i: int| byte_of(w, i), 0, 8) == w,
{
    crate::tv_entry_sig::lemma_reg_le(w, 8, 8, 0);
    crate::tv_entry_sig::lemma_rd_shift(crate::abi_pass::reg_rd(8, w, 8, 0), |i: int| byte_of(w, i), 0, 0, 8);
    vstd::arithmetic::div_mod::lemma_small_mod(w as nat, bmod(8));
}

/// The bytes have one provenance, or none has any: no part of a pointer is among them. Of others `eff_abi::byte_rep` claims nothing, and
/// `sem_eff::dec_pv` still reads an address from them; who uses `pointer` must show this (docs/x86/bytes.md §1, open).
pub open spec fn one_prov(bs: Seq<AB>) -> bool { forall|i: int, j: int| 0 <= i < bs.len() && 0 <= j < bs.len() && bs[i] is By && bs[j] is By ==> (#[trigger] bs[i])->By_1 == (#[trigger] bs[j])->By_1 }

/// A word chunk is its pointer.
pub proof fn lemma_word_ptr(v: Vw, bs: Seq<AB>, w: u64)
    requires bs.len() == 8, one_prov(bs), bytes_rep(v.kn, v.mem, v.l, bs, 0, |i: int| byte_of(w, i)),
    ensures dec_pv(bs) matches Some(p) ==> ptr_rep(v.kn, v.mem, v.l, p, w as nat),
{
    let rd = |i: int| byte_of(w, i);
    if let Some(p) = dec_pv(bs) {
        ctmir::sem_eff_agree_b::lemma_dec(bs);
        assert(bs.subrange(0, 8) =~= bs);
        lemma_word_rd(w);
        if p.prov is Some {
            assert(byte_rep(v.kn, v.mem, v.l, bs, 0, 0, rd));
            assert(bs[0] == AB::By(bs[0]->By_0, p.prov));
        } else {
            assert(bs[0] is By && forall|i: int| 0 <= i < 8 ==> (#[trigger] bs[i])->By_1 == bs[0]->By_1);
            assert(bs[0]->By_1 is None);
            assert forall|i: int| 0 <= i < 8 implies #[trigger] bs[i] is Un || bs[i] == AB::By(byte_of(w, i), None) by { assert(byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd)); assert(i - i % 8 == 0); }
            lemma_ints_dec(bs, w);
            lemma2_to64();
            vstd::arithmetic::div_mod::lemma_small_mod(w as nat, bmod(8));
        }
    }
}

/// Bytes with the same numbers are the same number.
proof fn lemma_dec_same(b: Seq<AB>, z: Seq<AB>)
    requires b.len() == z.len(), forall|i: int| 0 <= i < b.len() ==> kept1(b[i], #[trigger] z[i]),
    ensures dec(z) is Some ==> dec(b) == dec(z),
    decreases b.len(),
{
    if b.len() > 0 {
        assert(kept1(b[0], z[0]));
        assert forall|i: int| 0 <= i < b.len() - 1 implies kept1(b.drop_first()[i], #[trigger] z.drop_first()[i]) by { assert(kept1(b[i + 1], z[i + 1])); }
        lemma_dec_same(b.drop_first(), z.drop_first());
    }
}

/// The address of the pointer `b` as a number.
pub proof fn lemma_nil(v: Vw, b: Seq<AB>, z: Seq<AB>, w: u64)
    requires
        b.len() == 8, z.len() == 8, forall|i: int| 0 <= i < 8 ==> kept1(b[i], #[trigger] z[i]), forall|i: int| 0 <= i < 8 ==> !has_prov(#[trigger] z[i]),
        one_prov(b), bytes_rep(v.kn, v.mem, v.l, b, 0, |i: int| byte_of(w, i)),
    ensures nil_as(z, w),
{
    lemma_word_ptr(v, b, w);
    lemma_dec_same(b, z);
}

/// What a typed copy leaves of it.
pub proof fn lemma_nil_kept(b: Seq<AB>, z: Seq<AB>, w: u64)
    requires b.len() == z.len(), nil_as(b, w), forall|i: int| 0 <= i < b.len() ==> kept1(b[i], #[trigger] z[i]),
    ensures nil_as(z, w),
{
    lemma_dec_same(b, z);
    assert forall|i: int| 0 <= i < z.len() implies !has_prov(#[trigger] z[i]) by { assert(!has_prov(b[i])); }
}

/// The pointer in the eight bytes of `cs`, if they are all there. `None`: they are not one chunk.
pub fn pointer(a: &Arena, cs: &Vec<Ck>) -> (r: Option<PK>)
    requires a.wf(), cks_in(a.ns@, cs@),
    ensures r matches Some(k) ==> (match k { PK::Word(t) => a.has(t), PK::Own { off, .. } => a.has(off) })
        && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a.ns@, q, cs@, bs) && one_prov(bs) ==> (dec_pv(bs) matches Some(p) ==> pk_ok(v, a.ns@, q, k, p)),
{
    if cs.len() != 1 || cs[0].n != 8 { return None; }
    let c = cs[0];
    let k = match c.k { CK::Un | CK::Any | CK::Nil(_) => return None, CK::Int(t) | CK::Word(t) => PK::Word(t), CK::Own { ob, off } => PK::Own { ob, off } };
    proof {
        assert(ck_in(a.ns@, cs@[0]));
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a.ns@, q, cs@, bs) && one_prov(bs) implies (dec_pv(bs) matches Some(p) ==> pk_ok(v, a.ns@, q, k, p)) by {
            assert(cks_ok(v, a.ns@, q, cs@.drop_first(), bs.skip(8)));
            assert(cs@.drop_first().len() == 0);
            assert(bs.take(8) =~= bs);
            match c.k {
                CK::Word(t) => lemma_word_ptr(v, bs, val(a.ns@, q, t)),
                CK::Int(t) => if dec_pv(bs) is Some {
                    let w = val(a.ns@, q, t);
                    lemma_ints_dec(bs, w);
                    lemma2_to64();
                    vstd::arithmetic::div_mod::lemma_small_mod(w as nat, bmod(8));
                },
                _ => {},
            }
        }
    }
    Some(k)
}

} // verus!
