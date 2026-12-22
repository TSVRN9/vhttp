//! `contract::Repr` for tuples, arrays, slices, `Option`, `Result`, `Box`, `Vec` and signed integers, and `contract::Args` for longer
//! lists. Part of the trusted statement, as `contract`. A struct of the program gets its instance from `fld` and `all_apart` the same way.
use crate::contract::*;
use crate::mir::*;
use crate::sem::{is_mut_ref, rigid};
use crate::sem_eff::*;
use crate::sem_eff_agree::rg_offs;
use crate::sem_eff_ev::split_ptr;
use crate::sem_eff_ty::*;
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ parts of a value

/// `v` has as many bytes as its type.
pub open spec fn whole(m: MirCrate, v: EV) -> bool { szal(m, v.ty) matches Some((n, _)) && v.bs.len() == n }

/// Field `i` of `v`: of its variant `var`, or of a tuple or struct.
pub open spec fn fld(m: MirCrate, v: EV, var: Option<nat>, i: nat) -> Option<EV> {
    match (fld_tys(m, v.ty, match var { Some(k) => k, None => 0 }), rg_offs(m, v.ty, var)) {
        (Some(ts), Some(os)) => if i < ts.len() {
            match (szal(m, ts[i as int]), off_at(os, i)) {
                (Some((n, _)), Some(off)) => if off + n <= v.bs.len() { Some(EV { ty: ts[i as int], bs: part(v.bs, off, n) }) } else { None },
                _ => None,
            }
        } else { None },
        _ => None,
    }
}

/// The field at the end of a path through structs.
pub open spec fn path(m: MirCrate, v: EV, p: Seq<nat>) -> Option<EV>
    decreases p.len(),
{
    if p.len() == 0 { Some(v) } else { match fld(m, v, None, p[0]) { Some(x) => path(m, x, p.drop_first()), None => None } }
}

/// Element `i` of the array or slice of type `t` whose bytes are `bs`.
pub open spec fn nth(m: MirCrate, t: Ty, bs: Seq<AB>, i: int) -> EV { EV { ty: elem(m, t)->Some_0.0, bs: part(bs, (i * elem(m, t)->Some_0.1) as nat, elem(m, t)->Some_0.1) } }

pub open spec fn apart_all(n: nat, f: spec_fn(int) -> Foot) -> bool { forall|i: int, j: int| 0 <= i < j < n ==> apart2(#[trigger] f(i), #[trigger] f(j)) }

pub open spec fn join_all(n: nat, f: spec_fn(int) -> Foot) -> Foot {
    Foot { ex: ISet::new(|x: (nat, nat)| exists|i: int| 0 <= i < n && (#[trigger] f(i)).ex.contains(x)), sh: ISet::new(|x: (nat, nat)| exists|i: int| 0 <= i < n && (#[trigger] f(i)).sh.contains(x)) }
}

/// The elements `xs` of the array or slice of type `t` with bytes `bs`.
pub open spec fn elems<T: Repr>(xs: Seq<T>, m: MirCrate, s: At, t: Ty, bs: Seq<AB>) -> bool {
    &&& elem(m, t) matches Some((_, z)) && bs.len() == xs.len() * z
    &&& forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).holds(m, s, nth(m, t, bs, i))
    &&& apart_all(xs.len(), elem_foot(xs, m, s, t, bs))
}

pub open spec fn elem_foot<T: Repr>(xs: Seq<T>, m: MirCrate, s: At, t: Ty, bs: Seq<AB>) -> spec_fn(int) -> Foot { |i: int| xs[i].foot(m, s, nth(m, t, bs, i)) }

pub open spec fn now_all<T: Repr>(xs: Seq<T>, ys: Seq<T>) -> bool { xs.len() == ys.len() && forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).now(#[trigger] ys[i]) }

// ------------------------------------------------------------------ signed integers

macro_rules! repr_signed {
    ($($t:ty, $c:expr, $u:ty;)*) => { $( verus! {
impl Repr for $t {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { int_at(m, v, $c, (self as $u) as nat) }

    open spec fn now(self, o: Self) -> bool { self == o }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { no_foot() }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}
    } )* };
}

repr_signed! { i8, CTy::I8, u8; i16, CTy::I16, u16; i32, CTy::I32, u32; i64, CTy::I64, u64; i128, CTy::I128, u128; isize, CTy::Isize, usize; }

// ------------------------------------------------------------------ products and sums

impl<A: Repr, B: Repr> Repr for (A, B) {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        whole(m, v) && match (fld(m, v, None, 0), fld(m, v, None, 1)) {
            (Some(x), Some(y)) => self.0.holds(m, s, x) && self.1.holds(m, s, y) && apart2(self.0.foot(m, s, x), self.1.foot(m, s, y)),
            _ => false,
        }
    }

    open spec fn now(self, o: Self) -> bool { self.0.now(o.0) && self.1.now(o.1) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { join(self.0.foot(m, s, fld(m, v, None, 0)->Some_0), self.1.foot(m, s, fld(m, v, None, 1)->Some_0)) }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { self.0.left(m, s, fld(m, v, None, 0)->Some_0) && self.1.left(m, s, fld(m, v, None, 1)->Some_0) }
}

impl<A: Repr, B: Repr, C: Repr> Repr for (A, B, C) {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        whole(m, v) && match (fld(m, v, None, 0), fld(m, v, None, 1), fld(m, v, None, 2)) {
            (Some(x), Some(y), Some(z)) => {
                let (f, g, h) = (self.0.foot(m, s, x), self.1.foot(m, s, y), self.2.foot(m, s, z));
                self.0.holds(m, s, x) && self.1.holds(m, s, y) && self.2.holds(m, s, z) && apart2(f, g) && apart2(f, h) && apart2(g, h)
            },
            _ => false,
        }
    }

    open spec fn now(self, o: Self) -> bool { self.0.now(o.0) && self.1.now(o.1) && self.2.now(o.2) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot {
        join(join(self.0.foot(m, s, fld(m, v, None, 0)->Some_0), self.1.foot(m, s, fld(m, v, None, 1)->Some_0)), self.2.foot(m, s, fld(m, v, None, 2)->Some_0))
    }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool {
        self.0.left(m, s, fld(m, v, None, 0)->Some_0) && self.1.left(m, s, fld(m, v, None, 1)->Some_0) && self.2.left(m, s, fld(m, v, None, 2)->Some_0)
    }
}

/// `v` is of an enum and holds variant `k`.
pub open spec fn of_var(m: MirCrate, v: EV, k: nat) -> bool { whole(m, v) && active(m, v.ty, v.bs) == Ok::<nat, Er>(k) }

/// What the one field of variant `k` is.
pub open spec fn payload<T: Repr>(x: T, m: MirCrate, s: At, v: EV, k: nat) -> bool { of_var(m, v, k) && (fld(m, v, Some(k), 0) matches Some(y) && x.holds(m, s, y)) }

impl<T: Repr> Repr for Option<T> {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { match self { None => of_var(m, v, 0), Some(x) => payload(x, m, s, v, 1) } }

    open spec fn now(self, o: Self) -> bool { match (self, o) { (Some(x), Some(y)) => x.now(y), (None, None) => true, _ => false } }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { match self { None => no_foot(), Some(x) => x.foot(m, s, fld(m, v, Some(1), 0)->Some_0) } }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { match self { None => true, Some(x) => x.left(m, s, fld(m, v, Some(1), 0)->Some_0) } }
}

impl<T: Repr, E: Repr> Repr for Result<T, E> {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { match self { Ok(x) => payload(x, m, s, v, 0), Err(e) => payload(e, m, s, v, 1) } }

    open spec fn now(self, o: Self) -> bool { match (self, o) { (Ok(x), Ok(y)) => x.now(y), (Err(x), Err(y)) => x.now(y), _ => false } }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot {
        match self { Ok(x) => x.foot(m, s, fld(m, v, Some(0), 0)->Some_0), Err(e) => e.foot(m, s, fld(m, v, Some(1), 0)->Some_0) }
    }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool {
        match self { Ok(x) => x.left(m, s, fld(m, v, Some(0), 0)->Some_0), Err(e) => e.left(m, s, fld(m, v, Some(1), 0)->Some_0) }
    }
}

impl<T: Repr, const N: usize> Repr for [T; N] {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { whole(m, v) && arr_len(m, v.ty) == Some(N as nat) && elems(self@, m, s, v.ty, v.bs) }

    open spec fn now(self, o: Self) -> bool { now_all(self@, o@) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { join_all(N as nat, elem_foot(self@, m, s, v.ty, v.bs)) }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { forall|i: int| 0 <= i < N ==> (#[trigger] self@[i]).left(m, s, nth(m, v.ty, v.bs, i)) }
}

// ------------------------------------------------------------------ slices

/// `v` is a reference of mutability `mu` to `n` elements that are there: the slice's type, where it starts, and its size in bytes.
pub open spec fn slice_at(m: MirCrate, s: At, v: EV, mu: Mutability, n: nat) -> Option<(Ty, PV, nat)> {
    match (rigid(m, v.ty), split_ptr(v.bs)) {
        (Some(RigidTy::Ref(_, q, k)), Ok((p, Some(d)))) => match (elem(m, q), al_of(m, q)) {
            (Some((_, z)), Some(al)) => if k == mu && rigid(m, q)->Some_0 is Slice && v.bs == enc_pv(p) + enc(n, 8, None) && d.addr == n && n * z <= isize::MAX
                && there(s.mem, p, n * z, al) && fresh(m, s.mem, p, n * z, mu) { Some((q, p, n * z)) } else { None },
            _ => None,
        },
        _ => None,
    }
}

pub open spec fn slice_foot<T: Repr>(xs: Seq<T>, m: MirCrate, s: At, v: EV, mu: Mutability) -> Foot {
    let (q, p, n) = slice_at(m, s, v, mu, xs.len())->Some_0;
    let (own, f) = (span(p, s.mem, n), join_all(xs.len(), elem_foot(xs, m, s, q, bytes_at(s.mem, p, n))));
    if mu is Mut { Foot { ex: own.union(f.ex), sh: f.sh } } else { Foot { ex: ISet::empty(), sh: own.union(f.ex).union(f.sh) } }
}

pub open spec fn slice_holds<T: Repr>(xs: Seq<T>, m: MirCrate, s: At, v: EV, mu: Mutability) -> bool {
    slice_at(m, s, v, mu, xs.len()) matches Some((q, p, n)) && elems(xs, m, s, q, bytes_at(s.mem, p, n))
}

impl<T: Repr> Repr for &[T] {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool { slice_holds(self@, m, s, v, Mutability::Not) }

    open spec fn now(self, o: Self) -> bool { now_all(self@, o@) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { slice_foot(self@, m, s, v, Mutability::Not) }

    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

impl<T: Repr> Repr for &mut [T] {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        slice_holds(self@, m, s, v, Mutability::Mut) && {
            let (q, p, n) = slice_at(m, s, v, Mutability::Mut, self@.len())->Some_0;
            let (own, f) = (span(p, s.mem, n), join_all(self@.len(), elem_foot(self@, m, s, q, bytes_at(s.mem, p, n))));
            (target(s.mem, p, n) matches Some((id, _)) ==> s.mem.objs[id as int].wr) && own.disjoint(f.ex) && own.disjoint(f.sh)
        }
    }

    open spec fn now(self, o: Self) -> bool { now_all(self@, o@) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot { slice_foot(self@, m, s, v, Mutability::Mut) }

    #[verifier::prophetic]
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { slice_holds(final(self)@, m, s, v, Mutability::Mut) }
}

// ------------------------------------------------------------------ the heap

/// `v` points to the start of a live heap object of `n` bytes aligned to `al`, its own; or `n` is 0 and there is none.
pub open spec fn owns(m: MirCrate, mem: Mem, v: EV, n: nat, al: nat) -> bool {
    dec_pv(v.bs) matches Some(p) && v.bs == enc_pv(p) && p.addr > 0 && al > 0 && p.addr % al == 0 && fresh(m, mem, p, n, Mutability::Mut)
        && (n > 0 ==> (target(mem, p, n) matches Some((id, off)) && off == 0 && {
            let o = mem.objs[id as int];
            o.kind is Heap && o.size == n && o.align == al && o.wr
        }))
}

/// `Box { 0: Unique { pointer: NonNull { pointer } } }`.
pub open spec fn box_ptr(m: MirCrate, v: EV) -> Option<EV> { path(m, v, seq![0, 0, 0]) }

pub open spec fn arg0(m: MirCrate, t: Ty) -> Option<Ty> {
    match rigid(m, t) { Some(RigidTy::Adt(_, g)) => if g.0@.len() > 0 && g.0@[0] is Type { Some(g.0@[0]->Type_0) } else { None }, _ => None }
}

pub open spec fn box_cell(m: MirCrate, mem: Mem, v: EV) -> EV { cell(m, mem, arg0(m, v.ty)->Some_0, dec_pv(box_ptr(m, v)->Some_0.bs)->Some_0) }

impl<T: Repr> Repr for Box<T> {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        &&& whole(m, v) && box_ptr(m, v) is Some && arg0(m, v.ty) is Some && szal(m, arg0(m, v.ty)->Some_0) is Some
        &&& { let (n, al) = szal(m, arg0(m, v.ty)->Some_0)->Some_0; let f = (*self).foot(m, s, box_cell(m, s.mem, v)); let own = span(dec_pv(box_ptr(m, v)->Some_0.bs)->Some_0, s.mem, n);
            owns(m, s.mem, box_ptr(m, v)->Some_0, n, al) && (*self).holds(m, s, box_cell(m, s.mem, v)) && own.disjoint(f.ex) && own.disjoint(f.sh) }
    }

    open spec fn now(self, o: Self) -> bool { (*self).now(*o) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot {
        let f = (*self).foot(m, s, box_cell(m, s.mem, v));
        Foot { ex: span(dec_pv(box_ptr(m, v)->Some_0.bs)->Some_0, s.mem, szal(m, arg0(m, v.ty)->Some_0)->Some_0.0).union(f.ex), sh: f.sh }
    }

    /// Moved into the call: what its `&mut`s end with is not known.
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

/// The parts of `Vec { buf: RawVec { inner: RawVecInner { ptr: Unique, cap: UsizeNoHighBit, .. }, .. }, len }`: pointer, capacity, length.
pub open spec fn vec_parts(m: MirCrate, v: EV) -> Option<(EV, nat, nat)> {
    match (path(m, v, seq![0, 0, 0, 0, 0]), path(m, v, seq![0, 0, 1, 0]), path(m, v, seq![1])) {
        (Some(p), Some(c), Some(l)) => match (dec(c.bs), dec(l.bs)) {
            (Some(c1), Some(l1)) => if c.bs == enc(c1, 8, None) && l.bs == enc(l1, 8, None) { Some((p, c1, l1)) } else { None },
            _ => None,
        },
        _ => None,
    }
}

/// Element `i` of a `Vec` of `q` that starts at `p`.
pub open spec fn vec_nth(m: MirCrate, mem: Mem, q: Ty, p: PV, i: int) -> EV { cell(m, mem, q, PV { addr: (p.addr + i * szal(m, q)->Some_0.0) as nat, prov: p.prov }) }

pub open spec fn vec_foot<T: Repr>(xs: Seq<T>, m: MirCrate, s: At, q: Ty, p: PV) -> spec_fn(int) -> Foot { |i: int| xs[i].foot(m, s, vec_nth(m, s.mem, q, p, i)) }

impl<T: Repr> Repr for Vec<T> {
    open spec fn holds(self, m: MirCrate, s: At, v: EV) -> bool {
        &&& whole(m, v) && vec_parts(m, v) is Some && arg0(m, v.ty) is Some && szal(m, arg0(m, v.ty)->Some_0) is Some
        &&& {
            let ((pv, c, l), q) = (vec_parts(m, v)->Some_0, arg0(m, v.ty)->Some_0);
            let ((z, al), p) = (szal(m, q)->Some_0, dec_pv(pv.bs)->Some_0);
            let (own, f) = (span(p, s.mem, c * z), join_all(l, vec_foot(self@, m, s, q, p)));
            &&& l == self@.len() && c <= isize::MAX && c * z <= isize::MAX && (z > 0 ==> l <= c)
            &&& owns(m, s.mem, pv, c * z, al)
            &&& forall|i: int| 0 <= i < l ==> (#[trigger] self@[i]).holds(m, s, vec_nth(m, s.mem, q, p, i))
            &&& apart_all(l, vec_foot(self@, m, s, q, p)) && own.disjoint(f.ex) && own.disjoint(f.sh)
        }
    }

    open spec fn now(self, o: Self) -> bool { now_all(self@, o@) }

    open spec fn foot(self, m: MirCrate, s: At, v: EV) -> Foot {
        let ((pv, c, l), q) = (vec_parts(m, v)->Some_0, arg0(m, v.ty)->Some_0);
        let (p, f) = (dec_pv(pv.bs)->Some_0, join_all(l, vec_foot(self@, m, s, q, dec_pv(pv.bs)->Some_0)));
        Foot { ex: span(p, s.mem, c * szal(m, q)->Some_0.0).union(f.ex), sh: f.sh }
    }

    /// As for a `Box`.
    open spec fn left(self, m: MirCrate, s: At, v: EV) -> bool { true }
}

// ------------------------------------------------------------------ longer argument lists

pub open spec fn apart_seq(fs: Seq<Foot>) -> bool { forall|i: int, j: int| 0 <= i < j < fs.len() ==> apart2(#[trigger] fs[i], #[trigger] fs[j]) }

macro_rules! args {
    ($n:expr; $($t:ident $i:tt),*) => { verus! {
impl<$($t: Repr),*> Args for ($($t),*) {
    open spec fn all_hold(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { vs.len() == $n $(&& self.$i.holds(m, s, vs[$i]))* }

    open spec fn all_now(self, o: Self) -> bool { true $(&& self.$i.now(o.$i))* }

    open spec fn apart(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { apart_seq(seq![$(self.$i.foot(m, s, vs[$i])),*]) }

    open spec fn reach(self, m: MirCrate, s: At, vs: Seq<EV>) -> Foot { let fs = seq![$(self.$i.foot(m, s, vs[$i])),*]; join_all(fs.len(), |i: int| fs[i]) }

    #[verifier::prophetic]
    open spec fn all_left(self, m: MirCrate, s: At, vs: Seq<EV>) -> bool { true $(&& self.$i.left(m, s, vs[$i]))* }
}
    } };
}

args! { 3; A 0, B 1, C 2 }
args! { 4; A 0, B 1, C 2, D 3 }
args! { 5; A 0, B 1, C 2, D 3, E 4 }
args! { 6; A 0, B 1, C 2, D 3, E 4, F 5 }
args! { 7; A 0, B 1, C 2, D 3, E 4, F 5, G 6 }
args! { 8; A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7 }

} // verus!
