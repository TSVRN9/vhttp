//! Exec twins of `abi_val::size_of` and `abi_pass`'s modes, for `tv`. Each answers `Some` only with the spec's answer.
use crate::abi_pass::Mode;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::tv_mir_int::width;
use ctmir::eval_tab::{t_const_usize, t_int_ty, t_layout, t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::json::{bytes_eq, Json};
#[cfg(verus_keep_ghost)]
use ctmir::look::lemma_find_spec;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use vstd::prelude::*;

verus! {

pub fn x_jget<'a>(j: &'a Json, key: &[u8]) -> (r: Option<&'a Json>)
    ensures match r { Some(x) => jget(*j, key@) == Some(*x), None => jget(*j, key@) is None },
{
    let v = match j { Json::Obj(v) => v, _ => return None };
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), *j == Json::Obj(*v), forall|i: int| 0 <= i < k ==> (#[trigger] v@[i]).0@ != key@,
        decreases v@.len() - k,
    {
        if bytes_eq(v[k].0.as_slice(), key) {
            broadcast use lemma_find_spec;
            return Some(&v[k].1);
        }
        k += 1;
    }
    broadcast use lemma_find_spec;
    None
}

pub fn x_strip(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: Ty)
    requires tabs_ok(*m, *tb),
    ensures r == strip_pat(*m, t),
{
    match t_rigid(m, tb, t) { Some(RigidTy::Pat(b, _)) => *b, _ => t }
}

pub fn x_prim_size(s: &Json) -> (r: Option<usize>)
    ensures r matches Some(n) ==> prim_size(*s) == Some(n as nat) && (n == 1 || n == 2 || n == 4 || n == 8 || n == 16),
{
    let x = match x_jget(s, b"Initialized") { Some(x) => x, None => match x_jget(s, b"Union") { Some(x) => x, None => return None } };
    let v = match x_jget(x, b"value") { Some(v) => v, None => return None };
    match x_jget(v, b"Int") {
        Some(i) => match x_jget(i, b"length") {
            Some(Json::Str(l)) => {
                let l = l.as_slice();
                if bytes_eq(l, b"I8") { Some(1) } else if bytes_eq(l, b"I16") { Some(2) } else if bytes_eq(l, b"I32") { Some(4) }
                else if bytes_eq(l, b"I64") { Some(8) } else if bytes_eq(l, b"I128") { Some(16) } else { None }
            },
            _ => None,
        },
        None => if x_jget(v, b"Pointer").is_some() { Some(8) } else { None },
    }
}

pub fn x_fat(m: &MirCrate, tb: &Tabs, p: Ty) -> (r: Option<bool>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(w) ==> fat(*m, p) == Some(w),
{
    let p = x_strip(m, tb, p);
    match t_rigid(m, tb, p) {
        Some(r) => match r {
            RigidTy::Slice(_) | RigidTy::Str => Some(true),
            RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Array(_, _) | RigidTy::Ref(_, _, _) => Some(false),
            RigidTy::Tuple(ts) if ts.len() == 0 => Some(false),
            RigidTy::Tuple(_) | RigidTy::Adt(_, _) => match t_layout(m, tb, p) {
                Some(l) => match x_jget(&l.abi, b"Aggregate") {
                    Some(a) => match x_jget(a, b"sized") { Some(Json::Bool(true)) => Some(false), _ => None },
                    None => Some(false),
                },
                None => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// `size_of` at fuel `f`.
pub fn x_size(m: &MirCrate, tb: &Tabs, t: Ty, f: usize) -> (r: Option<usize>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(z) ==> size_of(*m, t, f as nat) == Some(z as nat),
    decreases f,
{
    if f == 0 { return None; }
    let t = x_strip(m, tb, t);
    if let Some(it) = t_int_ty(m, tb, t) {
        return match width(&it) { Some(w) => Some(if w == 1 { 1 } else { (w / 8) as usize }), None => None };
    }
    match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, p, _)) => match x_fat(m, tb, *p) { Some(w) => Some(if w { 16 } else { 8 }), None => None },
        Some(RigidTy::Array(e, c)) => match (x_size(m, tb, *e, f - 1), t_const_usize(m, tb, c.id)) {
            (Some(z), Some(n)) => if z <= 0xffff && n <= 0xffff {
                proof { assert(z * n <= 0xffff * 0xffff) by (nonlinear_arith) requires z <= 0xffff, n <= 0xffff; }
                Some(z * n as usize)
            } else { None },
            _ => None,
        },
        Some(RigidTy::Never) => Some(0),
        Some(RigidTy::Tuple(ts)) if ts.len() == 0 => Some(0),
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Adt(_, _)) => match t_layout(m, tb, t) { Some(l) => Some(l.size.num_bits / 8), None => None },
        _ => None,
    }
}

/// `align_of` at fuel `f`.
pub fn x_align(m: &MirCrate, tb: &Tabs, t: Ty, f: usize) -> (r: Option<usize>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(z) ==> align_of(*m, t, f as nat) == Some(z as nat),
    decreases f,
{
    if f == 0 { return None; }
    let t = x_strip(m, tb, t);
    if let Some(it) = t_int_ty(m, tb, t) {
        return match width(&it) { Some(w) => Some(if w == 1 { 1 } else { (w / 8) as usize }), None => None };
    }
    match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, _, _)) => Some(8),
        Some(RigidTy::Array(e, _)) => x_align(m, tb, *e, f - 1),
        Some(RigidTy::Tuple(ts)) if ts.len() == 0 => Some(1),
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Adt(_, _)) => match t_layout(m, tb, t) { Some(l) => if l.abi_align <= 0xffff { Some(l.abi_align as usize) } else { None }, None => None },
        _ => None,
    }
}

/// A `Mode` whose value is in at most two registers, or in an area of memory.
#[derive(Clone, Copy)]
pub enum RM { Ignore, One(usize), Two(usize, usize, usize), Area }

pub open spec fn mode_of(r: RM) -> Mode {
    match r { RM::Ignore => Mode::Ignore, RM::One(n) => Mode::One(n as nat), RM::Two(a, o, b) => Mode::Two(a as nat, o as nat, b as nat), RM::Area => Mode::Indirect }
}

/// What the modes given here are within.
pub open spec fn rm_ok(r: RM) -> bool {
    match r { RM::One(n) => n <= 8, RM::Two(a, o, b) => a <= o <= 8 && b <= 8, _ => true }
}

fn x_abi_mode(abi: &Json, z: usize) -> (r: Option<RM>)
    ensures r matches Some(x) ==> abi_mode(*abi, z as nat) == Some(mode_of(x)) && rm_ok(x),
{
    if let Some(s) = x_jget(abi, b"Scalar") {
        return match x_prim_size(s) { Some(n) => if n <= 8 { Some(RM::One(n)) } else { None }, None => None };
    }
    if let Some(p) = x_jget(abi, b"ScalarPair") {
        let v = match p { Json::Arr(v) => v, _ => return None };
        if v.len() != 2 { return None; }
        return match (x_prim_size(&v[0]), x_prim_size(&v[1])) {
            (Some(a), Some(b)) => if a <= 8 && b <= 8 {
                let o = if a % b == 0 { a } else { a + b - a % b };
                proof {
                    if a == 1 { assert(1int % 1 == 0 && 1int % 2 == 1 && 1int % 4 == 1 && 1int % 8 == 1); }
                    else if a == 2 { assert(2int % 1 == 0 && 2int % 2 == 0 && 2int % 4 == 2 && 2int % 8 == 2); }
                    else if a == 4 { assert(4int % 1 == 0 && 4int % 2 == 0 && 4int % 4 == 0 && 4int % 8 == 4); }
                    else { assert(8int % 1 == 0 && 8int % 2 == 0 && 8int % 4 == 0 && 8int % 8 == 0); }
                    assert(o == pair_off(a as nat, b as nat));
                }
                Some(RM::Two(a, o, b))
            } else { None },
            _ => None,
        };
    }
    if let Some(a) = x_jget(abi, b"Aggregate") {
        return match x_jget(a, b"sized") { Some(Json::Bool(true)) => Some(if z <= 8 { RM::One(z) } else { RM::Area }), _ => None };
    }
    None
}

/// The mode of a parameter; `tf` is `tfuel(m)`.
pub fn x_pass(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize) -> (r: Option<RM>)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures r matches Some(x) ==> pass_mode(*m, t) == Some(mode_of(x)) && rm_ok(x),
{
    let t = x_strip(m, tb, t);
    let z = match x_size(m, tb, t, tf) { Some(z) => z, None => return None };
    if z == 0 { return Some(RM::Ignore); }
    if let Some(it) = t_int_ty(m, tb, t) {
        return match width(&it) { Some(w) => Some(RM::One(if w == 1 { 1 } else { (w / 8) as usize })), None => None };
    }
    match t_rigid(m, tb, t) {
        Some(RigidTy::Ref(_, _, _)) => Some(if z == 16 { RM::Two(8, 8, 8) } else { RM::One(8) }),
        Some(RigidTy::Array(_, _)) => Some(if z <= 8 { RM::One(z) } else { RM::Area }),
        Some(_) => match t_layout(m, tb, t) { Some(l) => x_abi_mode(&l.abi, z), None => None },
        None => None,
    }
}

/// The mode of a result; `tf` is `tfuel(m)`.
pub fn x_ret_mode(m: &MirCrate, tb: &Tabs, t: Ty, tf: usize) -> (r: Option<RM>)
    requires tabs_ok(*m, *tb), tf == tfuel(*m),
    ensures r matches Some(x) ==> ret_mode(*m, t) == Some(mode_of(x)) && rm_ok(x),
{
    let z = match x_size(m, tb, t, tf) { Some(z) => z, None => return None };
    if z > 16 {
        let vec = match t_layout(m, tb, x_strip(m, tb, t)) { Some(l) => x_jget(&l.abi, b"Vector").is_some(), None => false };
        if !vec { return Some(RM::Area); }
    }
    x_pass(m, tb, t, tf)
}

} // verus!
