//! **The caller's side of `zeroext`** (`abi_pass::extended`), for a row that calls: of the words it passes, those that rustc marks have bits 8 to
//! 31 clear on every state of the path. The psABI does not promise it, so a caller that does not extend is refused here.
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::*;
use crate::tv_lows::range_le;
use crate::tv_mode::{x_jget, x_strip};
#[cfg(verus_keep_ghost)]
use crate::tv_step_src::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::eval_tab::{t_layout, t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::json::{bytes_eq, Json};
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use vstd::prelude::*;

verus! {

pub fn x_flag_scalar(s: &Json) -> (r: bool)
    ensures r == flag_scalar(*s),
{
    let x = match x_jget(s, b"Initialized") { Some(x) => x, None => return false };
    let (r, v) = match (x_jget(x, b"valid_range"), x_jget(x, b"value")) { (Some(r), Some(v)) => (r, v), _ => return false };
    let i = match x_jget(v, b"Int") { Some(i) => i, None => return false };
    let l = match x_jget(i, b"length") { Some(Json::Str(l)) => l, _ => return false };
    bytes_eq(l.as_slice(), b"I8") && matches!(x_jget(i, b"signed"), Some(Json::Bool(false)))
        && matches!(x_jget(r, b"start"), Some(Json::Num(false, 0))) && matches!(x_jget(r, b"end"), Some(Json::Num(false, 1)))
}

pub fn x_ext_words(m: &MirCrate, tb: &Tabs, t: Ty) -> (r: (bool, bool))
    requires tabs_ok(*m, *tb),
    ensures r == ext_words(*m, t),
{
    hide(flag_scalar);
    let t = x_strip(m, tb, t);
    match t_rigid(m, tb, t) {
        Some(RigidTy::Bool) => (true, false),
        Some(RigidTy::Tuple(_)) | Some(RigidTy::Adt(_, _)) => match t_layout(m, tb, t) {
            Some(l) => match x_jget(&l.abi, b"Scalar") {
                Some(s) => (x_flag_scalar(s), false),
                None => match x_jget(&l.abi, b"ScalarPair") {
                    Some(Json::Arr(v)) => if v.len() == 2 { (x_flag_scalar(&v[0]), x_flag_scalar(&v[1])) } else { (false, false) },
                    _ => (false, false),
                },
            },
            None => (false, false),
        },
        _ => (false, false),
    }
}

/// Under the facts, the word has bits 8 to 31 clear.
pub fn zext8_x(a: &mut Arena, fs: &Vec<Fact>, x: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> zext8(#[trigger] val(old(a).ns@, q, x)),
{
    let ghost a0 = *a;
    let l = low(a, 4, x);
    proof { lemma_facts_ext(a0, *a, fs@); }
    let r = range_le(a, fs, l).1 < 0x100;
    proof {
        if r {
            assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies zext8(#[trigger] val(a0.ns@, q, x)) by {
                assert(facts_ok(a.ns@, q, fs@));
                assert(val(a.ns@, q, l) == val(a0.ns@, q, x) as nat % bmod(4));
            }
        }
    }
    r
}

/// **An argument of type `t`, passed as the words `x0` and `x1`, is `extended`** on every state the facts describe.
pub fn extended_x(m: &MirCrate, tb: &Tabs, t: Ty, a: &mut Arena, fs: &Vec<Fact>, x0: usize, x1: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), old(a).wf(), old(a).has(x0), old(a).has(x1), facts_in(old(a).ns@, fs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> extended(*m, t, val(old(a).ns@, q, x0), val(old(a).ns@, q, x1)),
{
    hide(ext_words);
    hide(zext8);
    let ghost a0 = *a;
    let (e0, e1) = x_ext_words(m, tb, t);
    let r0 = !e0 || zext8_x(a, fs, x0);
    let ghost a1 = *a;
    proof { assert(ext(a0, a1)); lemma_facts_ext(a0, a1, fs@); }
    let r1 = !e1 || zext8_x(a, fs, x1);
    proof {
        assert(ext(a1, *a));
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a0, a1);
        if r0 && r1 {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies extended(*m, t, val(a0.ns@, q, x0), val(a0.ns@, q, x1)) by {
                assert(facts_ok(a1.ns@, q, fs@));
                assert(val(a1.ns@, q, x1) == val(a0.ns@, q, x1));
                if e0 { assert(zext8(val(a0.ns@, q, x0))); }
                if e1 { assert(zext8(val(a1.ns@, q, x1))); }
            }
        }
    }
    r0 && r1
}

} // verus!
