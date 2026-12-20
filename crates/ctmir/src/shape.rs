//! The exec check behind `pipeline::shapes_ok` (CTMIR-A1, docs/rca/2026-12-18-ct-secret-shape-public.md): a declared
//! secret's type has no enum of two or more variants (`var_free`), so the CT theorem's `shape_eq` premise makes only
//! its lengths public.
use crate::look::{x_adt_row, x_is_mut_ref, x_rigid, x_tfuel, x_vec_elem};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::pipeline::{param_val_ty, var_free};
use crate::text::put;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
use vstd::prelude::*;

verus! {

/// `var_free` at the given fuel (`r ==> var_free`: rejecting more is sound).
#[verifier::loop_isolation(false)]
pub fn x_var_free(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> var_free(*m, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Str | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_)
        | RigidTy::Closure(_, _) => true,
        RigidTy::Pat(base, _) => x_var_free(m, *base, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), forall|i: int| 0 <= i < k ==> var_free(*m, #[trigger] ts@[i], f as nat),
                decreases ts.len() - k,
            {
                if !x_var_free(m, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Array(e, _) => x_var_free(m, *e, f),
        RigidTy::Slice(e) => x_var_free(m, *e, f),
        RigidTy::Ref(_, p, mu) => matches!(mu, Mutability::Not) && x_var_free(m, *p, f),
        RigidTy::Adt(_, _) => match x_vec_elem(m, t) {
            Some(e) => x_var_free(m, e, f),
            None => match x_adt_row(m, t) {
                Some(a) => {
                    if a.variants.len() > 1 { return false; }
                    if a.variants.len() == 0 { return true; }
                    let fs = &a.variants[0].fields;
                    let mut i: usize = 0;
                    while i < fs.len()
                        invariant a.variants@.len() == 1, *fs == a.variants@[0].fields, i <= fs@.len(),
                            forall|ii: int| 0 <= ii < i ==> var_free(*m, #[trigger] fs@[ii], f as nat),
                        decreases fs.len() - i,
                    {
                        if !x_var_free(m, fs[i], f) { return false; }
                        i += 1;
                    }
                    true
                },
                None => false,
            },
        },
        _ => false,
    }
}

/// `None` when every parameter `d` declares secret and `sh` does not declare `ct::secret_shape_public` has a
/// `var_free` value type; else why not, naming the first that has not.
pub fn shape_err(m: &MirCrate, b: &Body, names: &Vec<Vec<u8>>, d: &Vec<bool>, sh: &Vec<bool>) -> (r: Option<Vec<u8>>)
    requires d@.len() == sh@.len(), d@.len() <= b.arg_count, b.arg_count < b.locals@.len(),
    ensures r is None ==> forall|j: int| 0 <= j < d@.len() && #[trigger] d@[j] && !sh@[j]
        ==> var_free(*m, param_val_ty(*m, *b, j), tfuel(*m)),
{
    let tf = match x_tfuel(m) { Some(f) => f, None => return Some(crate::pipeline::cat(b"too many types", b"")) };
    let mut j: usize = 0;
    while j < d.len()
        invariant j <= d@.len(), d@.len() == sh@.len(), d@.len() <= b.arg_count, b.arg_count < b.locals@.len(),
            tf as nat == tfuel(*m),
            forall|k: int| 0 <= k < j && #[trigger] d@[k] && !sh@[k] ==> var_free(*m, param_val_ty(*m, *b, k), tfuel(*m)),
        decreases d.len() - j,
    {
        if d[j] && !sh[j] {
            let t = b.locals[j + 1].ty;
            let pt = if x_is_mut_ref(m, t) { match x_rigid(m, t) { Some(RigidTy::Ref(_, p, _)) => *p, _ => t } } else { t };
            proof { assert(pt == param_val_ty(*m, *b, j as int)); }
            if !x_var_free(m, pt, tf) {
                let mut e = crate::pipeline::cat(b"parameter ", if j < names.len() { names[j].as_slice() } else { b"?" });
                put(&mut e, b" is ct::secret, but its type has an enum of two or more variants, whose variant the CT claim takes as public: \
                    restructure, or declare it ct::secret_shape_public");
                return Some(e);
            }
        }
        j += 1;
    }
    None
}

} // verus!
