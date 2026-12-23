//! Which secret-labelled fns the shipped program runs outside the CT-ASM roots. `reach`'s walk (`xwalk`) from everything
//! that code outside MIR calls, stopped at the roots: a fn it reaches that carries `#[ct::secret(..)]` runs where no
//! root's certificate covers its machine code. `cover_pipeline`'s report has one line `open <path>` for every such fn
//! (`cover_report_sound`: none is missing), so the hand-written roots cover the shipped secrets as far as the labels go,
//! but for the fns the report names; that the labels name every fn a secret reaches is the secret-reach check's part.
#[allow(unused_imports)]
use crate::e9::*;
#[allow(unused_imports)]
use crate::e9_rec::*;
use crate::json::bytes_eq;
#[allow(unused_imports)]
use crate::json::*;
use crate::pipeline::cat;
#[allow(unused_imports)]
use crate::reach::*;
#[cfg(verus_keep_ghost)]
use crate::rel::views;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
use crate::text::put;
use vstd::prelude::*;

verus! {

/// `#[ct::secret` starts attribute `a`: `#[ct::secret(..)]` or `#[ct::secret_shape_public(..)]`.
pub open spec fn is_secret(a: Seq<u8>) -> bool { a.len() >= 12 && a.subrange(0, 12) == p_secret() }

/// `#[ct::secret`, as bytes.
pub open spec fn p_secret() -> Seq<u8> { seq![35u8, 91u8, 99u8, 116u8, 58u8, 58u8, 115u8, 101u8, 99u8, 114u8, 101u8, 116u8] }

/// Some item called `path` in some dump carries a secret label.
pub open spec fn labelled(ds: Seq<Dump9>, path: Seq<u8>) -> bool {
    exists|x: int, t: int, k: int| #![trigger ds[x].m.items@[t].attrs@[k]] 0 <= x < ds.len() && 0 <= t < ds[x].m.items@.len()
        && 0 <= k < ds[x].m.items@[t].attrs@.len() && ds[x].m.items@[t].name@ == path && is_secret(ds[x].m.items@[t].attrs@[k]@)
}

/// Instance `a` of a secret-labelled fn runs outside the roots `cs`, and is not one.
pub open spec fn outside(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, a: (nat, nat)) -> bool {
    node(ds, a) && labelled(ds, inst_of(ds, a).key@) && reached(ds, cs, a) && !stops(ds, cs, a)
}

/// `open <path>\n`.
pub open spec fn open_line(path: Seq<u8>) -> Seq<u8> { seq![111u8, 112u8, 101u8, 110u8, 32u8] + path + seq![10u8] }

/// **The claim of `cover_pipeline`'s report** over the dumps' bytes and the roots' paths: the dumps decode to `ds`, the
/// report is lines, and every secret-labelled fn that runs outside the roots has its line.
pub open spec fn cover_report_sound(dumps: Seq<Seq<u8>>, cs: Seq<Seq<u8>>, out: Seq<u8>) -> bool {
    exists|js: Seq<Json>, ds: Seq<Dump9>, lines: Seq<Seq<u8>>|
        #![trigger decodes(dumps, js, ds), lines.flatten()]
        decodes(dumps, js, ds) && out == lines.flatten()
        && forall|a: (nat, nat)| #[trigger] outside(ds, cs, a) ==> lines.contains(open_line(inst_of(ds, a).key@))
}

fn x_is_secret(a: &Vec<u8>) -> (r: bool)
    ensures r == is_secret(a@),
{
    if a.len() < 12 { return false; }
    let p = vstd::slice::slice_subrange(a.as_slice(), 0, 12);
    let q: [u8; 12] = [35u8, 91u8, 99u8, 116u8, 58u8, 58u8, 115u8, 101u8, 99u8, 114u8, 101u8, 116u8];
    proof { assert(q@ =~= p_secret()); }
    bytes_eq(p, q.as_slice())
}

/// Whether some attribute of `at` is a secret label.
fn any_secret(at: &Vec<Vec<u8>>) -> (r: bool)
    ensures !r ==> forall|k: int| 0 <= k < at@.len() ==> !is_secret(#[trigger] at@[k]@),
{
    let mut k: usize = 0;
    while k < at.len()
        invariant k <= at@.len(), forall|k2: int| 0 <= k2 < k ==> !is_secret(#[trigger] at@[k2]@),
        decreases at.len() - k,
    {
        if x_is_secret(&at[k]) { return true; }
        k += 1;
    }
    false
}

/// Whether `path` is one of `cs`.
fn listed(cs: &Vec<Vec<u8>>, path: &[u8]) -> (r: bool)
    ensures r ==> exists|c: int| 0 <= c < views(cs@).len() && #[trigger] views(cs@)[c] == path@,
{
    let mut c: usize = 0;
    while c < cs.len()
        invariant c <= cs@.len(),
        decreases cs.len() - c,
    {
        if bytes_eq(cs[c].as_slice(), path) { proof { assert(views(cs@)[c as int] == path@); } return true; }
        c += 1;
    }
    false
}

/// A secret-labelled path's line is there once some instance of it runs outside.
pub open spec fn done(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, ls: Seq<Vec<u8>>, path: Seq<u8>) -> bool {
    (exists|a: (nat, nat)| #[trigger] outside(ds, cs, a) && inst_of(ds, a).key@ == path) ==> exists|q: int| 0 <= q < ls.len() && #[trigger] ls[q]@ == open_line(path)
}

proof fn lemma_done_push(ds: Seq<Dump9>, cs: Seq<Seq<u8>>, ls: Seq<Vec<u8>>, l: Vec<u8>, path: Seq<u8>)
    requires done(ds, cs, ls, path),
    ensures done(ds, cs, ls.push(l), path),
{
    if exists|q: int| 0 <= q < ls.len() && #[trigger] ls[q]@ == open_line(path) {
        let q = choose|q: int| 0 <= q < ls.len() && #[trigger] ls[q]@ == open_line(path);
        assert(ls.push(l)[q] == ls[q]);
    }
}

/// `path`'s line, unless a line has it already.
fn add_line(ls: &mut Vec<Vec<u8>>, path: &[u8])
    ensures
        exists|q: int| 0 <= q < final(ls)@.len() && #[trigger] final(ls)@[q]@ == open_line(path@),
        final(ls)@ == old(ls)@ || exists|l: Vec<u8>| final(ls)@ == #[trigger] old(ls)@.push(l),
{
    let mut l: Vec<u8> = Vec::new();
    l.push(111u8); l.push(112u8); l.push(101u8); l.push(110u8); l.push(32u8);
    put(&mut l, path);
    l.push(10u8);
    proof { assert(l@ =~= open_line(path@)); }
    let mut q: usize = 0;
    while q < ls.len()
        invariant q <= ls@.len(), ls@ == old(ls)@, l@ == open_line(path@),
        decreases ls.len() - q,
    {
        if bytes_eq(ls[q].as_slice(), l.as_slice()) { proof { assert(ls@[q as int]@ == open_line(path@)); } return; }
        q += 1;
    }
    let ghost gl = l;
    ls.push(l);
    proof { assert(ls@ == old(ls)@.push(gl)); assert(ls@[ls@.len() - 1] == gl); }
}

/// **The cover pipeline.** The shipped build's dumps and the roots' paths in; out, a line per secret-labelled fn the
/// program runs outside the roots (`cover_report_sound`), or why there is no report.
pub fn cover_pipeline(dumps: &Vec<Vec<u8>>, cs: &Vec<Vec<u8>>) -> (r: Result<Vec<u8>, Vec<u8>>)
    ensures r matches Ok(out) ==> cover_report_sound(views(dumps@), views(cs@), out@),
{
    let (ds, Ghost(js)) = match load(dumps) { Ok(p) => p, Err(e) => { return Err(e); } };
    let (nd, off, vis) = match visited(&ds, cs) { Ok(p) => p, Err(e) => { return Err(e); } };
    let ghost gc = views(cs@);
    let mut ls: Vec<Vec<u8>> = Vec::new();
    let mut x: usize = 0;
    while x < ds.len()
        invariant
            x <= ds@.len(), numbering(ds@, nd@, off@), vis@.len() == nd@.len(), gc == views(cs@),
            forall|b: (nat, nat)| node(ds@, b) && #[trigger] reached(ds@, gc, b) ==> vis@[gid(off@, b)],
            forall|y: int, t: int, k: int| #![trigger ds@[y].m.items@[t].attrs@[k]] 0 <= y < x && 0 <= t < ds@[y].m.items@.len()
                && 0 <= k < ds@[y].m.items@[t].attrs@.len() && is_secret(ds@[y].m.items@[t].attrs@[k]@) ==> done(ds@, gc, ls@, ds@[y].m.items@[t].name@),
        decreases ds.len() - x,
    {
        let items = &ds[x].m.items;
        let mut t: usize = 0;
        while t < items.len()
            invariant
                x < ds@.len(), numbering(ds@, nd@, off@), vis@.len() == nd@.len(), gc == views(cs@), *items == ds@[x as int].m.items, t <= items@.len(),
                forall|b: (nat, nat)| node(ds@, b) && #[trigger] reached(ds@, gc, b) ==> vis@[gid(off@, b)],
                forall|y: int, t: int, k: int| #![trigger ds@[y].m.items@[t].attrs@[k]] 0 <= y < x && 0 <= t < ds@[y].m.items@.len()
                    && 0 <= k < ds@[y].m.items@[t].attrs@.len() && is_secret(ds@[y].m.items@[t].attrs@[k]@) ==> done(ds@, gc, ls@, ds@[y].m.items@[t].name@),
                forall|u: int, k: int| #![trigger items@[u].attrs@[k]] 0 <= u < t && 0 <= k < items@[u].attrs@.len() && is_secret(items@[u].attrs@[k]@)
                    ==> done(ds@, gc, ls@, items@[u].name@),
            decreases items.len() - t,
        {
            let it = &items[t];
            let ghost l0 = ls@;
            if any_secret(&it.attrs) {
                let p = it.name.as_slice();
                if listed(cs, p) {
                    proof {
                        assert forall|a: (nat, nat)| #[trigger] outside(ds@, gc, a) implies inst_of(ds@, a).key@ != p@ by {
                            if inst_of(ds@, a).key@ == p@ {
                                let c = choose|c: int| 0 <= c < gc.len() && #[trigger] gc[c] == p@;
                                assert(named(ds@, a, gc[c]));
                            }
                        }
                    }
                } else if any_named(&ds, &nd, &off, &vis, p) {
                    add_line(&mut ls, p);
                } else {
                    proof {
                        assert forall|a: (nat, nat)| #[trigger] outside(ds@, gc, a) implies inst_of(ds@, a).key@ != p@ by {
                            if inst_of(ds@, a).key@ == p@ { assert(named(ds@, a, p@)); }
                        }
                    }
                }
                proof { assert(done(ds@, gc, ls@, it.name@)); }
            }
            proof {
                assert forall|path: Seq<u8>| done(ds@, gc, l0, path) implies #[trigger] done(ds@, gc, ls@, path) by {
                    if ls@ != l0 {
                        let l = choose|l: Vec<u8>| ls@ == #[trigger] l0.push(l);
                        lemma_done_push(ds@, gc, l0, l, path);
                    }
                }
            }
            t += 1;
        }
        x += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), out@ == views(ls@).subrange(0, k as int).flatten_alt(),
        decreases ls.len() - k,
    {
        put(&mut out, ls[k].as_slice());
        k += 1;
        proof { assert(views(ls@).subrange(0, k as int).drop_last() =~= views(ls@).subrange(0, k - 1)); }
    }
    proof {
        let lines = views(ls@);
        assert(lines.subrange(0, ls@.len() as int) =~= lines);
        lines.lemma_flatten_and_flatten_alt_are_equivalent();
        assert forall|a: (nat, nat)| #[trigger] outside(ds@, gc, a) implies lines.contains(open_line(inst_of(ds@, a).key@)) by {
            let path = inst_of(ds@, a).key@;
            let (y, t, k) = choose|y: int, t: int, k: int| #![trigger ds@[y].m.items@[t].attrs@[k]] 0 <= y < ds@.len() && 0 <= t < ds@[y].m.items@.len()
                && 0 <= k < ds@[y].m.items@[t].attrs@.len() && ds@[y].m.items@[t].name@ == path && is_secret(ds@[y].m.items@[t].attrs@[k]@);
            assert(done(ds@, gc, ls@, ds@[y].m.items@[t].name@));
            let q = choose|q: int| 0 <= q < ls@.len() && #[trigger] ls@[q]@ == open_line(path);
            assert(lines[q] == open_line(path));
        }
        assert(decodes(views(dumps@), js, ds@));
        assert(out@ == lines.flatten());
    }
    Ok(out)
}

} // verus!
