//! The first of the two tables (`ef_rows`): `rt_start` up to where the allocator is set up, and the cut that the second goes on from.
use super::*;
use x86::ef_reads::Tables;
use x86::ef_rows::{check_first, Origin, Over, Part};
use x86::rt_boot::Boot;

/// What the walks found, by itself: the functions, the sites and the parts of the table.
pub struct Cold { pub funs: Vec<Fun>, pub sites: Vec<Site>, pub part: Part }

/// No word is said to be an address, and nothing of memory: the state names no object of the machine.
fn bare(st: &mut SSt) { for o in &mut st.obs { for c in &mut o.cs { if matches!(c.k, CK::Word(_)) { c.k = CK::Any; } } } }

/// The cut of the second table where the machine stands at `c0`, its variables' terms in `c0` and its private objects there.
fn warm(us: &[Fun], c0: &Stop) -> Option<(Stop, Vec<usize>, Vec<usize>)> {
    let u = &us[c0.f];
    let copy = |a: &Arena, f: &Vec<Fact>| (Arena { ns: a.ns.clone() }, x86::ef_path::facts_copy(f));
    let (a, facts) = copy(&c0.a, &c0.facts);
    let k = 0u64.wrapping_sub(x86::ef_match::past(&a, c0.m.g[4], V_RSP)?);
    let h = x86::ef_walk::Hit { f: c0.f, to: 0, leaf: None, haul: false, a, facts, m: x86::tv_mx::ms_clone(&c0.m, c0.m.pc), st: x86::ef_end::st_copy(&c0.st) };
    let mut c1 = cut_of(&h, u, k, None, None, false).0;
    c1.cans.clear();
    bare(&mut c1.st);
    let mut a = h.a;
    let (ids, ps) = x86::ef_match::at_cut(&c1, &mut a, &c0.facts, &c0.m, &c0.st);
    Some((c1, ids, ps))
}

/// The row up to the change over. `r`, `e`: `rt_start` and its entry's cut; `k`: the site whose return the second table goes on from. Answers with the block where that is.
pub fn row(z: Cx, rd: &Tables, img: &Image, nm: &BTreeMap<String, u64>, mut t: Cold, re: ReTab, dies: Vec<u64>, r: usize, e: usize, k: usize) -> Result<(usize, usize, Stop), String> {
    for s in &mut t.sites { if s.f == r { s.cans.clear(); bare(&mut s.st); } }
    let rows = x86::ef_table::backs(&z, &t.funs, &t.sites, &vec![]).map_err(|_| "a site")?;
    let c0 = &rows.get(k).ok_or("no such call")?.as_ref().ok_or("nothing comes back there")?.r;
    let (c1, ids, ps) = warm(&t.funs, c0).ok_or("the stack pointer")?;
    let c = &t.part.cuts[e];
    let u = &t.funs[r];
    let o = Origin { r: u.inst, e, ps: c.st.obs.iter().map(|o| o.pos).collect(), os: (0..c.st.obs.len()).collect() };
    let v = Over { k: t.part.cuts.len() + k, h: 0, g: r, ids, ps };
    let bt = Boot { start: nm["_start"], main: nm["rt_start"], recs: nm["rt_recs"] };
    let stk = (u.need + 126 * u.rec + 7) / 8 * 8 + 8;
    let mut lg = super::super::log();
    let (_, i, b) = check_first(z, rd, img, &t.funs, &t.sites, &bt, re, dies, &vec![], t.part, &c1, &o, &v, stk, 10_000, 5_000, &mut lg).map_err(|e| format!("{e}: {:x?}", lg.why.iter().rev().take(3).map(|w| (w.pc, w.inst, w.bb, super::super::sort(w.sort))).collect::<Vec<_>>()))?;
    Ok((i, b, c1))
}
