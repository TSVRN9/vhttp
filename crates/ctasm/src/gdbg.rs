//! Debug dump for infer (not a guarantee): `CT_DUMP=1` prints the state and gdom facts where a rule fails, `CT_DUMPAT=<hex pc,..>` at each visit (ctx_measure), `CT_STAT=1` each phase's cost.
use crate::taint::*;
use crate::gdom::*;
use crate::rel::Var;
pub fn vs(v: &Var) -> String { match v { Var::G(r) => format!("r{}", crate::taint_ops::gi(*r)), Var::S(o) => format!("s{}", o), Var::L(i) => format!("L{}", i) } }
fn rg(r: &Region) -> String { match r { Region::View(k) => format!("V{}", k), Region::Stack => "Stk".into(), Region::Image => "Img".into(), Region::Len(k) => format!("Len{}", k) } }
pub fn dump(pc: u64, a: &AbsState, g: &GRel) {
    eprintln!("DUMP pc {:x} depth {}", pc, a.depth);
    for (k, v) in a.gpr.iter().enumerate() {
        let kd = match &v.kind { Kind::Num => "N".to_string(), Kind::Ptr(r) => format!("P{}", rg(r)), Kind::Code(c) => format!("C{:x}", c), Kind::RetAddr(d) => format!("R{}", d) };
        let lt = match v.range.lt { Some((Sym::ViewLen(k), c)) => format!(" <len{}+{}", k, c), None => String::new() };
        eprintln!("  r{} {} [{},{}]{} sec{:x}", k, kd, v.range.lo, v.range.hi, lt, v.sec);
    }
    for (o, v) in a.stk.iter() {
        let kd = match &v.kind { Kind::Num => "N".to_string(), Kind::Ptr(r) => format!("P{}", rg(r)), Kind::Code(c) => format!("C{:x}", c), Kind::RetAddr(d) => format!("R{}", d) };
        eprintln!("  s{} {} [{},{}]", o, kd, v.range.lo, v.range.hi);
    }
    for (i, l) in a.lens.iter().enumerate() { eprintln!("  len{} {:?}", i, l); }
    for f in g.fs.iter() { eprintln!("  F {} + {} <= 0", f.ts.iter().map(|(v, c)| format!("{}*{}", c, vs(v))).collect::<Vec<_>>().join(" + "), f.c); }
    for f in g.cs.iter() { eprintln!("  C {} == {} mod 2^{}", f.ts.iter().map(|(v, c)| format!("{}*{}", c, vs(v))).collect::<Vec<_>>().join(" + "), f.r, f.t); }
}
/// `CT_STAT=1`: a phase's entries and the row operations it spent.
pub fn stat(what: &str, st: &crate::infer_g::GSt, used: u64) {
    if std::env::var("CT_STAT").is_err() { return; }
    eprintln!("STAT {} entries {} facts {} congs {} fuel {}", what, st.at.len(), st.gs.iter().map(|g| g.fs.len()).sum::<usize>(), st.gs.iter().map(|g| g.cs.len()).sum::<usize>(), used);
}

pub fn facts(g: &GRel) -> String {
    let mut o = String::new();
    for f in g.fs.iter() { o += &format!(" | F {} + {} <= 0", f.ts.iter().map(|(v, c)| format!("{}*{}", c, vs(v))).collect::<Vec<_>>().join(" + "), f.c); }
    for f in g.cs.iter() { o += &format!(" | C {} == {} mod 2^{}", f.ts.iter().map(|(v, c)| format!("{}*{}", c, vs(v))).collect::<Vec<_>>().join(" + "), f.r, f.t); }
    o
}
