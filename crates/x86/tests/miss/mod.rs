//! What of a result does not match: for the survey's traces only.
use x86::tv_layout::{Sh, Tg};
use x86::tv_mir_agg::arr_get;
use x86::tv_mode::RM;
use x86::tv_mx::simp;
use x86::tv_ret::{x_area, x_bytes, x_holds, Sr, RK};
use x86::tv_sym::*;
use x86::tv_term::*;

fn t(a: &Arena, x: usize) -> String { crate::show(a, x, 9) }

/// The parts of the result `v` that the state `m` does not hold.
pub fn miss(rk: &RK, a: &mut Arena, fs: &Vec<Fact>, gs: &Vec<Rg>, m: &MS, v: &SV) -> Vec<String> {
    let sr = match rk.at {
        RM::Ignore => return vec![],
        RM::One(n) => Sr::Reg { n, w: m.g[0] },
        RM::Two(n0, o1, _) => Sr::Regs { n0, w0: m.g[0], o1, w1: m.g[2] },
        RM::Area => {
            let Some(k) = x_area(gs, rk.slots, rk.z) else { return vec!["no area".into()] };
            let p = intern(a, Node::Var(V_GPR + gs[k].p));
            let r = simp(a, fs, m.g[0], 32);
            if r != p { return vec![format!("rax is {} for the area {}", t(a, r), t(a, p))]; }
            Sr::Mem { p, z: rk.z, log: m.log.iter().map(|w| Wr { at: w.at,n: w.n,t: w.t }).collect() }
        },
    };
    let mut out = vec![];
    go(a, fs, &rk.sh, v, &sr, 0, &mut out);
    out
}

fn go(a: &mut Arena, fs: &Vec<Fact>, h: &Sh, v: &SV, s: &Sr, o: usize, out: &mut Vec<String>) {
    if x_holds(a, fs, h, v, s, o) { return; }
    let n = out.len();
    let at = |a: &mut Arena, k: usize, n: u8| match x_bytes(a, s, k, n) { None => "bytes not known".to_string(), Some(x) => { let x = simp(a, fs, x, 32); let x = x86::tv_canon::canon(a, x); t(a, x) } };
    match (h, v) {
        (Sh::Int(n, max), SV::Int(x)) => { let y = simp(a, fs, *x, 32); let y = x86::tv_canon::canon(a, y); if let Some(z) = x_bytes(a, s, o, *n) { let z = simp(a, fs, z, 32); let z = x86::tv_canon::canon(a, z); crate::differ(a, z, y); } let w = at(a, o, *n); out.push(format!("{o}/{n} up to {max:x}: machine {w}; MIR {}", t(a, y))) },
        (Sh::Tup(f), SV::Tup(x)) => for ((d, h), v) in f.iter().zip(x) { go(a, fs, h, v, s, o + d, out); },
        (Sh::Adt(ks), SV::Adt(k, x)) => {
            match &ks[*k].tg {
                Tg::Is { off, n, v } => { let w = at(a, o + off, *n); if w != format!("{v:x}") { out.push(format!("tag at {}/{n}: machine {w}; MIR {v:x}", o + off)); } },
                Tg::Not { off, n, lo, hi } => { let w = at(a, o + off, *n); out.push(format!("tag at {}/{n}: machine {w}; MIR not {lo:x}..{hi:x}", o + off)); },
                Tg::Any => {},
            }
            for ((d, h), v) in ks[*k].fs.iter().zip(x) { go(a, fs, h, v, s, o + d, out); }
        },
        (Sh::Arr { n, z, e }, _) => for i in 0..*n { let k = konst(a, i as u64); match arr_get(a, v, k) { Some(x) => go(a, fs, e, &x, s, o + i * z, out), None => out.push(format!("no element {i}")) } },
        _ => {},
    }
    if out.len() == n { out.push(format!("at {o}: shape and value differ: {}", crate::cuts::value(a, v))); }
}
