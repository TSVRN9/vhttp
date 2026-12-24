//! The producer of the walk's table (docs/x86/calls.md §2.4a): what each function takes and gives, by its signature, and the cut at its entry. Nothing here is trusted: `ef_table::table`
//! and `walk_all` check what it proposes, and a wrong row is refused.
use ctmir::json::Json;
use ctmir::mir::*;
use ctmir::sem_eff_xt::{x_layout, x_prim, x_szal, Cx};
use std::collections::BTreeMap;
use x86::ef_act::*;
use x86::ef_cut::Stop;
use x86::ef_die::check_dies;
use x86::ef_state::*;
use x86::ef_val::*;
use x86::elf::Image;
use x86::isa::*;
use x86::tv_glue::Gl;
use x86::tv_sym::*;
use x86::tv_term::*;

/// A row of `image.txt`: a function of the file, and the index of its MIR instance.
pub struct Sym { pub at: u64, pub size: u64, pub name: String, pub inst: Option<usize> }

pub fn syms(m: &MirCrate, text: &str) -> Vec<Sym> {
    let ix: BTreeMap<usize, usize> = m.insts.iter().enumerate().map(|(k, i)| (i.id, k)).collect();
    text.lines().map(|l| {
        let f: Vec<&str> = l.split_whitespace().collect();
        Sym { at: u64::from_str_radix(f[0], 16).unwrap(), size: u64::from_str_radix(f[1], 16).unwrap_or(0), name: f[2].into(), inst: f[3].parse().ok().and_then(|d| ix.get(&d).copied()) }
    }).collect()
}

pub fn bytes(img: &Image, at: u64, n: u64) -> Vec<u8> {
    let g = img.segs.iter().find(|g| g.x && g.vaddr <= at && at - g.vaddr < g.data.len() as u64).unwrap();
    let o = (at - g.vaddr) as usize;
    g.data[o..g.data.len().min(o + n as usize)].to_vec()
}

/// The instructions of `code`, with their addresses.
pub fn dis(code: &[u8], at: u64) -> Vec<(u64, Instr)> {
    let mut c = code.to_vec();
    c.resize(code.len() + 16, 0xcc);
    let (mut p, mut v) = (0, vec![]);
    while p < code.len() {
        let Some((i, l)) = x86::decode::decode(&c[p..p + 15], at + p as u64) else { break };
        v.push((at + p as u64, i));
        p += l;
    }
    v
}

// ---- how a value travels ----

/// `n` bytes at `off` of a value, an integer's, a pointer's or neither.
#[derive(Clone, Copy)]
pub struct Bit { pub off: usize, pub n: usize, pub k: Rk }

fn get<'a>(j: &'a Json, k: &str) -> Option<&'a Json> { if let Json::Obj(v) = j { v.iter().find(|x| x.0 == k.as_bytes()).map(|x| &x.1) } else { None } }

fn prim(j: &Json) -> Option<(usize, Rk)> {
    let v = get(get(j, "Initialized").or_else(|| get(j, "Union"))?, "value")?;
    if get(v, "Pointer").is_some() { return Some((8, Rk::Word)); }
    let Json::Str(s) = get(get(v, "Int")?, "length")? else { return None };
    Some((match &s[..] { b"I8" => 1, b"I16" => 2, b"I32" => 4, b"I64" => 8, _ => return None }, Rk::Int))
}

/// The value's bytes, in registers (`Some`: each register's) or in memory.
pub fn travel(c: &Cx, t: Ty) -> Option<Option<Vec<Vec<Bit>>>> {
    let (z, _) = x_szal(c, t)?;
    if z == 0 { return Some(Some(vec![])); }
    let l = x_layout(c, t)?;
    if let Some(s) = get(&l.abi, "Scalar") { let (n, k) = prim(s)?; return Some(Some(vec![vec![Bit { off: 0, n, k }]])); }
    if let Some(Json::Arr(p)) = get(&l.abi, "ScalarPair") {
        let ((n, k), (n2, k2)) = (prim(&p[0])?, prim(&p[1])?);
        return Some(Some(vec![vec![Bit { off: 0, n, k }], vec![Bit { off: n.next_multiple_of(n2), n: n2, k: k2 }]]));
    }
    if z > 16 { return Some(None); }
    // an aggregate in one or two registers
    let mut r = vec![];
    for o in (0..z).step_by(8) {
        let (mut p, e, mut v) = (o, z.min(o + 8), vec![]);
        while p < e { let mut n = 8; while p + n > e { n /= 2; } v.push(Bit { off: p, n, k: Rk::Int }); p += n; }
        r.push(v);
    }
    Some(Some(r))
}

/// The parts of `z` bytes, with the holes.
fn parts(z: usize, bits: &[(Bit, Rl)]) -> Vec<Rp> {
    let (mut o, mut v) = (0, vec![]);
    for (b, at) in bits {
        if b.off > o { v.push(Rp { n: b.off - o, k: Rk::Un, at: *at }); }
        v.push(Rp { n: b.n, k: b.k, at: *at });
        o = b.off + b.n;
    }
    if o < z { v.push(Rp { n: z - o, k: Rk::Un, at: Rl::Reg { d: false, s: 0 } }); }
    v
}

pub fn var(a: &mut Arena, k: usize) -> usize { intern(a, Node::Var(k)) }

const ARGS: [usize; 6] = [7, 6, 2, 1, 8, 9];

/// The bytes of stack that the function itself takes, by its `push`es, `sub rsp`s and calls.
fn frame(is: &[(u64, Instr)]) -> u64 {
    let mut n = 8;
    for (_, i) in is {
        match i {
            Instr::Push { .. } => n += 8,
            Instr::Alu { op: Alu::Sub, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(k), .. } => n += *k as u64,
            _ => {}
        }
    }
    n
}

/// The function at `s`, and the cut at its entry.
pub fn row(c: &Cx, img: &Image, s: &Sym, f: usize) -> Result<(Fun, Stop), &'static str> {
    let inst = s.inst.ok_or("no MIR")?;
    let b = c.m.insts[inst].body.as_ref().ok_or("no body")?;
    let stk = frame(&dis(&bytes(img, s.at, s.size), s.at));
    // an instruction is decoded from the fifteen bytes at it
    let code = bytes(img, s.at, s.size + 15);
    let ret = travel(c, b.locals[0].ty).ok_or("result")?;
    let z = x_szal(c, b.locals[0].ty).ok_or("result")?.0;
    let mut u = Fun { inst, g: Gl { code, sym: s.at, stk, up: 0, gs: vec![], stops: vec![] }, hs: vec![], need: stk, area: None, sees: false, never: false, res: vec![] };
    let mut r = 0;
    match ret {
        Some(rs) => { let v: Vec<(Bit, Rl)> = rs.iter().enumerate().flat_map(|(k, bs)| bs.iter().map(move |b| (*b, Rl::Reg { d: k == 1, s: if bs.len() > 1 { (b.off % 8) as u8 } else { 0 } }))).collect(); u.res = parts(z, &v); }
        None => { u.area = Some(z as u64); r = 1; u.res = vec![Rp { n: z, k: Rk::Int, at: Rl::Area(0) }]; }
    }
    let mut a = Arena { ns: vec![] };
    let mut g: Vec<usize> = (0..16).map(|r| var(&mut a, V_GPR + r)).collect();
    g[4] = var(&mut a, V_RSP);
    // a caller extends a `bool` to 32 bits (rustc's `arg_attrs_for_rust_scalar`: no other type)
    let (mut locs, mut obs, mut facts) = (vec![], vec![], vec![]);
    for (k, l) in b.locals.iter().enumerate() {
        let z = x_szal(c, l.ty).ok_or("a local's size")?.0;
        let mut cs = vec![Ck { n: z, k: CK::Un }];
        if 1 <= k && k <= b.arg_count {
            let (mut v, mut o) = (vec![], 0);
            for bs in travel(c, l.ty).ok_or("an argument")?.ok_or("an argument in memory")? {
                let t = var(&mut a, V_GPR + *ARGS.get(r).ok_or("an argument on the stack")?);
                if matches!(x_prim(c, l.ty), Some(ctcore::syntax::IntTy::Bool)) {
                    let (l, z) = (intern(&mut a, Node::Low(4, t)), konst(&mut a, 2));
                    facts.push(Fact { t: intern(&mut a, Node::Bin(Op::Lt, l, z)), v: 1 });
                }
                for b in &bs {
                    if b.off > o { v.push(Ck { n: b.off - o, k: CK::Un }); }
                    let s = if bs.len() > 1 && b.off % 8 > 0 { let k = konst(&mut a, 8 * (b.off % 8) as u64); intern(&mut a, Node::Bin(Op::Shr, t, k)) } else { t };
                    v.push(Ck { n: b.n, k: if let Rk::Word = b.k { CK::Word(s) } else { CK::Int(s) } });
                    o = b.off + b.n;
                }
            }
            if o < z { v.push(Ck { n: z - o, k: CK::Un }); }
            if z > 0 { cs = v; }
        }
        locs.push(LK::Priv(k));
        obs.push(Ob { cs, live: true });
    }
    let n = obs.len();
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: s.at, log: vec![], x: vec![], hs: vec![] };
    let st = SSt { frs: vec![SFr { inst, bb: 0, locs, out: true, dest: None, next: None }], obs, log: vec![], mark: (1, n) };
    Ok((u, Stop { f, a, facts, m, st, nv: 0 }))
}

/// The entries of the panic code, each after those that its runs end in.
pub fn dies(img: &Image, ss: &[Sym]) -> Vec<u64> {
    let (mut v, mut left) = (vec![], ss.iter().filter(|s| s.name.contains("panic") || s.name.contains("_fail") || s.name.contains("alloc_error")).map(|s| s.at).collect::<Vec<_>>());
    loop {
        let n = v.len();
        left.retain(|&x| { v.push(x); let ok = check_dies(img, &v, 10_000); if !ok { v.pop(); } !ok });
        if v.len() == n { return v; }
    }
}
