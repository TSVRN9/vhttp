//! The producer of the walk's table (docs/x86/calls.md §2.4a): what each function takes and gives, by its signature, and the cut at its entry. Nothing here is trusted: `ef_table::table`
//! and `walk_all` check what it proposes, and a wrong row is refused.
pub mod trial;
pub mod args;
pub mod cold;
pub mod join;
pub mod live;
pub mod regs;
pub mod slim;
use ctmir::json::Json;
use ctmir::mir::*;
use ctmir::sem_eff_xt::{x_arr_len, x_elem, x_fld_tys, x_layout, x_prim, x_rigid, x_row, x_szal, x_tag_at, x_var_offs, Cx};
use std::collections::BTreeMap;
use x86::ef_act::*;
use x86::ef_cut::Stop;
use ctmir::sem_eff_leaf::Leaf;
use x86::ef_die::check_dies;
use x86::ef_haul_x::Hc;
use x86::ef_led::{Lc, Wk};
use x86::ef_routine_x::Rou;
use x86::ef_seg::OUT;
use x86::ef_seg_leaf::Back;
use x86::rt_re::ReTab;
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

/// `n` bytes at `off` of a value, an integer's, a pointer's or neither; `s`: where in its register they are.
#[derive(Clone, Copy)]
pub struct Bit { pub off: usize, pub n: usize, pub k: Rk, pub s: u8 }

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
    if let Some(s) = get(&l.abi, "Scalar") {
        // a `u128` takes two registers
        if z == 16 { return Some(Some([0, 8].map(|off| vec![Bit { off, n: 8, k: Rk::Int, s: 0 }]).to_vec())); }
        let (n, k) = prim(s)?; return Some(Some(vec![vec![Bit { off: 0, n, k, s: 0 }]])); }
    if let Some(Json::Arr(p)) = get(&l.abi, "ScalarPair") {
        let ((n, k), (n2, k2)) = (prim(&p[0])?, prim(&p[1])?);
        return Some(Some(vec![vec![Bit { off: 0, n, k, s: 0 }], vec![Bit { off: n.next_multiple_of(n2), n: n2, k: k2, s: 0 }]]));
    }
    // an aggregate of more than a register goes in memory, a result too (rustc's `adjust_for_rust_abi`)
    if z > 8 { return Some(None); }
    let mut v = vec![];
    leaves(c, t, 0, 32, &mut v)?;
    let ps = pieces(z, &v);
    Some(Some((0..z).step_by(8).map(|o| ps.iter().filter(|b| b.off / 8 == o / 8).map(|b| Bit { s: (b.off % 8) as u8, ..*b }).collect()).collect()))
}

/// The scalars in a value of type `t` that lies `at` bytes in, those of every variant of an enum and of every field of a union.
fn leaves(c: &Cx, t: Ty, at: usize, fuel: usize, v: &mut Vec<Bit>) -> Option<()> {
    let (z, _) = x_szal(c, t)?;
    if z == 0 { return Some(()); }
    if fuel == 0 || v.len() > 1 << 14 { return None; }
    match x_rigid(c, t)? {
        RigidTy::Ref(..) | RigidTy::RawPtr(..) | RigidTy::FnPtr(_) => { v.push(Bit { off: at, n: 8, k: Rk::Word, s: 0 }); if z == 16 { v.push(Bit { off: at + 8, n: 8, k: Rk::Word, s: 0 }); } }
        RigidTy::Pat(b, _) => leaves(c, *b, at, fuel - 1, v)?,
        RigidTy::Array(..) => { let ((e, s), n) = (x_elem(c, t)?, x_arr_len(c, t)?); for i in 0..n as usize { leaves(c, e, at + i * s, fuel - 1, v)?; } }
        r if x_prim(c, t).is_some() || matches!(r, RigidTy::Bool | RigidTy::Char) => for o in (0..z).step_by(8) { v.push(Bit { off: at + o, n: z.min(8), k: Rk::Int, s: 0 }); },
        _ => {
            let l = x_layout(c, t)?;
            if let Some((o, n, _)) = x_tag_at(l) { v.push(Bit { off: at + o, n, k: Rk::Int, s: 0 }); }
            let k = x_row(c, t).map_or(1, |a| a.variants.len());
            for i in 0..k {
                let Some(ts) = x_fld_tys(c, t, i) else { continue };
                let os = if let FieldsShape::Union(_) = l.fields { None } else { let Some(os) = x_var_offs(l, i) else { continue }; Some(os) };
                for (j, f) in ts.iter().enumerate() { leaves(c, *f, at + os.map_or(0, |o| o[j].num_bits / 8), fuel - 1, v)?; }
            }
        }
    }
    Some(())
}

/// One partition of `z` bytes for all that a value of the type can hold there: a word where some variant has a pointer, else what the scalars leave between their ends.
fn pieces(z: usize, v: &[Bit]) -> Vec<Bit> {
    let (mut cut, mut on, mut word) = (vec![false; z + 1], vec![false; z], vec![false; z]);
    for b in v {
        let w = matches!(b.k, Rk::Word);
        cut[b.off] = true;
        cut[b.off + b.n] = true;
        for i in b.off..b.off + b.n { on[i] = true; word[i] |= w; }
    }
    let (mut i, mut r) = (0, vec![]);
    while i < z {
        if !on[i] { i += 1; continue; }
        if word[i] && i % 8 == 0 { r.push(Bit { off: i, n: 8, k: Rk::Word, s: 0 }); i += 8; continue; }
        let mut n = 1;
        while n < 8 && i % (2 * n) == 0 && i + 2 * n <= z && (i..i + 2 * n).all(|j| on[j] && !word[j]) && (i + 1..i + 2 * n).all(|j| !cut[j]) { n *= 2; }
        r.push(Bit { off: i, n, k: Rk::Int, s: 0 });
        i += n;
    }
    r
}

/// The parts of `z` bytes, with the holes.
fn parts(z: usize, bits: &[(Bit, Rl)]) -> Vec<Rp> {
    let (mut o, mut v) = (0, vec![]);
    for (b, at) in bits {
        if b.off > o { v.push(Rp { n: b.off - o, k: Rk::Un, at: *at, lo: 0, hi: u64::MAX }); }
        v.push(Rp { n: b.n, k: b.k, at: *at, lo: 0, hi: u64::MAX });
        o = b.off + b.n;
    }
    if o < z { v.push(Rp { n: z - o, k: Rk::Un, at: Rl::Reg { d: false, s: 0 }, lo: 0, hi: u64::MAX }); }
    v
}

pub fn var(a: &mut Arena, k: usize) -> usize { intern(a, Node::Var(k)) }

const ARGS: [usize; 6] = [7, 6, 2, 1, 8, 9];

/// The bytes of stack that the function itself takes, by its `push`es, `sub rsp`s and calls; one that calls nothing may use 128 bytes below `rsp` as well (psABI §3.2.2, the red zone).
fn frame(is: &[(u64, Instr)]) -> u64 {
    let mut n = 8;
    for (_, i) in is {
        match i {
            Instr::Push { .. } => n += 8,
            Instr::Alu { op: Alu::Sub, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(k), .. } => n += *k as u64,
            _ => {}
        }
    }
    if is.iter().any(|(_, i)| matches!(i, Instr::Call { .. })) { n } else { n + 128 }
}

/// Argument `r` at the entry: in its register, or from the seventh on in the words above the return address, which the code may read from now on.
fn passed(a: &mut Arena, gs: &mut Vec<x86::tv_mem::Rg>, r: usize) -> Result<usize, &'static str> {
    if let Some(g) = ARGS.get(r) { return Ok(var(a, V_GPR + g)); }
    let k = r - ARGS.len();
    if k >= V_CUT - V_ARG { return Err("too many arguments on the stack"); }
    gs.push(x86::tv_mem::Rg { arg: 0, p: 16, len: x86::tv_mem::RLen::Arg(k), w: 8, x: false });
    Ok(var(a, V_ARG + k))
}

/// What the entry's variable `v` is at the node `h`, a call: a register, or a word that the caller put on the stack.
pub fn entry_at(h: &x86::ef_walk::Hit, v: usize) -> Option<usize> {
    if !(V_GPR..V_CUT).contains(&v) { return None; }
    if v < V_ARG { return Some(h.m.g[v - V_GPR]); }
    let (d, _) = x86::ef_match::called_from(&h.a, &h.m)?;
    let off = d.checked_sub(8 + 8 * (v - V_ARG) as u64)?;
    h.m.stk.iter().find(|s| s.off == off && s.n == 8).map(|s| s.t)
}

/// The variables of a callee's entry at the node `h`.
pub fn entry_ids(a: &mut Arena, h: &x86::ef_walk::Hit) -> Vec<usize> {
    let mut ids: Vec<usize> = (0..V_CUT).map(|k| var(a, k)).collect();
    for v in V_GPR..V_CUT { if let Some(t) = entry_at(h, v) { ids[v] = t; } }
    ids[V_RSP] = h.m.g[4];
    ids
}

/// The function at `s`, and the cut at its entry.
pub fn row(c: &Cx, img: &Image, s: &Sym, f: usize) -> Result<(Fun, Stop), &'static str> {
    let inst = s.inst.ok_or("no MIR")?;
    let b = c.m.insts[inst].body.as_ref().ok_or("no body")?;
    let is = dis(&bytes(img, s.at, s.size), s.at);
    let stk = frame(&is);
    // one whose code neither returns nor goes elsewhere does not come back, as Rust's `-> !` says only of some: vstd's `unreached` has any result
    let never = !is.iter().any(|(_, i)| match i { Instr::Ret { .. } => true, Instr::Jmp { t: x86::isa::Target::Direct(t) } => !(s.at..s.at + s.size as u64).contains(t), Instr::Jmp { .. } => true, _ => false });
    // an instruction is decoded from the fifteen bytes at it
    let code = bytes(img, s.at, s.size + 15);
    let mut gs = vec![];
    x86::tv_rom::roms(img, &code, s.at, &mut gs);
    let ret = travel(c, b.locals[0].ty).ok_or("result")?;
    let z = x_szal(c, b.locals[0].ty).ok_or("result")?.0;
    let mut u = Fun { inst, g: Gl { code, sym: s.at, stk, up: 0, gs, stops: vec![] }, hs: vec![], need: stk, rec: 0, area: None, sees: false, never, still: false, keeps: false, res: vec![], raws: vec![] };
    let mut r = 0;
    match ret {
        Some(rs) => { let v: Vec<(Bit, Rl)> = rs.iter().enumerate().flat_map(|(k, bs)| bs.iter().map(move |b| (*b, Rl::Reg { d: k == 1, s: b.s }))).collect(); u.res = parts(z, &v); }
        None => { u.area = Some(z as u64); r = 1; 
            let mut v = vec![];
            leaves(c, b.locals[0].ty, 0, 32, &mut v).ok_or("result")?;
            u.res = parts(z, &pieces(z, &v).iter().map(|b| (*b, Rl::Area(b.off as u64))).collect::<Vec<_>>());
        }
    }
    let mut a = Arena { ns: vec![] };
    let mut g: Vec<usize> = (0..16).map(|r| var(&mut a, V_GPR + r)).collect();
    g[4] = var(&mut a, V_RSP);
    // a caller extends a `bool` to 32 bits (rustc's `arg_attrs_for_rust_scalar`: no other type)
    let (mut locs, mut obs, mut facts, mut cans) = (vec![], vec![], vec![], vec![]);
    let mut used = vec![];
    // the caller's copies of arguments, and what else the function has the address of
    let (mut own, mut else_, mut shared) = (vec![], vec![], vec![]);
    if let Some(n) = u.area { if n > 0 { else_.push((g[7], n)); } }
    for (k, l) in b.locals.iter().enumerate() {
        let (z, al) = x_szal(c, l.ty).ok_or("a local's size")?;
        let mut cs = vec![Ck { n: z, k: CK::Un }];
        if 1 <= k && k <= b.arg_count {
            let (mut v, mut o) = (vec![], 0);
            let Some(way) = travel(c, l.ty).ok_or("an argument")? else {
                // the caller's copy of it: its address is in the register
                let t = passed(&mut a, &mut u.g.gs, r)?;
                r += 1;
                used.push(t);
                cans.push(Rd { t, n: z as u64, w: None, h: 0 });
                if z > 0 { own.push((t, z as u64)); }
                locs.push(LK::Pub(t, z, true));
                continue;
            };
            for bs in way {
                let t = passed(&mut a, &mut u.g.gs, r)?;
                r += 1;
                assert!(!used.contains(&t), "two arguments in one register");
                used.push(t);
                // what a reference is of is there (rustc's `dereferenceable`); the calls whose caller does not know it take it off again
                if let Some(n) = referent(c, l.ty) { cans.push(Rd { t, n, w: None, h: 0 }); if n > 0 { if c.m.tys.iter().any(|x| x.id == l.ty && matches!(x.kind, TyKind::RigidTy(RigidTy::Ref(_, _, ctmir::mir::Mutability::Mut)))) { else_.push((t, n)); } else { shared.push((t, n)); } } }
                if matches!(x_prim(c, l.ty), Some(ctcore::syntax::IntTy::Bool)) {
                    let (l, z) = (intern(&mut a, Node::Low(4, t)), konst(&mut a, 2));
                    facts.push(Fact { t: intern(&mut a, Node::Bin(Op::Lt, l, z)), v: 1 });
                }
                for b in &bs {
                    if b.off > o { v.push(Ck { n: b.off - o, k: CK::Un }); }
                    let s = if b.s > 0 { let k = konst(&mut a, 8 * b.s as u64); intern(&mut a, Node::Bin(Op::Shr, t, k)) } else { t };
                    // of a narrow one the callee knows its own bytes only
                    let s = if b.n < 8 { x86::tv_term::low(&mut a, b.n as u8, s) } else { s };
                    v.push(Ck { n: b.n, k: if let Rk::Word = b.k { CK::Word(s) } else { CK::Int(s) } });
                    o = b.off + b.n;
                }
            }
            if o < z { v.push(Ck { n: z - o, k: CK::Un }); }
            // an argument without bytes is written as no chunks
            cs = v;
        }
        locs.push(LK::Priv(obs.len()));
        obs.push(Ob { cs, live: true, al, pos: 0 });
    }
    // nothing else is at such a copy (rustc's `noalias` of them and of the result's area): LLVM reads them after it has written elsewhere
    // and what a shared reference is of is written by nobody (`noalias` and `readonly`)
    let mut pairs: Vec<[(usize, u64); 2]> = vec![];
    for (i, &p) in own.iter().chain(&shared).enumerate() { pairs.extend(else_.iter().chain(&own[..i.min(own.len())]).map(|q| [p, *q])); }
    // the area is also apart from what a `&mut` is of, though two of those are not from each other (`-Zmutable-noalias=no`)
    if u.area.is_some_and(|n| n > 0) { pairs.extend(else_[1..].iter().map(|q| [else_[0], *q])); }
    for [(p, n), (q, m)] in pairs {
        for (x, y, n) in [(p, q, m), (q, p, n)] {
            let d = x86::tv_term::bin(&mut a, Op::Sub, x, y, 8);
            let n = konst(&mut a, n);
            facts.push(Fact { t: intern(&mut a, Node::Bin(Op::Lt, d, n)), v: 0 });
        }
    }
    // what comes by its address is off the function's own frame and its return address (`ef_beneath`)
    if u.g.stk > 0 {
        let sp = var(&mut a, V_RSP);
        let k = konst(&mut a, 0u64.wrapping_sub(u.g.stk));
        let low = intern(&mut a, Node::Bin(Op::Add, sp, k));
        for e in cans.iter().filter(|e| e.n > 0) {
            for (x, y, n) in [(low, e.t, e.n), (e.t, low, u.g.stk + 8)] {
                // as `ef_apart::far` reads them: the difference of the two as it stands
                let (d, n) = (intern(&mut a, Node::Bin(Op::Sub, x, y)), konst(&mut a, n));
                facts.push(Fact { t: intern(&mut a, Node::Bin(Op::Lt, d, n)), v: 0 });
            }
        }
    }
    let n = obs.len();
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: s.at, log: vec![], x: vec![], hs: vec![] };
    let st = SSt { frs: vec![SFr { inst, bb: 0, locs, out: true, dest: None, next: None }], obs, log: vec![], mark: (1, n), hint: vec![] };
    Ok((u, Stop { f, a, facts, m, st, nv: 0, cans }))
}

/// Which private locals the call at the node `h` needs to have a place in the frame, and where the machine has them: the callee's cut has a word where MIR has a pointer to one, or takes
/// the local itself in memory. Also those that such a one points to. With each, its size.
pub fn places(h: &x86::ef_walk::Hit, u2: &Fun, c2: &Stop) -> Vec<(x86::ef_state::Spot, u64)> {
    let (st, m, n) = (&h.st, &h.m, h.st.frs.len() - 1);
    let below = |t: usize| x86::ef_match::past(&h.a, t, V_RSP).map(|p| 0u64.wrapping_sub(p)).filter(|p| *p > 0 && *p < 1 << 28);
    let reg = |t: usize| match c2.a.ns[t] { Node::Var(k) => entry_at(h, k), _ => None };
    let fixed = |t: usize| x86::tv_term::known(&h.a, &h.facts, t);
    let mut todo: Vec<(usize, u64)> = vec![];
    for (l, k) in st.frs[n].locs.iter().zip(&c2.st.frs[0].locs) {
        let LK::Priv(o) = l else { continue };
        match k {
            LK::Pub(t, ..) => if let Some(p) = reg(*t).and_then(below) { todo.push((*o, p)); },
            LK::Priv(o2) => for (c, d) in st.obs[*o].cs.iter().zip(&c2.st.obs[*o2].cs) {
                if let (CK::Own { ob, off }, CK::Word(t)) = (&c.k, &d.k) { if let (Some(p), Some(off)) = (reg(*t).and_then(below), fixed(*off)) { todo.push((*ob, p + off)); } }
            },
        }
    }
    let _ = u2;
    let mut v = placed(&h.a, &h.facts, m, st, todo);
    // a local that the callee tells a place from its entry on: MIR's address of it is chosen here. It is below the caller's frame, so no hole of that (size 0)
    if let Some((d, _)) = x86::ef_match::called_from(&h.a, m) {
        let up = if n > 0 { st.frs[n - 1].bb } else { 0 };
        for (loc, (l, k)) in st.frs[n].locs.iter().zip(&c2.st.frs[0].locs).enumerate() {
            let (LK::Priv(o), LK::Priv(o2)) = (l, k) else { continue };
            let p = c2.st.obs[*o2].pos;
            if p > 0 && st.obs[*o].pos == 0 { v.push((x86::ef_state::Spot { root: st.frs[0].inst, up, inst: st.frs[n].inst, loc, pos: p + d }, 0)); }
        }
    }
    v
}

/// The same where the machine is at a system call and MIR, on its way there, has pointers to private locals in what it passes on: the kernel reads and writes the frame, so those are there. The
/// pointers of the last activation and those into the frame among the machine's arguments, each in its order.
pub fn sent(a: &Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) -> Vec<(x86::ef_state::Spot, u64)> {
    let below = |t: usize| x86::ef_match::past(a, t, V_RSP).map(|p| 0u64.wrapping_sub(p)).filter(|p| *p > 0 && *p < 1 << 28);
    let mut ob: Vec<(usize, u64)> = vec![];
    for l in &st.frs.last().unwrap().locs {
        let LK::Priv(o) = l else { continue };
        for c in &st.obs[*o].cs { if let CK::Own { ob: o, off } = c.k { if let Some(off) = x86::tv_term::known(a, facts, off) { if !ob.contains(&(o, off)) { ob.push((o, off)); } } } }
    }
    let k = x86::ef_match::called_from(a, m).map_or(0, |x| x.0);
    let last = m.stk.iter().find(|s| s.off + 8 == k && s.n == 8).map(|s| s.t);
    let mut ps: Vec<u64> = vec![];
    for p in [6, 2, 1, 8, 9].iter().map(|&r| m.g[r]).chain(last).filter_map(below) { if !ps.contains(&p) { ps.push(p); } }
    if ob.len() != ps.len() { return vec![]; }
    placed(a, facts, m, st, ob.into_iter().zip(ps).map(|((o, off), p)| (o, p + off)).collect())
}

/// How many of the bytes `cs` are, by their names, those of the machine's slots from `p` below the return address on.
fn named(a: &Arena, fs: &Vec<Fact>, m: &MS, cs: &[Ck], p: u64) -> usize {
    let (mut at, mut z) = (0u64, 0);
    for c in cs {
        if let (CK::Int(t), Some(s)) = (&c.k, m.stk.iter().find(|s| s.off + at >= p && s.off + at < p + s.n as u64)) {
            let (t, d) = (*t, s.off + at - p);
            // the name that a fact has for a load
            let said = |t: usize| fs.iter().any(|f| f.v == 0 && matches!(a.ns[f.t], Node::Bin(Op::Xor, x, y) if x == t && y == s.t));
            // or the slot has the low bytes of it
            let cut = d == 0 && c.n == s.n as _ && matches!(a.ns[s.t], Node::Low(n, x) if x == t && n as u64 == c.n as u64);
            let is = cut || (t == s.t || said(t)) && d == 0 || match a.ns[t] { Node::Low(n, x) => x == s.t && d == 0 && n as u64 == c.n as u64, Node::Bin(Op::Shr, x, y) => x == s.t && x86::tv_term::as_const(a, y) == Some(8 * d), _ => false };
            if is { z += c.n as usize; }
        }
        at += c.n as u64;
    }
    z
}

/// Whether one of `cs` and the slot at its place, from `p` below the return address on, are two names: each has been given since the last cut, and to two things.
fn other(a: &Arena, fs: &Vec<Fact>, m: &MS, cs: &[Ck], p: u64) -> bool {
    let name = |t: usize| match a.ns[t] { Node::Var(v) => Some(v), Node::Low(_, x) => if let Node::Var(v) = a.ns[x] { Some(v) } else { None }, _ => None };
    let mut at = 0u64;
    cs.iter().any(|c| {
        let q = p - at;
        at += c.n as u64;
        let (CK::Int(t), Some(s)) = (&c.k, m.stk.iter().find(|s| s.off == q && s.n as u64 == c.n as u64)) else { return false };
        matches!((name(*t), name(s.t)), (Some(x), Some(y)) if x != y) && !fs.iter().any(|f| f.v == 0 && matches!(a.ns[f.t], Node::Bin(Op::Xor, x, y) if (x, y) == (*t, s.t)))
    })
}

/// The private arrays of the node `h`, in pieces, that the machine has in its frame: where as many bytes lie side by side in its slots, and say the same where both sides are constant.
/// (With how many bytes of them are the same for sure: the node that tells the most is the one to ask.)
pub fn arrays(h: &x86::ef_walk::Hit) -> (usize, Vec<(x86::ef_state::Spot, u64)>) {
    let mut sure = 0;
    let (st, m) = (&h.st, &h.m);
    let fixed = |t: usize| x86::tv_term::known(&h.a, &h.facts, t);
    // the byte `off` below the return address: whether there is one, and what it is known to be
    let byte = |off: u64| m.stk.iter().find(|s| s.off >= off && s.off - (s.n as u64) < off).map(|s| fixed(s.t).map(|v| (v >> (8 * (s.off - off))) as u8));
    let mut todo: Vec<(usize, u64)> = vec![];
    for l in st.frs.iter().flat_map(|f| &f.locs) {
        let LK::Priv(o) = l else { continue };
        let cs = &st.obs[*o].cs;
        if cs.len() < 3 || cs.iter().any(|c| c.n != cs[0].n || !matches!(c.k, CK::Int(_))) { continue; }
        let n: u64 = cs.iter().map(|c| c.n as u64).sum();
        let vs: Vec<Option<u8>> = cs.iter().flat_map(|c| { let CK::Int(t) = c.k else { unreachable!() }; let v = fixed(t); (0..c.n).map(move |k| if k < 8 { v.map(|v| (v >> (8 * k)) as u8) } else { None }) }).collect();
        let ends = |p: u64| m.stk.iter().any(|s| s.off == p) && m.stk.iter().any(|s| s.off - s.n as u64 == p - n);
        let fit = |p: u64| (0..n).all(|k| match (byte(p - k), vs[k as usize]) { (Some(Some(x)), Some(y)) => x == y, (Some(_), _) => true, _ => false });
        // a register that the function saved for its caller stays there to the end
        let kept = |p: u64| m.stk.iter().any(|s| s.off > p - n && s.off - (s.n as u64) < p && matches!(h.a.ns[s.t], Node::Var(v) if [3, 5, 12, 13, 14, 15].contains(&v.wrapping_sub(x86::tv_sym::V_GPR))));
        let at: Vec<u64> = m.stk.iter().map(|s| s.off).filter(|&p| p >= n && !kept(p) && !todo.iter().any(|x| x.1 == p) && ends(p) && fit(p) && !other(&h.a, &h.facts, m, cs, p)).collect();
        // of more than one, that at which the most bytes are known to be the same: the registers saved beside the array may be anything
        let known = |p: u64| (0..n).filter(|&k| matches!((byte(p - k), vs[k as usize]), (Some(Some(x)), Some(y)) if x == y)).count() + named(&h.a, &h.facts, m, cs, p);
        let most = at.iter().map(|p| known(*p)).max();
        let at: Vec<u64> = if at.len() > 1 { at.into_iter().filter(|p| Some(known(*p)) == most).collect() } else { at };
        // (what MIR has a number for, the frame has too, at least half of it: a few bytes of 0 are in any small number)
        let all = vs.iter().filter(|v| v.is_some()).count();
        if let [p] = at[..] { if most.is_some_and(|k| 2 * k >= all) { todo.push((*o, p)); sure += most.unwrap_or(0); } }
    }
    (sure, placed(&h.a, &h.facts, m, st, todo))
}

/// A private local whose value the machine has put into a hole of its frame ahead of MIR, as where it keeps a value over a call of the allocator: with its place there MIR writes the same bytes. Of
/// several that hold it, as a value goes from hand to hand, the outermost.
pub fn spilled(h: &x86::ef_walk::Hit) -> Vec<(x86::ef_state::Spot, u64)> {
    let (st, m) = (&h.st, &h.m);
    let mut a = Arena { ns: h.a.ns.clone() };
    let below = |t: usize| x86::ef_match::past(&h.a, t, V_RSP).map(|p| 0u64.wrapping_sub(p)).filter(|p| *p > 0 && *p < 1 << 28);
    let ws: Vec<(u64, u8, usize)> = m.log.iter().filter(|w| !st.log.iter().any(|x| x.at == w.at)).filter_map(|w| Some((below(w.at)?, w.n, w.t))).collect();
    let mut todo: Vec<(usize, u64)> = vec![];
    for l in st.frs.iter().flat_map(|f| &f.locs) {
        let LK::Priv(o) = l else { continue };
        let ob = &st.obs[*o];
        if !ob.live || ob.cs.is_empty() || ob.cs.iter().map(|c| c.n).sum::<usize>() < 16 { continue; }
        for (p, _, _) in &ws {
            if todo.iter().any(|x| x.1 == *p) { continue; }
            let mut d = 0;
            let all = ob.cs.iter().all(|c| {
                let q = p.wrapping_sub(d);
                d += c.n as u64;
                // (what nobody reads any more is not known)
                if let CK::Any = c.k { return ws.iter().any(|w| w.0 == q && w.1 as usize == c.n); }
                let (CK::Int(t) | CK::Word(t)) = c.k else { return false };
                // (a part of what one write has put there)
                let Some(w) = ws.iter().rev().find(|w| q <= w.0 && q + w.1 as u64 >= w.0 + c.n as u64) else { return false };
                let x = bin_c(&mut a, Op::Shr, w.2, 8 * (w.0 - q), 8);
                let x = if c.n < 8 { x86::tv_term::low(&mut a, c.n as u8, x) } else { x };
                trial::same(&mut a, &h.facts, x, t, x86::ef_same::NEST)
            });
            if all { todo.push((*o, *p)); }
        }
    }
    placed(&h.a, &h.facts, m, st, todo)
}

/// The locals of `todo`, each at so many bytes below the return address, and those that they point to.
fn placed(a: &Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, mut todo: Vec<(usize, u64)>) -> Vec<(x86::ef_state::Spot, u64)> {
    let n = st.frs.len() - 1;
    let mut v: Vec<(x86::ef_state::Spot, u64)> = vec![];
    let of = |o: usize| (0..=n).find_map(|i| st.frs[i].locs.iter().position(|l| matches!(l, LK::Priv(x) if *x == o)).map(|loc| (i, loc)));
    let below = |t: usize| x86::ef_match::past(a, t, V_RSP).map(|p| 0u64.wrapping_sub(p)).filter(|p| *p > 0 && *p < 1 << 28);
    let fixed = |t: usize| x86::tv_term::known(a, facts, t);
    let mut i = 0;
    while i < todo.len() {
        let (o, p) = todo[i];
        i += 1;
        // what the machine has where the object holds a pointer to another
        let mut d = 0;
        for c in &st.obs[o].cs {
            if let CK::Own { ob, off } = c.k {
                let t = m.stk.iter().find(|s| s.off + d == p && s.n == 8).map(|s| s.t).or_else(|| m.log.iter().rev().find(|w| below(w.at).is_some_and(|q| q + d == p) && w.n == 8).map(|w| w.t));
                if let (Some(q), Some(off)) = (t.and_then(below), fixed(off)) { if !todo.iter().any(|x| x.0 == ob) { todo.push((ob, q + off)); } }
            }
            d += c.n as u64;
        }
        let Some((f, loc)) = of(o) else { continue };
        if d == 0 { continue; }
        let up = if f > 0 { st.frs[f - 1].bb } else { 0 };
        v.push((x86::ef_state::Spot { root: st.frs[0].inst, up, inst: st.frs[f].inst, loc, pos: p }, d));
    }
    v
}

/// The cut without what it says of the places `gone`.
pub fn forget(c: &mut Stop, gone: &[usize]) {
    c.cans.retain(|e| !gone.contains(&e.t));
    let has = |t: usize| gone.iter().any(|g| reaches(&c.a, t, *g, 6));
    let keep: Vec<bool> = c.facts.iter().map(|f| !(f.v == 0 && matches!(c.a.ns[f.t], Node::Bin(Op::Lt, d, _) if matches!(c.a.ns[d], Node::Bin(..))) && has(f.t))).collect();
    let mut i = 0;
    c.facts.retain(|_| { i += 1; keep[i - 1] });
}

/// The bytes that a reference to a sized type is of.
fn referent(c: &Cx, t: ctmir::mir::Ty) -> Option<u64> {
    match &c.m.tys.iter().find(|x| x.id == t)?.kind { TyKind::RigidTy(RigidTy::Ref(_, p, _)) => x_szal(c, *p).map(|z| z.0 as u64).filter(|n| *n > 0), _ => None }
}

/// The places of the entry `c` that the node at a call of it does not know to be readable.
pub fn unknown(h: &x86::ef_walk::Hit, c: &Stop) -> Vec<usize> {
    c.cans.iter().filter(|e| e.w.is_none() && !matches!(c.a.ns[e.t], Node::Var(k) if entry_at(h, k).is_some_and(|t| x86::ef_cans::has_can(&h.a, &h.facts, t, e.n)))).map(|e| e.t).collect()
}

/// What MIR has to itself by the names that the facts give what is in memory: an array that was read at an index is a row of loads since (`ef_tabled`), and a cut would name each word twice.
pub fn by_name(h: &mut x86::ef_walk::Hit) {
    let to: BTreeMap<usize, usize> = h.facts.iter().filter(|f| f.v == 0).filter_map(|f| match h.a.ns[f.t] { Node::Bin(Op::Xor, l, t) if matches!(h.a.ns[l], Node::Load(..)) => Some((l, t)), _ => None }).collect();
    for o in &mut h.st.obs { for c in &mut o.cs { if let CK::Int(t) = c.k { if let Some(u) = to.get(&t) { *c = Ck { n: c.n, k: CK::Int(*u) }; } } } }
}

/// The places that the facts say may be read, over the terms that a cut has anyway.
fn cans(h: &x86::ef_walk::Hit, t: &mut Tr) -> Vec<Rd> {
    let mut v: Vec<Rd> = vec![];
    for f in &h.facts {
        let Node::Can(_, p, l) = h.a.ns[f.t] else { continue };
        let Node::Const(n) = h.a.ns[l] else { continue };
        if f.v != 1 { continue; }
        let Some(p) = t.old(p) else { continue };
        match v.iter_mut().find(|e| e.t == p) { Some(e) => e.n = e.n.max(n), None => v.push(Rd { t: p, n, w: None, h: 0 }) }
    }
    v
}

/// Of the places that may be read, how much is known to be alive where nothing is said of what is there: a block that is made next lies elsewhere.
fn lives(h: &x86::ef_walk::Hit, t: &mut Tr, cans: &mut [Rd]) {
    for f in &h.facts {
        let Node::Live(p, l) = h.a.ns[f.t] else { continue };
        let Node::Const(n) = h.a.ns[l] else { continue };
        if f.v != 1 { continue; }
        let Some(p) = t.old(p) else { continue };
        for e in cans.iter_mut().filter(|e| e.t == p && e.w.is_none()) { e.h = e.h.max(n.min(e.n)); }
    }
}

/// What is at the node's term `at`, the cut's `p`, and whether the bytes are known to be none of the allocator's.
fn told(h: &x86::ef_walk::Hit, cans: &mut Vec<Rd>, at: usize, p: usize, o: x86::ef_act::Old) {
    // of a word and its first bytes the word says more
    if cans.iter().any(|e| e.t == p && e.w.is_some_and(|w| w.n > o.n)) { return; }
    let h = if x86::ef_cans::has_live(&h.a, &h.facts, at, o.n as u64) || x86::ef_parts::in_parts(&h.a, &h.facts, at, o.n as u64) { o.n as u64 } else { 0 };
    match cans.iter_mut().find(|e| e.t == p) { Some(e) => { e.w = Some(o); e.n = e.n.max(o.n as u64); e.h = h; } None => cans.push(Rd { t: p, n: o.n as u64, w: Some(o), h }) }
}

/// To the places of a site before something that writes nothing its caller knows of: what is in each word there that the site has a name for.
fn olds(h: &x86::ef_walk::Hit, u: &Fun, t: &mut Tr, cans: &mut Vec<Rd>) {
    let loads = |t: &Tr| -> Vec<(usize, usize)> { t.to.iter().filter(|(x, _)| **x < h.a.ns.len() && matches!(h.a.ns[**x], Node::Load(..))).map(|(x, y)| (*x, *y)).collect() };
    for (l, x) in loads(t) { if let Node::Load(_, at) = h.a.ns[l] { if !matches!(t.b.ns[x], Node::Const(_)) { t.reach(at, 3); } } }
    let ls = loads(t);
    let mut a = Arena { ns: h.a.ns.clone() };
    // what is alive is off the area lent: the walk says so where the machine reads next
    let fs = x86::ef_lent::off_lent(vstd::prelude::Ghost::assume_new(), vstd::prelude::Ghost::assume_new(), u, &mut a, h.facts.clone(), &h.m.log);
    for (l, x) in ls {
        let Node::Load(n, at) = h.a.ns[l] else { continue };
        if matches!(t.b.ns[x], Node::Const(_)) { continue; }
        let Some(p) = t.old(at) else { continue };
        if p >= x && !matches!(t.b.ns[x], Node::Var(_)) { continue; }
        if !x86::ef_cans::has_can(&h.a, &h.facts, at, n as u64) || x86::ef_logs::read(&mut a, &fs, &h.m.log, at, n) != Some(l) { continue; }
        told(h, cans, at, p, x86::ef_act::Old { n, t: x });
    }
    // and what the facts say is a number there: MIR has gone the way of it, and the machine is yet to read it
    for f in &h.facts {
        let Node::Load(n, at) = h.a.ns[f.t] else { continue };
        if n != 8 || t.to.contains_key(&f.t) { continue; }
        let Some(p) = t.near(at) else { continue };
        if cans.iter().any(|e| e.t == p && e.w.is_some()) || !x86::ef_cans::has_can(&h.a, &h.facts, at, n as u64) || x86::ef_logs::read(&mut a, &fs, &h.m.log, at, n) != Some(f.t) { continue; }
        let x = konst(&mut t.b, f.v);
        told(h, cans, at, p, x86::ef_act::Old { n, t: x });
    }
}

/// What is known of a term that is the value of a variable is said of the variable too: a join asks for it by that name.
fn renamed(b: &mut Arena, facts: &mut Vec<Fact>) {
    let name = |b: &Arena, t: usize| match b.ns[t] { Node::Var(_) => true, Node::Low(_, x) => matches!(b.ns[x], Node::Var(_)), _ => false };
    let same: Vec<(usize, usize)> = facts.iter().filter(|f| f.v == 1).filter_map(|f| match b.ns[f.t] { Node::Bin(Op::Eq, x, y) => Some((x, y)), _ => None })
        .flat_map(|(x, y)| [(x, y), (y, x)]).filter(|e| !name(b, e.0) && !matches!(b.ns[e.0], Node::Const(_)) && name(b, e.1)).collect();
    for i in 0..facts.len() {
        let f = facts[i];
        let (op, x, y) = match b.ns[f.t] { Node::Bin(op, x, y) if matches!(op, Op::Lt | Op::Eq) => (op, x, y), _ => continue };
        for &(u, w) in &same {
            if (x == u) == (y == u) || x == w || y == w { continue; }
            let t = x86::tv_term::bin(b, op, if x == u { w } else { x }, if y == u { w } else { y }, 8);
            if !matches!(b.ns[t], Node::Const(_)) && !facts.iter().any(|g| (g.t, g.v) == (t, f.v)) { facts.push(Fact { t, v: f.v }); }
        }
    }
}

/// How large a value that was read may be, which its variable no longer tells.
fn small(h: &x86::ef_walk::Hit, t: &mut Tr, facts: &mut Vec<Fact>) {
    let vs: Vec<(usize, usize)> = t.to.iter().filter(|(x, y)| **x < h.a.ns.len() && matches!(t.b.ns[**y], Node::Var(k) if k >= V_CUT)).map(|(x, y)| (*x, *y)).collect();
    // a value that only facts about terms without a name here fix
    let whole: Vec<(usize, usize)> = t.to.iter().filter(|(x, y)| **x < h.a.ns.len() && matches!(h.a.ns[**x], Node::Var(_)) && matches!(t.b.ns[**y], Node::Var(_))).map(|(x, y)| (*x, *y)).collect();
    for (x, y) in whole {
        let (lo, hi) = x86::tv_term::range(&h.a, &h.facts, x);
        if lo == hi && x86::tv_term::known(&t.b, facts, y).is_none() { facts.push(Fact { t: y, v: lo }); }
        // or keep small: a count that is an argument, which the counter has come to and which has no name after this
        if lo < hi && hi < 0x1_0000 && matches!(h.a.ns[x], Node::Var(k) if (V_GPR..V_CUT).contains(&k)) && x86::tv_term::range(&t.b, facts, y).1 > hi { facts.push(Fact { t: x86::tv_term::bin_c(&mut t.b, Op::Lt, y, hi + 1, 8), v: 1 }); }
        // or keep from 0
        if 0 < lo && lo < hi && matches!(h.a.ns[x], Node::Var(k) if k >= V_GPR) && x86::tv_term::range(&t.b, facts, y).0 == 0 {
            let z = konst(&mut t.b, 0);
            facts.push(Fact { t: x86::tv_term::bin(&mut t.b, Op::Eq, y, z, 8), v: 0 });
        }
    }
    let mut a = Arena { ns: h.a.ns.clone() };
    // the byte of a choice by a condition that is the byte of another word
    let wide: Vec<(usize, usize)> = vs.iter().copied().filter(|e| x86::tv_term::range(&h.a, &h.facts, e.0).1 > 0xff).collect();
    for &(x, y) in wide.iter().filter(|e| choice(&h.a, e.0)) {
        for &(u, w) in &wide {
            if u == x || !reaches(&h.a, x, u, 6) { continue; }
            let (p, q) = (x86::tv_term::low(&mut a, 1, x), x86::tv_term::low(&mut a, 1, u));
            if !trial::same(&mut a, &h.facts, p, q, x86::ef_same::NEST) { continue; }
            let (p, q) = (x86::tv_term::low(&mut t.b, 1, y), x86::tv_term::low(&mut t.b, 1, w));
            let f = x86::tv_term::bin(&mut t.b, Op::Eq, p, q, 8);
            if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); }
        }
    }
    // or that of a sum that has a name, or got a variable
    let sums: Vec<(usize, usize)> = t.to.iter().filter(|(x, y)| **x < h.a.ns.len() && matches!(t.b.ns[**y], Node::Low(1, s) if matches!(t.b.ns[s], Node::Bin(Op::Add, ..))) || matches!(t.b.ns[**y], Node::Var(k) if k >= V_CUT) && matches!(h.a.ns[**x], Node::Low(1, s) if matches!(h.a.ns[s], Node::Bin(Op::Add, ..)))).map(|(x, y)| (*x, *y)).collect();
    // or a byte with a name: a condition that the machine has set in the low byte of a register with something else in it
    let bytes: Vec<(usize, usize)> = vs.iter().copied().filter(|e| x86::tv_term::range(&h.a, &h.facts, e.0).1 <= 0xff).collect();
    let said = |x: usize| h.facts.iter().any(|f| f.v == 1 && matches!(h.a.ns[f.t], Node::Bin(Op::Eq, l, r) if matches!(h.a.ns[l], Node::Low(1, z) if z == x) && x86::tv_term::range(&h.a, &h.facts, r).1 <= 1));
    for (x, y) in vs.iter().copied().filter(|e| matches!(h.a.ns[e.0], Node::Bin(Op::Or, ..)) || said(e.0)).collect::<Vec<_>>() {
        let p = x86::tv_term::low(&mut a, 1, x);
        for &(u, w) in &bytes {
            for not in [false, true] {
                // (or its opposite, where MIR has yet to turn it round)
                if not && x86::tv_term::range(&h.a, &h.facts, u).1 != 1 { continue; }
                let q = if not { x86::tv_term::bin_c(&mut a, Op::Eq, u, 0, 8) } else { u };
                if !trial::same(&mut a, &h.facts, p, q, if reaches(&h.a, x, u, 6) { x86::ef_same::NEST } else { 1 }) { continue; }
                let p = x86::tv_term::low(&mut t.b, 1, y);
                let w = if not { x86::tv_term::bin_c(&mut t.b, Op::Eq, w, 0, 8) } else { w };
                let f = x86::tv_term::bin(&mut t.b, Op::Eq, p, w, 8);
                if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); }
            }
        }
    }
    let words = vs.iter().filter(|e| matches!(h.a.ns[e.0], Node::Bin(Op::Or, ..)) || matches!(h.a.ns[e.0], Node::Bin(..)) && wide.contains(e));
    for &(x, y) in words {
        for &(u, w) in &sums {
            if u == x { continue; }
            let p = x86::tv_term::low(&mut a, 1, x);
            if !trial::same(&mut a, &h.facts, p, u, 1) { continue; }
            let p = x86::tv_term::low(&mut t.b, 1, y);
            let f = x86::tv_term::bin(&mut t.b, Op::Eq, p, w, 8);
            if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); }
        }
    }
    for (x, y) in vs {
        let mut top = x86::tv_term::range(&h.a, &h.facts, x).1;
        // (a borrow is a bit, though each step of it is cut to a byte or to 2)
        if (2..=0xffff).contains(&top) { let z = x86::tv_mx::simp(&mut a, &h.facts, x, 16); top = top.min(x86::tv_term::range(&a, &h.facts, z).1); }
        if top == 1 && !matches!(h.a.ns[x], Node::Var(_) | Node::Const(_)) { let f = x86::tv_term::bin_c(&mut t.b, Op::Lt, y, 2, 8); if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); } }
        let mut cs: Vec<u64> = lows(&mut a, &h.facts, 4, x).into_iter().collect();
        if cs.is_empty() && choice(&a, x) { cs = consts(&a, &h.facts, x, 4).into_iter().collect(); }
        if let Some(c) = cs.into_iter().find(|&c| { let k = konst(&mut a, c); trial::same(&mut a, &h.facts, x, k, x86::ef_same::NEST) }) { if !facts.iter().any(|g| g.t == y) { facts.push(Fact { t: y, v: c }); } continue; }
        // that the byte of a sum is not 0: where the facts have it, the sum's parts may have no name after this
        let l = x86::tv_term::low(&mut a, 1, x);
        if matches!(a.ns[l], Node::Low(1, z) if matches!(a.ns[z], Node::Bin(Op::Add, ..))) {
            let z = x86::tv_term::bin_c(&mut a, Op::Eq, l, 0, 8);
            if trial::is(&mut a, &h.facts, z, 0) {
                let l = if top <= 0xff { y } else { x86::tv_term::low(&mut t.b, 1, y) };
                let f = x86::tv_term::bin_c(&mut t.b, Op::Eq, l, 0, 8);
                if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 0 }); }
            }
        }
        for (n, m) in [(4, 0xffff_ffff), (2, 0xffff), (1, 0xffu64)] {
            if top <= m && n > 1 { continue; }
            if let Some(c) = lows(&mut a, &h.facts, n, x) { let f = x86::tv_term::low(&mut t.b, n, y); if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: c }); } }
        }
        for c in [0x100, 0x1_0000, 0x1_0000_0000u64] {
            if top >= c { continue; }
            let f = x86::tv_term::bin_c(&mut t.b, Op::Lt, y, c, 8);
            if !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); }
        }
    }
}

/// What an address is the sum of, in one order, and a constant.
fn place(a: &Arena, t: usize) -> (Vec<usize>, u64) { let (mut v, c) = join::flat(a, t); v.sort(); (v, c) }

/// A counter by which the cut has what is left of a count is below it, where that is so: MIR will ask, and the machine has asked of what is left.
fn below(h: &x86::ef_walk::Hit, t: &mut Tr, facts: &mut Vec<Fact>) {
    for (u, n) in t.left.clone() {
        let mut a = Arena { ns: h.a.ns.clone() };
        let q = x86::tv_term::bin(&mut a, Op::Lt, u, n, 8);
        if !trial::is(&mut a, &h.facts, q, 1) { continue; }
        let (u, n) = (t.term(u), t.term(n));
        let f = x86::tv_term::bin(&mut t.b, Op::Lt, u, n, 8);
        if !matches!(t.b.ns[f], Node::Const(_)) && !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); }
    }
}

/// Two words read one across the other, as where a value goes from place to place by its tag and by the rest of it: each byte that they share. By names of their own nothing tells it.
fn across(h: &x86::ef_walk::Hit, t: &mut Tr, facts: &mut Vec<Fact>) {
    let vs: Vec<(Vec<usize>, u64, u8, usize)> = t.to.iter().filter(|(x, y)| **x < h.a.ns.len() && matches!(t.b.ns[**y], Node::Var(k) if k >= V_CUT)).filter_map(|(x, y)| {
        let Node::Load(n, at) = h.a.ns[*x] else { return None };
        let (b, c) = place(&h.a, at);
        Some((b, c, n, *y))
    }).collect();
    for x in &vs { for y in &vs {
        // `y` begins inside of `x`
        let d = y.1.wrapping_sub(x.1);
        if x.0 != y.0 || d == 0 || d >= x.2 as u64 { continue; }
        for i in 0..(x.2 as u64 - d).min(y.2 as u64) {
            let (p, q) = (bin_c(&mut t.b, Op::Shr, x.3, 8 * (d + i), 8), bin_c(&mut t.b, Op::Shr, y.3, 8 * i, 8));
            let (p, q) = (x86::tv_term::low(&mut t.b, 1, p), x86::tv_term::low(&mut t.b, 1, q));
            let f = x86::tv_term::bin(&mut t.b, Op::Eq, p, q, 8);
            if !matches!(t.b.ns[f], Node::Const(_)) && !facts.iter().any(|g| g.t == f) { facts.push(Fact { t: f, v: 1 }); }
        }
    } }
}

/// The same of what the last cut knew, where nothing was written since.
fn stays(h: &x86::ef_walk::Hit, t: &mut Tr, cans: &mut Vec<Rd>) {
    let mut a = Arena { ns: h.a.ns.clone() };
    for f in &h.facts {
        if f.v != 0 { continue; }
        // of what is held it is known outright
        let d = match h.a.ns[f.t] { Node::Bin(Op::Mul, v, d) if matches!(h.a.ns[v], Node::Live(..)) => d, _ => f.t };
        let Node::Bin(Op::Xor, l, x) = h.a.ns[d] else { continue };
        let Node::Load(n, at) = h.a.ns[l] else { continue };
        let Some(p) = t.near(at) else { continue };
        if cans.iter().any(|e| e.t == p && e.w.is_some_and(|w| w.n >= n)) { continue; }
        if !x86::ef_cans::has_can(&h.a, &h.facts, at, n as u64) || x86::ef_logs::read(&mut a, &h.facts, &h.m.log, at, n) != Some(l) { continue; }
        // a word of which only the halves have names
        if n == 8 && t.old(x).is_none() {
            let u = bin_c(&mut a, Op::Shr, x, 32, 8);
            let (lo, hi) = (x86::tv_term::low(&mut a, 4, x), x86::tv_mx::simp(&mut a, &h.facts, u, 16));
            let mut some = false;
            for (y, d) in [(lo, 0), (hi, 4)] {
                if y >= h.a.ns.len() { continue; }
                let Some(y) = t.old(y) else { continue };
                let (at, p) = (bin_c(&mut a, Op::Add, at, d, 8), bin_c(&mut t.b, Op::Add, p, d, 8));
                if at < h.a.ns.len() || d == 0 { told(h, cans, at, p, x86::ef_act::Old { n: 4, t: y }); some = true; }
            }
            if some { continue; }
        }
        let Some(x) = t.near(x) else { continue };
        told(h, cans, at, p, x86::ef_act::Old { n, t: x });
    }
}

/// The same of the words that the facts give one value: of these no comparison is left to say.
fn fixed(h: &x86::ef_walk::Hit, t: &mut Tr, cans: &mut Vec<Rd>) {
    let mut a = Arena { ns: h.a.ns.clone() };
    for f in &h.facts {
        let (l, c) = match h.a.ns[f.t] {
            Node::Load(..) => (f.t, f.v),
            Node::Bin(Op::Eq, l, c) if f.v == 1 => match (h.a.ns[l], h.a.ns[c]) { (Node::Load(..), Node::Const(c)) => (l, c), _ => continue },
            _ => continue,
        };
        let Node::Load(n, at) = h.a.ns[l] else { continue };
        let Some(p) = t.near(at) else { continue };
        if cans.iter().any(|e| e.t == p && e.w.is_some_and(|w| w.n >= n)) { continue; }
        if !x86::ef_cans::has_can(&h.a, &h.facts, at, n as u64) || x86::ef_logs::read(&mut a, &h.facts, &h.m.log, at, n) != Some(l) { continue; }
        let x = konst(&mut t.b, c);
        told(h, cans, at, p, x86::ef_act::Old { n, t: x });
    }
}

/// The same of an array of MIR's own that is a copy of a local in the frame, by whose words the machine has it: it reads the local where MIR reads the copy, at an index that a cut knows no more.
fn doubled(h: &x86::ef_walk::Hit, t: &mut Tr, cans: &mut Vec<Rd>) {
    let mut a = Arena { ns: h.a.ns.clone() };
    let places: Vec<(usize, u64)> = h.st.frs.iter().flat_map(|f| &f.locs).filter_map(|l| if let LK::Pub(p, n, _) = l { Some((*p, *n as u64)) } else { None }).collect();
    let copies: Vec<usize> = h.st.frs.iter().flat_map(|f| &f.locs).filter_map(|l| if let LK::Priv(o) = l { Some(*o) } else { None }).filter(|o| h.st.obs[*o].live && h.st.obs[*o].cs.len() > 1).collect();
    for o in copies {
        let Some(cs) = h.st.obs[o].cs.iter().map(|c| if let CK::Int(x) = c.k { Some((c.n as u64, x)) } else { None }).collect::<Option<Vec<_>>>() else { continue };
        let all: u64 = cs.iter().map(|c| c.0).sum();
        if cs.iter().all(|c| matches!(h.a.ns[c.1], Node::Const(_))) || cs.iter().any(|c| ![1, 2, 4, 8].contains(&c.0)) { continue; }
        for (b, n) in &places {
            if *n < all { continue; }
            let Some(q) = t.near(*b) else { continue };
            let mut d = 0;
            let mut found = vec![];
            for (n, x) in &cs {
                let at = bin_c(&mut a, Op::Add, *b, d, 8);
                if x86::ef_logs::read(&mut a, &h.facts, &h.m.log, at, *n as u8) != Some(*x) { break; }
                let Some(y) = t.near(*x) else { break };
                found.push((bin_c(&mut t.b, Op::Add, q, d, 8), *n, y));
                d += n;
            }
            if d != all { continue; }
            for (p, n, y) in found {
                if cans.iter().any(|e| e.t == p && e.w.is_some()) { continue; }
                let w = Some(x86::ef_act::Old { n: n as u8, t: y });
                match cans.iter_mut().find(|e| e.t == p) { Some(e) => { e.w = w; e.n = e.n.max(n); e.h = 0; } None => cans.push(Rd { t: p, n, w, h: 0 }) }
            }
        }
    }
}

/// The same of what was written since the last cut.
fn news(h: &x86::ef_walk::Hit, t: &mut Tr, cans: &mut Vec<Rd>) {
    let mut a = Arena { ns: h.a.ns.clone() };
    for w in &h.m.log {
        if !x86::ef_cans::has_can(&h.a, &h.facts, w.at, w.n as u64) { continue; }
        let Some(r) = x86::ef_logs::read(&mut a, &h.facts, &h.m.log, w.at, w.n) else { continue };
        if r != w.t && !trial::same(&mut a, &h.facts, r, w.t, 1) { continue; }
        let (p, x) = (t.near(w.at), t.near(w.t));
        let x = x.or_else(|| p.and_then(|_| t.astride(w.t)));
        if std::env::var("NEWS").is_ok() { eprintln!("  NEWS {:x} {} := {} : {p:?} {x:?}", h.m.pc, show(&h.a, w.at, 8), show(&h.a, w.t, 8)); }
        let (Some(p), Some(x)) = (p, x) else { continue };
        told(h, cans, w.at, p, x86::ef_act::Old { n: w.n, t: x });
    }
}

/// Which functions write nothing but their own frame, and call only such, or the routines that give a block back: by the instructions, so holes are to be looked at besides.
pub fn stills(img: &Image, ss: &[Sym], us: &mut [Fun], at: &[usize], calls: &[Vec<usize>], ts: &[Vec<u64>], ds: &[u64], rts: &[(Rou, u64)]) {
    let far = |o: &Opnd| matches!(o, Opnd::Mem(m) if m.rip || !matches!(m.base, Some(Gpr::Rsp)));
    let quiet = |t: &u64| ds.contains(t) || at.iter().any(|&k| ss[k].at == *t) || rts.iter().any(|r| r.1 == *t && matches!(r.0, Rou::Dealloc | Rou::Free { .. } | Rou::Exit));
    for k in 0..us.len() {
        let s = &ss[at[k]];
        us[k].still = us[k].area.is_none() && us[k].hs.is_empty() && dis(&bytes(img, s.at, s.size), s.at).iter().all(|(_, i)| match i {
            Instr::Alu { op, dst, .. } => matches!(op, Alu::Cmp | Alu::Test) || !far(dst),
            Instr::Mov { dst, .. } | Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Setcc { dst, .. } | Instr::Pop { dst } | Instr::Sse { dst, .. } => !far(dst),
            Instr::Bit { op, dst, .. } => matches!(op, x86::isa::BitOp::Bt) || !far(dst),
            Instr::Xchg { a, .. } => !far(a),
            Instr::Syscall | Instr::RepMovs { .. } | Instr::RepStos { .. } | Instr::Atomic { .. } => false,
            Instr::Call { t: Target::Direct(t) } | Instr::Jmp { t: Target::Direct(t) } | Instr::Jcc { t, .. } => (s.at <= *t && *t < s.at + s.size) || quiet(t),
            // the words that it loads may be of data, too
            Instr::Call { t: Target::Ind(_) } | Instr::Jmp { t: Target::Ind(_) } => ts[k].iter().all(|t| quiet(t) || (s.at..s.at + s.size).contains(t) || !ss.iter().any(|x| x.at == *t) && !rts.iter().any(|r| r.1 == *t)),
            _ => true,
        });
        // and which give no block back
        let mine = |t: &u64| ds.contains(t) || at.iter().any(|&k| ss[k].at == *t) || rts.iter().any(|r| r.1 == *t && matches!(r.0, Rou::Alloc | Rou::Zeroed { .. } | Rou::Exit));
        us[k].keeps = dis(&bytes(img, s.at, s.size), s.at).iter().all(|(_, i)| match i {
            Instr::Syscall => false,
            Instr::Call { t: Target::Direct(t) } | Instr::Jmp { t: Target::Direct(t) } | Instr::Jcc { t, .. } => (s.at <= *t && *t < s.at + s.size) || mine(t),
            Instr::Call { t: Target::Ind(_) } | Instr::Jmp { t: Target::Ind(_) } => ts[k].iter().all(|t| mine(t) || (s.at..s.at + s.size).contains(t) || !ss.iter().any(|x| x.at == *t) && !rts.iter().any(|r| r.1 == *t)),
            _ => true,
        });
    }
    while let Some(k) = (0..us.len()).find(|&k| us[k].keeps && calls[k].iter().any(|&j| !us[j].keeps)) { us[k].keeps = false; }
    settle(us, calls);
}

/// A still function calls none that is not; those that stop being so.
pub fn settle(us: &mut [Fun], calls: &[Vec<usize>]) -> Vec<usize> {
    let mut v = vec![];
    while let Some(k) = (0..us.len()).find(|&k| us[k].still && (!us[k].hs.is_empty() || calls[k].iter().any(|&j| !us[j].still))) { us[k].still = false; v.push(k); }
    v
}

/// The entries of the panic code, each after those that its runs end in.
pub fn dies(img: &Image, ss: &[Sym]) -> Vec<u64> {
    let (mut v, mut left) = (vec![], ss.iter().filter(|s| s.name.contains("panic") || s.name.contains("_fail") || s.name.contains("alloc_error") || s.name.contains("handle_error") || s.name.contains("overflow") || s.name.contains("not_match")).map(|s| s.at).collect::<Vec<_>>());
    loop {
        let n = v.len();
        left.retain(|&x| { v.push(x); let ok = check_dies(img, &v, 10_000); if !ok { v.pop(); } !ok });
        if v.len() == n { return v; }
    }
}

// ---- calls ----

/// The functions that the code of each calls or jumps to, by address: also through a word of the image, or a register loaded from one.
pub fn targets(img: &Image, s: &Sym) -> Vec<u64> {
    let far = |t: &u64| *t < s.at || *t >= s.at + s.size || *t == s.at;
    let is = dis(&bytes(img, s.at, s.size), s.at);
    let end = |k: usize| is.get(k + 1).map_or(s.at + s.size, |x| x.0);
    let mut v: Vec<u64> = is.iter().enumerate().filter_map(|(k, (_, i))| { let word = |o: &Opnd| match o { Opnd::Mem(m) if m.rip => word_at(img, end(k).wrapping_add(m.disp as u64)), _ => None }; match i {
        Instr::Call { t: Target::Direct(t) } | Instr::Jmp { t: Target::Direct(t) } | Instr::Jcc { t, .. } if far(t) => Some(*t),
        Instr::Call { t: Target::Ind(o) } | Instr::Jmp { t: Target::Ind(o) } => word(o),
        Instr::Mov { src, .. } => word(src),
        _ => None,
    } }).collect();
    v.sort();
    v.dedup();
    v
}

/// The word that the file has at `at`.
fn word_at(img: &Image, at: u64) -> Option<u64> {
    let g = img.segs.iter().find(|g| !g.w && g.vaddr <= at && at - g.vaddr + 8 <= g.data.len() as u64)?;
    let o = (at - g.vaddr) as usize;
    Some(u64::from_le_bytes(g.data[o..o + 8].try_into().unwrap()))
}

/// Sets `need` to the stack of the function and that of what it calls, with 16 bytes for each call, which a tail jump asks for, and 48 for a routine of the runtime. A function that calls itself has `rec` for each of its other activations; one that comes back to itself through another
/// keeps its own frame, so its calls are refused.
pub fn needs(us: &mut [Fun], to: &[Vec<usize>]) {
    fn go(k: usize, us: &[Fun], to: &[Vec<usize>], got: &mut Vec<Option<u64>>, open: &mut Vec<usize>) -> u64 {
        if let Some(n) = got[k] { return n; }
        if open.contains(&k) { return 0; }
        open.push(k);
        let n = us[k].g.stk + to[k].iter().filter(|&&j| j != k).map(|&j| go(j, us, to, got, open) + 126 * us[j].rec + 16).max().unwrap_or(0);
        open.pop();
        got[k] = Some(n);
        n
    }
    for (k, u) in us.iter_mut().enumerate() { if to[k].contains(&k) { u.rec = u.g.stk.max(16); } }
    let mut got = vec![None; us.len()];
    let ns: Vec<u64> = (0..us.len()).map(|k| go(k, us, to, &mut got, &mut vec![])).collect();
    for (u, n) in us.iter_mut().zip(ns) { u.need = n + 48; }
}

/// Terms of one arena in another without memory: what reads memory, or is a variable of the piece, becomes a new variable. `part`: what the facts make of a term, for the terms to be
/// named (0 bytes) and the low bytes of those; terms of one value get one variable.
struct Tr<'a> { a: &'a Arena, all: std::collections::BTreeSet<usize>, a2: Arena, fs: &'a Vec<Fact>, part: BTreeMap<usize, (u8, usize)>, plus: BTreeMap<usize, (u8, usize, u64)>, both: BTreeMap<usize, (usize, usize)>, same: BTreeMap<usize, usize>, mem: Option<&'a Vec<Wr>>, b: Arena, to: BTreeMap<usize, usize>, nv: usize, wide: BTreeMap<usize, (u8, usize)>, over: BTreeMap<usize, (u64, usize)>, left: Vec<(usize, usize)> }

/// The low `n` bytes of `x`, if the facts fix them: of a choice by a condition, that both cases are the one constant, too.
pub fn lows(a: &mut Arena, fs: &Vec<Fact>, n: u8, x: usize) -> Option<u64> {
    let l = x86::tv_term::low(a, n, x);
    let l = x86::tv_mx::simp(a, fs, l, 16);
    // what the rewriting brought to light the facts may tell
    if let Some(c) = x86::tv_term::known(a, fs, l) { return Some(c); }
    match a.ns[l] {
        Node::Const(c) => Some(c),
        _ if n == 1 && choice(a, x) => consts(a, fs, x, 4).into_iter().filter(|c| *c <= 0xff).find(|&c| { let k = konst(a, c); trial::same(a, fs, l, k, x86::ef_same::NEST) }),
        // a branch may have told it as an order: not over 0
        _ if n == 1 && fs.iter().any(|f| match a.ns[f.t] { Node::Bin(Op::Lt, z, y) => y == l && a.ns[z] == Node::Const(0) && f.v == 0, Node::Bin(Op::Eq, y, z) => y == l && a.ns[z] == Node::Const(0) && f.v != 0, _ => false }) => Some(0),
        _ => None,
    }
}

/// The term `t` is made of `u`, to the depth `d`.
fn reaches(a: &Arena, t: usize, u: usize, d: usize) -> bool {
    t == u || d > 0 && match a.ns[t] { Node::Low(_, x) => reaches(a, x, u, d - 1), Node::Bin(_, x, y) => reaches(a, x, u, d - 1) || reaches(a, y, u, d - 1), _ => false }
}

/// The constants that a term is made of, to the depth `d`, and those that the facts know of its parts.
fn consts(a: &Arena, fs: &Vec<Fact>, t: usize, d: usize) -> std::collections::BTreeSet<u64> {
    if let Some(f) = fs.iter().find(|f| f.t == t) { return [f.v].into(); }
    match a.ns[t] {
        Node::Const(c) => [c].into(),
        Node::Low(_, x) if d > 0 => consts(a, fs, x, d - 1),
        Node::Bin(_, x, y) if d > 0 => &consts(a, fs, x, d - 1) | &consts(a, fs, y, d - 1),
        _ => Default::default(),
    }
}

/// `x ^ (m & y)` or `x | m` with a mask `m` of a condition.
pub fn choice(a: &Arena, t: usize) -> bool {
    let mask = |t: usize| matches!(a.ns[t], Node::Bin(Op::Sub, z, _) if matches!(a.ns[z], Node::Const(0)));
    // all of the bits or none of them
    let whole = |t: usize| mask(t) || matches!(a.ns[t], Node::Bin(Op::Add, b, c) if matches!(a.ns[c], Node::Const(u64::MAX)) && matches!(a.ns[b], Node::Bin(Op::Lt | Op::Slt | Op::Eq, ..)));
    matches!(a.ns[t], Node::Bin(Op::Xor, x, y) if [x, y].iter().any(|t| matches!(a.ns[*t], Node::Bin(Op::And, u, w) if mask(u) || mask(w))))
        || matches!(a.ns[t], Node::Bin(Op::Or, x, y) if whole(x) || whole(y))
}

/// Whether `t` is a multiple of a sum or of a difference, or such a one and a base.
pub fn scaled(a: &Arena, t: usize) -> bool {
    let far = |t: usize| matches!(a.ns[t], Node::Bin(Op::Mul, x, c) if matches!(a.ns[c], Node::Const(_)) && matches!(a.ns[x], Node::Bin(Op::Add | Op::Sub, ..)));
    far(t) || matches!(a.ns[t], Node::Bin(Op::Add, x, y) if far(x) || far(y))
}

/// Whether `t` is made of such a one, `d` deep.
pub fn chooses(a: &Arena, t: usize, d: usize) -> bool {
    d > 0 && (choice(a, t) || match a.ns[t] { Node::Bin(_, x, y) => chooses(a, x, d - 1) || chooses(a, y, d - 1), Node::Low(_, x) => chooses(a, x, d - 1), _ => false })
}

/// What `t` is the sum of, none of them a constant, at most `d`.
fn addends(a: &Arena, t: usize, v: &mut Vec<usize>, d: usize) -> bool {
    match a.ns[t] { Node::Bin(Op::Add, x, y) => addends(a, x, v, d) && addends(a, y, v, d), Node::Const(_) => false, _ => { v.push(t); v.len() <= d } }
}

/// `x o y` as it stands, but one constant for two where a term with a name is told as a sum already.
pub fn fold(a: &mut Arena, o: Op, x: usize, y: usize) -> usize {
    let k = |a: &Arena, t: usize| matches!(a.ns[t], Node::Const(_));
    if o == Op::Add && k(a, y) && matches!(a.ns[x], Node::Bin(Op::Add, _, c) if k(a, c)) { x86::tv_term::bin(a, o, x, y, 8) } else { intern(a, Node::Bin(o, x, y)) }
}

impl Tr<'_> {
    /// `ts` are to be named. Of several loads at one address the widest gets a variable.
    fn new<'a>(a: &'a Arena, fs: &'a Vec<Fact>, ts: &[usize]) -> Tr<'a> {
        let mut wide = BTreeMap::new();
        for &t in ts { if let Node::Load(n, x) = a.ns[t] { let e = wide.entry(x).or_insert((n, t)); if e.0 < n { *e = (n, t); } } }
        // a word that MIR reads whole and the machine in parts: each part is of the word
        let of = |t: usize| match a.ns[t] { Node::Load(n, at) => { let (b, c) = place(a, at); Some((b, c, n as u64)) } _ => None };
        let words: Vec<(Vec<usize>, u64, usize)> = ts.iter().filter_map(|&t| of(t).filter(|x| x.2 == 8).map(|x| (x.0, x.1, t))).collect();
        let over = if words.is_empty() { BTreeMap::new() } else { (0..a.ns.len()).filter_map(|t| { let (b, c, n) = of(t)?; let w = words.iter().find(|w| w.0 == b && n < 8 && c.wrapping_sub(w.1) != 0 && c.wrapping_sub(w.1) <= 8 - n)?; Some((t, (c.wrapping_sub(w.1), w.2))) }).collect() };
        let (mut a2, mut part) = (Arena { ns: a.ns.clone() }, BTreeMap::new());
        for &t in ts { let c = x86::tv_mx::simp(&mut a2, fs, t, 16); part.entry(c).or_insert((0, t)); }
        for &t in ts {
            let top = x86::tv_term::range(&a2, fs, t).1;
            for (k, m) in [(4, 0xffff_ffff), (2, 0xffff), (1, 0xffu64)] { if top > m { let l = x86::tv_term::low(&mut a2, k, t); let c = x86::tv_mx::simp(&mut a2, fs, l, 16); let e = part.entry(c).or_insert((k, t)); if e.0 == 0 { *e = (k, t); } } }
        }
        // the low bytes of a choice by a condition are found by its cases
        let tops: Vec<(usize, u64)> = ts.iter().map(|&t| (t, x86::tv_term::range(&a2, fs, t).1)).collect();
        for &(t, top) in tops.iter().filter(|x| choice(a, x.0)) {
            for &(w, m) in &tops {
                let Some(k) = [(1, 0xff), (2, 0xffff), (4, 0xffff_ffffu64)].into_iter().find(|x| m <= x.1).map(|x| x.0) else { continue };
                if w == t || m >= top || matches!(a.ns[w], Node::Const(_)) { continue; }
                let l = x86::tv_term::low(&mut a2, k, t);
                if trial::same(&mut a2, fs, l, w, x86::ef_same::NEST) { let c = x86::tv_mx::simp(&mut a2, fs, w, 16); part.insert(c, (k, t)); }
            }
        }
        // and all of it: the machine picks the larger of two where MIR has gone one of two ways. Used once each, for `w` may be made of `t`
        let (mut firm, mut same) = (vec![], BTreeMap::new());
        for &(t, _) in tops.iter().filter(|x| choice(a, x.0)) {
            let mut is = |w: usize| w != t && !choice(a, w) && trial::same(&mut a2, fs, t, w, x86::ef_same::NEST);
            let Some(w) = ts.iter().copied().find(|&w| is(w)) else { continue };
            if let Node::Const(c) = a.ns[w] { firm.push((t, c)); } else { same.insert(t, w); }
        }
        // or it is made of such a choice: the place of an element of a ring, `p + (x - (x < n ? 0 : n)) * 56`, where MIR has gone one way
        fn inside(a: &Arena, t: usize, d: u8) -> bool { choice(a, t) || d > 0 && match a.ns[t] { Node::Bin(Op::Add | Op::Sub | Op::Mul, x, y) => inside(a, x, d - 1) || inside(a, y, d - 1), _ => false } }
        for &(t, _) in tops.iter().filter(|x| !choice(a, x.0) && inside(a, x.0, 5)) {
            let s = x86::tv_mx::simp(&mut a2, fs, t, 16);
            if let Some(w) = ts.iter().copied().find(|&w| w != t && !inside(a, w, 5) && matches!(a.ns[w], Node::Bin(..)) && (x86::tv_mx::simp(&mut a2, fs, w, 16) == s || trial::same(&mut a2, fs, s, w, x86::ef_same::NEST))) { same.insert(t, w); }
        }
        // and a sum of these with a constant, which MIR has already where the machine adds later
        let mut plus = BTreeMap::new();
        for &w in ts {
            let Node::Low(k, s) = a.ns[w] else { continue };
            let Node::Bin(Op::Add, y, c) = a.ns[s] else { continue };
            let Node::Const(c) = a.ns[c] else { continue };
            let y = x86::tv_term::low(&mut a2, k, y);
            let cy = x86::tv_mx::simp(&mut a2, fs, y, 16);
            for &(t, _) in tops.iter().filter(|x| x.0 != w && !matches!(a.ns[x.0], Node::Const(_)) && !matches!(a.ns[x.0], Node::Low(_, s) if matches!(a.ns[s], Node::Bin(Op::Add, ..)))) {
                let l = x86::tv_term::low(&mut a2, k, t);
                if l == y || x86::tv_mx::simp(&mut a2, fs, l, 16) == cy || choice(a, t) && trial::same(&mut a2, fs, l, y, x86::ef_same::NEST) { plus.insert(w, (k, t, c)); break; }
            }
        }
        // and a sum of two of these: MIR has `(p + i) + n`, the machine `p` and `i + n`
        let mut sums: Vec<(usize, Vec<usize>)> = vec![];
        let bare = |t: usize| match a.ns[t] { Node::Bin(Op::Add, x, c) if matches!(a.ns[c], Node::Const(_)) => x, _ => t };
        for &t in ts {
            let t = bare(t);
            let mut v = vec![];
            // (the machine has the bytes of a length together by `|`)
            let or = matches!(a.ns[t], Node::Bin(Op::Or, ..));
            let c = if or { x86::tv_mx::simp(&mut a2, fs, t, 16) } else { t };
            if addends(&a2, c, &mut v, 6) && !v.is_empty() && !sums.iter().any(|x| x.0 == t) { v.sort(); sums.push((t, v)); }
        }
        let mut both = BTreeMap::new();
        for (w, v) in sums.iter().filter(|x| x.1.len() > 2) {
            let two = sums.iter().filter(|x| x.1.len() < v.len()).find_map(|(x, u)| {
                let mut rest = v.clone();
                for i in u { let k = rest.iter().position(|j| j == i)?; rest.remove(k); }
                // (or of one and an argument)
                sums.iter().find(|y| y.1 == rest).map(|y| (*x, y.0)).or_else(|| match rest[..] { [r] if matches!(a.ns.get(r), Some(Node::Var(k)) if *k < V_CUT) => Some((*x, r)), _ => None })
            });
            if let Some(two) = two { both.insert(*w, two); }
        }
        let all = ts.iter().map(|t| bare(*t)).collect();
        let mut b = Arena { ns: vec![] };
        let to = firm.into_iter().map(|(t, c)| (t, konst(&mut b, c))).collect();
        Tr { a, all, a2, fs, part, plus, both, same, mem: None, b, to, nv: 0, wide, over, left: vec![] }
    }
    /// From the terms that are there already.
    fn old(&mut self, t: usize) -> Option<usize> {
        if let Some(x) = self.to.get(&t) { return Some(*x); }
        let n = match self.a.ns[t] {
            Node::Var(j) if j < V_CUT => Node::Var(j),
            Node::Const(c) => Node::Const(c),
            Node::Bin(o, x, y) => { let x = self.old(x)?; let y = self.old(y)?; let r = fold(&mut self.b, o, x, y); self.to.insert(t, r); return Some(r); }
            Node::Low(n, x) => { let x = self.old(x)?; let r = x86::tv_term::low(&mut self.b, n, x); self.to.insert(t, r); return Some(r); }
            Node::Load(n, _) if self.over.contains_key(&t) => {
                let (j, w) = self.over[&t];
                let w = self.old(w)?;
                let k = konst(&mut self.b, 8 * j);
                let r = x86::tv_term::bin(&mut self.b, Op::Shr, w, k, 8);
                let r = if j + n as u64 == 8 { r } else { x86::tv_term::low(&mut self.b, n, r) };
                self.to.insert(t, r);
                return Some(r);
            }
            Node::Load(n, x) => { let &(k, w) = self.wide.get(&x)?; if n >= k { return None; } Node::Low(n, self.old(w)?) }
            _ => return None,
        };
        let r = intern(&mut self.b, n);
        self.to.insert(t, r);
        Some(r)
    }
    /// The value of another, or its low bytes.
    fn like(&mut self, t: usize) -> Option<(u8, usize)> {
        let c = x86::tv_mx::simp(&mut self.a2, self.fs, t, 16);
        if matches!(self.a2.ns[c], Node::Const(_)) { return None; }
        self.part.get(&c).copied().filter(|x| x.1 != t)
    }
    /// `t` as the low bytes of what is still at a place that the cut has a name for, and a constant.
    fn unread(&mut self, t: usize) -> Option<(u8, usize, u64)> {
        let log = self.mem?;
        let Node::Low(k, s) = self.a.ns[t] else { return None };
        let Node::Bin(Op::Add, y, c) = self.a.ns[s] else { return None };
        let Node::Const(c) = self.a.ns[c] else { return None };
        let l = match self.a.ns[y] { Node::Low(j, l) if j >= k => l, _ => y };
        self.kept(l, log).or_else(|| if y == l { None } else { self.kept(y, log) }).map(|x| (k, x.0, c))
    }
    /// The low four bytes of `n - i` and a constant, of a count `n` that is in memory and a counter: by MIR's counter as it is now, which is the old one and a constant.
    fn rest(&mut self, t: usize) -> Option<usize> {
        let log = self.mem?;
        let Node::Low(4, s) = self.a.ns[t] else { return None };
        // (as sums of four bytes: the low bytes of a part count as the part)
        fn of(a: &Arena, t: usize) -> x86::tv_lin::Lin {
            let mut l = x86::tv_lin::Lin { ts: vec![], k: 0 };
            x86::tv_lin::add_to(a, &mut l, t, 1, 30);
            while let Some(j) = l.ts.iter().position(|p| matches!(a.ns[p.0], Node::Low(4, _))) {
                let (u, c) = l.ts.remove(j);
                if let Node::Low(_, x) = a.ns[u] { x86::tv_lin::add_to(a, &mut l, x, c, 30); }
            }
            l
        }
        let l = of(self.a, s);
        let [x, y] = l.ts[..] else { return None };
        let (n, i) = if (x.1, y.1) == (1, u64::MAX) { (x.0, y.0) } else if (y.1, x.1) == (1, u64::MAX) { (y.0, x.0) } else { return None };
        if !matches!(self.a.ns[i], Node::Var(k) if k >= V_CUT) || !matches!(self.a.ns[n], Node::Var(_) | Node::Load(..)) { return None; }
        let (u, c) = self.all.iter().find_map(|&u| {
            let l = of(self.a, u);
            (l.ts[..] == [(i, 1)]).then_some((u, l.k))
        })?;
        if !self.all.contains(&n) && self.kept(n, log)?.1 < 4 { return None; }
        self.left.push((u, n));
        let (n, u) = (self.term(n), self.term(u));
        let r = x86::tv_term::bin(&mut self.b, Op::Sub, n, u, 8);
        let r = x86::tv_term::bin_c(&mut self.b, Op::Add, r, l.k.wrapping_add(c), 8);
        Some(x86::tv_term::low(&mut self.b, 4, r))
    }
    /// `x` if it is at a place that the cut has a name for, and the width: it is read there, or the facts tell so.
    fn kept(&mut self, x: usize, log: &Vec<Wr>) -> Option<(usize, u8)> {
        if let Node::Load(n, at) = self.a.ns[x] { if self.near(at).is_some() && self.is_at(at, n, x, log) { return Some((x, n)); } }
        for f in 0..self.fs.len() {
            let f = self.fs[f];
            if f.v != 0 { continue; }
            let d = match self.a.ns[f.t] { Node::Bin(Op::Mul, v, d) if matches!(self.a.ns[v], Node::Live(..)) => d, _ => f.t };
            let Node::Bin(Op::Xor, m, y) = self.a.ns[d] else { continue };
            let Node::Load(n, at) = self.a.ns[m] else { continue };
            if x == y && self.near(at).is_some() && self.is_at(at, n, m, log) { return Some((x, n)); }
        }
        None
    }
    /// The bytes that a comparison is of and that are only in memory get a name.
    fn bytes(&mut self, t: usize, seen: &mut std::collections::BTreeSet<usize>) {
        let Some(log) = self.mem else { return };
        if !seen.insert(t) { return; }
        match self.a.ns[t] {
            Node::Bin(_, x, y) => { self.bytes(x, seen); self.bytes(y, seen); }
            Node::Low(_, x) => if self.near(t).is_none() { self.bytes(x, seen) },
            Node::Var(_) | Node::Load(..) => {
                if self.near(t).is_some() { return; }
                let size = if let Node::Load(n, _) = self.a.ns[t] { n } else { 1 };
                let Some((x, n)) = self.kept(t, log) else { return };
                if n != size { return; }
                let r = intern(&mut self.b, Node::Var(V_CUT + self.nv));
                self.nv += 1;
                self.to.insert(x, r);
            }
            _ => {}
        }
    }
    /// `l` is what the node has at `at`, as the last cut left it.
    fn is_at(&self, at: usize, n: u8, l: usize, log: &Vec<Wr>) -> bool {
        x86::ef_cans::has_can(self.a, self.fs, at, n as u64) && x86::ef_logs::read(&mut Arena { ns: self.a.ns.clone() }, self.fs, log, at, n) == Some(l)
    }
    /// A name for the pointer `t`: one that there is, or a new one if it is itself at a place that has a name.
    fn reach(&mut self, t: usize, d: usize) -> Option<usize> {
        if let Some(x) = self.near(t) { return Some(x); }
        if d == 0 { return None; }
        match self.a.ns[t] {
            Node::Bin(Op::Add, x, c) if matches!(self.a.ns[c], Node::Const(_)) => { self.reach(x, d)?; self.near(t) }
            // an entry of a table: a sum of what has names, though it has none itself
            Node::Bin(Op::Add, ..) => { let x = self.told(t)?; self.to.insert(t, x); Some(x) }
            Node::Load(8, at) => {
                self.reach(at, d - 1)?;
                let log = self.mem?;
                if !self.is_at(at, 8, t, log) { return None; }
                let x = intern(&mut self.b, Node::Var(V_CUT + self.nv));
                self.nv += 1;
                self.to.insert(t, x);
                self.wide.insert(at, (8, t));
                Some(x)
            }
            _ => None,
        }
    }
    /// A name for what was read across words that have one (`across` says what it shares with them).
    fn astride(&mut self, t: usize) -> Option<usize> {
        let of = |t: usize| match self.a.ns.get(t) { Some(&Node::Load(n, at)) => { let (b, c) = place(self.a, at); Some((b, c, n as u64)) } _ => None };
        let (b, c, n) = of(t)?;
        if !self.to.iter().any(|(x, y)| matches!(self.b.ns[*y], Node::Var(k) if k >= V_CUT) && of(*x).is_some_and(|(p, d, m)| p == b && d != c && (d.wrapping_sub(c) < n || c.wrapping_sub(d) < m))) { return None; }
        let x = intern(&mut self.b, Node::Var(V_CUT + self.nv));
        self.nv += 1;
        self.to.insert(t, x);
        Some(x)
    }
    /// What the facts say is at a place whose word has a name.
    fn read(&mut self, t: usize) -> Option<usize> {
        for f in 0..self.fs.len() {
            let f = self.fs[f];
            if f.v != 0 { continue; }
            let Node::Bin(Op::Xor, m, y) = self.a.ns[f.t] else { continue };
            if y != t || !matches!(self.a.ns[m], Node::Load(..)) { continue; }
            if let Some(r) = self.old(m) { return Some(r); }
        }
        None
    }
    /// A fact's term, with what is known to be in memory in place of what reads it.
    fn told(&mut self, t: usize) -> Option<usize> {
        if let Some(r) = self.old(t) { return Some(r); }
        let n = match self.a.ns[t] {
            Node::Load(..) => return self.near(t),
            Node::Var(_) => return self.near(t).or_else(|| self.read(t)),
            Node::Bin(o, x, y) => { let x = self.told(x)?; Node::Bin(o, x, self.told(y)?) }
            Node::Low(n, x) => { if let Some(r) = self.near(t) { return Some(r); } let x = self.told(x)?; return Some(x86::tv_term::low(&mut self.b, n, x)); }
            _ => return None,
        };
        Some(intern(&mut self.b, n))
    }
    /// The term without a new variable.
    fn near(&mut self, t: usize) -> Option<usize> {
        if let Some(r) = self.old(t) { return Some(r); }
        let c = x86::tv_mx::simp(&mut self.a2, self.fs, t, 16);
        if let Node::Const(c) = self.a2.ns[c] { return Some(konst(&mut self.b, c)); }
        let (k, w) = self.like(t)?;
        let x = self.old(w)?;
        Some(if k == 0 { x } else { x86::tv_term::low(&mut self.b, k, x) })
    }
    /// `t` as `u + c`, for a sum `u` that has a name: the two have the same parts, as where MIR takes one from a count before the index and the machine after it; or `u` shares an addend
    /// with `t`, where a fact gives the difference of the other two.
    fn level(&self, t: usize) -> Option<(usize, u64)> {
        let sum = |t: usize| matches!(self.a.ns[t], Node::Bin(Op::Add | Op::Sub, x, _) if !matches!(self.a.ns[x], Node::Const(_)));
        if sum(t) {
            let none = Vec::new();
            for u in self.to.keys().copied().filter(|u| *u != t && sum(*u)) { if let Some(c) = x86::tv_lin::off(self.a, &none, t, u) { return Some((u, c)); } }
        }
        let parts = |t: usize| match self.a.ns[t] { Node::Bin(Op::Add, x, y) if !matches!(self.a.ns[y], Node::Const(_)) => Some([(x, y), (y, x)]), _ => None };
        let ps = parts(t)?;
        for f in self.fs {
            let Node::Bin(Op::Sub, p, q) = self.a.ns[f.t] else { continue };
            for (x, z) in ps {
                let (other, c) = if x == q { (p, f.v.wrapping_neg()) } else if x == p { (q, f.v) } else { continue };
                if let Some(u) = self.to.keys().copied().filter(|u| parts(*u).is_some_and(|w| w.contains(&(other, z)))).min() { return Some((u, c)); }
            }
        }
        None
    }
    /// A place chosen by a condition that the facts decide, as one that is to be named and a constant: the machine has read there before MIR was asked which it is.
    fn past(&mut self, t: usize) -> Option<(usize, u64)> {
        if !matches!(self.a.ns[t], Node::Bin(Op::Add, ..)) || !chooses(self.a, t, 4) { return None; }
        let c = x86::tv_mx::simp(&mut self.a2, self.fs, t, 16);
        if chooses(&self.a2, c, 4) { return None; }
        // (as MIR has it, it may be a term already)
        if c < self.a.ns.len() { if let Node::Bin(Op::Add, x, k) = self.a.ns[c] { if let Node::Const(k) = self.a.ns[k] { return Some((x, k)); } } }
        let none = Vec::new();
        let ks: Vec<(usize, usize)> = self.part.iter().filter(|(u, w)| w.0 == 0 && matches!(self.a2.ns[**u], Node::Bin(Op::Add, ..))).map(|(u, w)| (*u, w.1)).collect();
        ks.into_iter().filter(|x| x.1 != t).find_map(|(u, w)| x86::tv_lin::off(&self.a2, &none, c, u).map(|d| (w, d)))
    }
    fn term(&mut self, t: usize) -> usize {
        if let Node::Load(n, x) = self.a.ns[t] { if let Some(&(k, w)) = self.wide.get(&x) { if n < k { self.term(w); } } }
        if let Some(&(_, w)) = self.over.get(&t) { self.term(w); }
        if let Some(w) = self.same.remove(&t) { let r = self.term(w); self.to.insert(t, r); return r; }
        if let (false, Some((w, c))) = (self.to.contains_key(&t), self.past(t)) {
            let x = self.term(w);
            let r = x86::tv_term::bin_c(&mut self.b, Op::Add, x, c, 8);
            self.to.insert(t, r);
            return r;
        }
        if let Some(r) = self.old(t) { return r; }
        // `p + k` stays one, for what else is known of `p`
        if let Node::Bin(Op::Add, x, y) = self.a.ns[t] { if let Node::Const(_) = self.a.ns[y] { let x = self.term(x); let y = self.term(y);
            // which may be told as one with a constant already
            return fold(&mut self.b, Op::Add, x, y); } }
        if let Some((k, w)) = self.like(t) { let x = self.term(w); let r = if k == 0 { x } else { x86::tv_term::low(&mut self.b, k, x) }; self.to.insert(t, r); return r; }
        if let Some(&(k, x, c)) = self.plus.get(&t) {
            let x = self.term(x);
            let c = konst(&mut self.b, c);
            let r = intern(&mut self.b, Node::Bin(Op::Add, x, c));
            let r = intern(&mut self.b, Node::Low(k, r));
            self.to.insert(t, r);
            return r;
        }
        if let Some(&(x, y)) = self.both.get(&t) {
            let (x, y) = (self.term(x), self.term(y));
            let r = x86::tv_term::bin(&mut self.b, Op::Add, x, y, 8);
            self.to.insert(t, r);
            return r;
        }
        // a word with some bits turned over, where the word has a name: a mask and what it leaves out
        if let Node::Bin(Op::Xor, x, c) = self.a.ns[t] { if let (Node::Const(c), true) = (self.a.ns[c], self.all.contains(&x) && !matches!(self.a.ns[x], Node::Const(_))) {
            let x = self.term(x);
            let c = konst(&mut self.b, c);
            let r = intern(&mut self.b, Node::Bin(Op::Xor, x, c));
            self.to.insert(t, r);
            return r;
        } }
        // the larger of two bytes that have names stays what it is
        if let Node::Low(1, s) = self.a.ns[t] { if let Node::Bin(Op::Add, x, c) = self.a.ns[s] { if choice(self.a, x) && matches!(self.a.ns[c], Node::Const(_)) { if let Some(r) = self.told(t) { self.to.insert(t, r); return r; } } } }
        // a place in a ring that has gone round, `(i + h) + 1 - n`: the counter has a name or is told by the next one, and where the ring begins and its length may be in memory alone
        if let Node::Bin(Op::Sub, x, c) = self.a.ns[t] {
            let is = |s: &mut Self, i: usize| matches!(s.a.ns[i], Node::Var(_) | Node::Load(8, _)) && s.mem.is_some_and(|log| s.kept(i, log).is_some_and(|k| k.1 == 8));
            let next = |s: &Self, i: usize| s.all.iter().any(|&u| u == i || matches!(s.a.ns[u], Node::Bin(Op::Add, v, k) if v == i && matches!(s.a.ns[k], Node::Const(_))));
            let parts = join::flat(self.a, x).0;
            if parts.len() == 2 && (next(self, c) || is(self, c)) && parts.iter().all(|&p| next(self, p) || is(self, p)) && parts.iter().any(|&p| next(self, p)) {
                for p in parts { self.term(p); }
                self.term(c);
                if let Some(r) = self.old(t) { return r; }
            }
        }
        // where a counter that has a name leads to in what has one: a loop's address, or how many rounds are left
        if let Node::Bin(op, x, y) = self.a.ns[t] {
            let times = |t: &Self, u: usize| match t.a.ns[u] { Node::Bin(Op::Mul, i, z) if matches!(t.a.ns[z], Node::Const(_)) => Some(i), _ => None };
            // either of a sum may be the base
            let (i, base) = match op { Op::Add => if let Some(i) = times(self, y) { (Some(i), x) } else { (times(self, x), y) }, Op::Sub => (Some(y), x), _ => (None, x) };
            if let Some(i) = i {
                let made = |t: &Self, u: usize| (t.all.contains(&u) || t.to.contains_key(&u)) && !matches!(t.a.ns[u], Node::Const(_));
                // the base may be in memory only, where the next lap of MIR reads it
                let far = matches!(op, Op::Add | Op::Sub) && !made(self, base) && matches!(self.a.ns[base], Node::Var(_) | Node::Load(8, _)) && self.mem.is_some_and(|log| self.kept(base, log).is_some_and(|k| k.1 == 8));
                if made(self, i) && (made(self, base) || far) {
                    self.term(i);
                    self.term(base);
                    if let (Some(x), Some(y)) = (self.old(x), self.old(y)) { let r = intern(&mut self.b, Node::Bin(op, x, y)); self.to.insert(t, r); return r; }
                }
            }
        }
        // a multiple of one that has a name: how far into an array the machine will read, before it has added the array's address; or its negative: the machine counts the rounds down from there
        if let Some((i, z)) = match self.a.ns[t] { Node::Bin(Op::Mul, i, z) | Node::Bin(Op::Sub, z, i) => Some((i, z)), _ => None } {
            // (or is a length in memory, which MIR asks for again on each lap)
            let is = |s: &mut Self, i: usize| matches!(s.a.ns[i], Node::Var(_) | Node::Load(8, _)) && s.mem.is_some_and(|log| s.kept(i, log).is_some_and(|k| k.1 == 8));
            // or two such make the place in a ring
            if let (Node::Bin(Op::Mul, ..), Node::Bin(Op::Add | Op::Sub, u, v)) = (self.a.ns[t], self.a.ns[i]) {
                if matches!(self.a.ns[z], Node::Const(_)) && is(self, u) && is(self, v) { self.term(u); self.term(v); if let Some(r) = self.old(t) { return r; } }
                // or one round on, where nothing but this holds the index
                if let (true, Node::Bin(Op::Add, p, q)) = (matches!(self.a.ns[z], Node::Const(_)) && is(self, v), self.a.ns[u]) {
                    let one = |s: &Self, t: usize| matches!(s.a.ns[t], Node::Var(k) if k >= V_CUT);
                    if is(self, p) && one(self, q) || is(self, q) && one(self, p) { self.term(p); self.term(q); self.term(v); if let Some(r) = self.old(t) { return r; } }
                }
            }
            // or is what two of the terms are multiples of: the index in words and the address
            let twice = |s: &Self, i: usize| {
                let by = |t: usize| match s.a.ns[t] { Node::Bin(Op::Mul, j, z) if j == i => match s.a.ns[z] { Node::Const(z) => Some(z), _ => None }, _ => None };
                let zs: std::collections::BTreeSet<u64> = s.all.iter().filter_map(|&t| by(t).or_else(|| match s.a.ns[t] { Node::Bin(Op::Add, x, y) => by(y).or_else(|| by(x)), _ => None })).collect();
                matches!(s.a.ns[i], Node::Var(k) if k >= V_CUT) && zs.len() > 1
            };
            let far = is(self, i) || twice(self, i);
            if matches!(self.a.ns[z], Node::Const(_)) && (self.all.contains(&i) || far) {
                self.term(i);
                if let Some(r) = self.old(t) { return r; }
            }
        }
        // or a position in what an argument gives the start of
        if let Node::Bin(Op::Add, x, y) = self.a.ns[t] {
            for (b, i) in [(x, y), (y, x)] {
                if !matches!(self.a.ns[b], Node::Var(k) if k < V_CUT) || matches!(self.a.ns[i], Node::Const(_)) || !self.all.contains(&i) { continue; }
                self.term(i);
                let (Some(x), Some(y)) = (self.old(x), self.old(y)) else { continue };
                let r = intern(&mut self.b, Node::Bin(Op::Add, x, y));
                self.to.insert(t, r);
                return r;
            }
        }
        // or a sum of two that have names: MIR counts a length on beside the index, of which the machine makes it at the end
        if let Node::Bin(Op::Add, x, y) = self.a.ns[t] {
            // (or of one and of what is in memory: the start of a ring beside MIR's index)
            let own = |s: &Self, u: usize| s.all.contains(&u) && matches!(s.a.ns[u], Node::Var(k) if k >= V_CUT);
            let near = |s: &mut Self, u: usize| matches!(s.a.ns[u], Node::Var(k) if k >= V_CUT) && s.mem.is_some_and(|log| s.kept(u, log).is_some_and(|k| k.1 == 8));
            if own(self, x) && (own(self, y) || near(self, y)) || own(self, y) && near(self, x) {
                let (x, y) = (self.term(x), self.term(y));
                let r = x86::tv_term::bin(&mut self.b, Op::Add, x, y, 8);
                self.to.insert(t, r);
                return r;
            }
        }
        // or a sum as far from one that has a name as the facts say that their parts are: MIR's length and the machine's after the last lap
        if let Some((u, c)) = self.level(t) {
            let u = self.to[&u];
            let c = konst(&mut self.b, c);
            let r = x86::tv_term::bin(&mut self.b, Op::Add, u, c, 8);
            self.to.insert(t, r);
            return r;
        }
        // or of what the cut says is in memory, which the machine is yet to read
        if let Some((k, l, c)) = self.unread(t) {
            let x = intern(&mut self.b, Node::Var(V_CUT + self.nv));
            self.nv += 1;
            self.to.insert(l, x);
            let c = konst(&mut self.b, c);
            let r = intern(&mut self.b, Node::Bin(Op::Add, x, c));
            let r = x86::tv_term::low(&mut self.b, k, r);
            self.to.insert(t, r);
            return r;
        }
        // or how many rounds are left of a count that is in memory
        if let Some(r) = self.rest(t) { self.to.insert(t, r); return r; }
        // or a condition of what the machine holds, which it is yet to find
        if x86::tv_term::ub(self.a, t, 8) <= 1 { if let Some(r) = self.asks(t, 5) { self.to.insert(t, r); return r; } }
        // or a sum of such with what is in memory, which MIR is yet to read
        if let Some(r) = self.sum(t) { self.to.insert(t, r); return r; }
        // or the place in a ring
        if let Some(r) = self.ring(t) { return r; }
        let r = intern(&mut self.b, Node::Var(V_CUT + self.nv));
        self.nv += 1;
        self.to.insert(t, r);
        r
    }
    /// A sum less what a condition of it chooses, where all that it is made of is in memory still: the place in a ring, which MIR works out from there. One of the words may have been counted
    /// on since the machine or MIR read it.
    fn ring(&mut self, t: usize) -> Option<usize> {
        let log = self.mem?;
        if !matches!(self.a.ns[t], Node::Bin(Op::Sub, ..)) || !chooses(self.a, t, 4) { return None; }
        let (mut todo, mut seen, mut of) = (vec![t], std::collections::BTreeSet::new(), vec![]);
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue; }
            match self.a.ns[x] { Node::Const(_) => {} Node::Bin(_, y, z) => todo.extend([z, y]), _ => of.push(x) }
        }
        if of.len() > 4 || seen.len() > 24 { return None; }
        let mut new: Vec<(usize, u64)> = vec![];
        for x in of {
            if self.old(x).is_some() { continue; }
            if self.kept(x, log).is_some_and(|k| k.1 == 8) { new.push((x, 0)); continue; }
            let Node::Load(8, at) = self.a.ns[x] else { return None };
            self.near(at)?;
            let mut a = Arena { ns: self.a.ns.clone() };
            let r = x86::ef_logs::read(&mut a, self.fs, log, at, 8)?;
            let Node::Bin(Op::Add, y, c) = a.ns[r] else { return None };
            let Node::Const(c) = a.ns[c] else { return None };
            if y != x { return None; }
            new.push((x, c));
        }
        for (x, c) in new {
            let v = intern(&mut self.b, Node::Var(V_CUT + self.nv));
            self.nv += 1;
            let v = if c == 0 { v } else { x86::tv_term::bin_c(&mut self.b, Op::Add, v, c.wrapping_neg(), 8) };
            self.to.insert(x, v);
        }
        let r = self.old(t)?;
        let r = x86::tv_mx::simp(&mut self.b, &vec![], r, 16);
        self.to.insert(t, r);
        Some(r)
    }
    /// A sum of up to four, of which one at least is still at its place in memory, and the others get names of their own.
    fn sum(&mut self, t: usize) -> Option<usize> {
        let log = self.mem?;
        let (mut todo, mut of) = (vec![t], vec![]);
        while let Some(x) = todo.pop() { if let Node::Bin(Op::Add, y, z) = self.a.ns[x] { todo.extend([z, y]); } else { of.push(x); } }
        if of.len() < 2 || of.len() > 4 { return None; }
        let there: Vec<bool> = of.iter().map(|&x| matches!(self.a.ns[x], Node::Load(..)) && self.kept(x, log).is_some_and(|k| k.0 == x)).collect();
        if !there.iter().any(|x| *x) { return None; }
        let named = |s: &Self, x: usize| matches!(s.a.ns[x], Node::Const(_)) || s.to.contains_key(&x) || s.all.contains(&x);
        if (0..of.len()).any(|i| !there[i] && !named(self, of[i])) { return None; }
        for (i, &x) in of.iter().enumerate() {
            if self.old(x).is_some() { continue; }
            if there[i] {
                let v = intern(&mut self.b, Node::Var(V_CUT + self.nv));
                self.nv += 1;
                self.to.insert(x, v);
            } else { self.term(x); }
        }
        self.old(t)
    }
    /// A condition of values that get names of their own.
    fn asks(&mut self, t: usize, d: usize) -> Option<usize> {
        if d == 0 { return None; }
        let Node::Bin(op, x, y) = self.a.ns[t] else { return self.held(0, t) };
        let byte = matches!(self.a.ns[y], Node::Const(c) if c <= 0xff);
        let r = if matches!(op, Op::And) && byte { self.held(1, x).or_else(|| self.asks(x, d - 1))? } else { self.asks(x, d - 1)? };
        let y = self.asks(y, d - 1)?;
        Some(intern(&mut self.b, Node::Bin(op, r, y)))
    }
    /// The low `n` bytes of `t`, or all of it, as part of what gets a name.
    fn held(&mut self, n: u8, t: usize) -> Option<usize> {
        if let Node::Const(c) = self.a.ns[t] { return Some(konst(&mut self.b, c)); }
        let plain = |s: &Self, w: usize| s.all.contains(&w) && matches!(s.a.ns[w], Node::Var(_) | Node::Low(..) | Node::Load(..));
        if n == 0 && plain(self, t) { return Some(self.term(t)); }
        let l = if n == 0 { t } else { x86::tv_term::low(&mut self.a2, n, t) };
        let c = x86::tv_mx::simp(&mut self.a2, self.fs, l, 16);
        let (k, w) = self.part.get(&c).copied()?;
        if !plain(self, w) { return None; }
        let x = self.term(w);
        Some(if k == 0 { x } else { x86::tv_term::low(&mut self.b, k, x) })
    }
}

fn pk_terms(p: &PK, v: &mut Vec<usize>) { match p { PK::Word(t) => v.push(*t), PK::Own { off, .. } => v.push(*off) } }
fn pl_terms(p: &SPl, v: &mut Vec<usize>) { pk_terms(&p.p, v); if let Some(d) = &p.meta { pk_terms(d, v); } }

/// What the machine has written to the function's own area, but to the `k` bytes from `e` on: of each byte the last write.
fn in_area(a: &Arena, m: &MS, u: &Fun, on: Option<(u64, u64)>) -> Vec<Slot> {
    let mut kept: Vec<Slot> = vec![];
    if let (Some(z), false) = (u.area, u.sees) {
        for w in m.log.iter().rev() {
            let Some(o) = x86::ef_match::past(a, w.at, V_GPR + 7) else { continue };
            let n = w.n as u64;
            let past = |o2: u64, n2: u64| o + n <= o2 || o2 + n2 <= o;
            if o < z && n <= z - o && on.is_none_or(|(e, k)| past(e, k)) && kept.iter().all(|k| past(k.off, k.n as u64)) { kept.push(Slot { off: o, n: w.n, t: w.t }); }
        }
    }
    kept
}

/// What the machine has written to holes of its frame where no local of MIR's is that others may see: of each byte the last write. `lent`: the bytes lent; `d`: how far down the call is.
fn bare(h: &x86::ef_walk::Hit, u: &Fun, lent: Option<(u64, u64)>, d: u64) -> Vec<Slot> {
    let mut v: Vec<Slot> = vec![];
    let mut seen: Vec<(u64, u64)> = vec![];
    for w in h.m.log.iter().rev() {
        let (Some(o), n) = (x86::ef_match::past(&h.a, w.at, V_RSP).map(|o| 0u64.wrapping_sub(o)), w.n as u64) else { continue };
        if o > u.g.stk || n > o { continue; }
        let past = |o2: u64, n2: u64| o - n >= o2 || o <= o2 - n2;
        let new = seen.iter().all(|k| past(k.0, k.1));
        seen.push((o, n));
        let sp = || x86::ef_sight::Sp { o: 0, n: w.n as usize, pos: o, x: 0, fs: vstd::prelude::Ghost::assume_new() };
        if new && o + 8 <= d && lent.is_none_or(|(e, k)| past(e, k)) && x86::ef_see::holed(u, &sp()) && x86::ef_see::alone(&h.a, &h.facts, &sp(), u.g.stk, &h.st) { v.push(Slot { off: o, n: w.n, t: w.t }); }
    }
    v
}

/// `t` with the comparisons in it put in that the facts decide by the bounds they give, as `x < 0x81` where `x < 0x80`.
fn settled(a: &mut Arena, fs: &Vec<x86::tv_term::Fact>, t: usize) -> usize {
    let (mut todo, mut seen, mut gs) = (vec![t], std::collections::BTreeSet::new(), vec![]);
    while let Some(x) = todo.pop() {
        if seen.len() > 200 { return t; }
        if !seen.insert(x) { continue; }
        match a.ns[x] {
            Node::Bin(o, y, z) => { if matches!(o, Op::Lt | Op::Slt | Op::Eq) { gs.push(x); } todo.extend([y, z]); }
            Node::Low(_, y) => todo.push(y),
            Node::Load(..) => gs.push(x),
            _ => {}
        }
    }
    let to: BTreeMap<usize, u64> = gs.into_iter().filter_map(|g| if let Node::Load(..) = a.ns[g] { x86::tv_term::known(a, fs, g) } else { x86::tv_case::decide(a, fs, g) }.map(|v| (g, v))).collect();
    fn put(a: &mut Arena, to: &BTreeMap<usize, u64>, t: usize, has: &mut BTreeMap<usize, usize>) -> usize {
        if let Some(v) = to.get(&t) { return konst(a, *v); }
        if let Some(r) = has.get(&t) { return *r; }
        let r = match a.ns[t] {
            Node::Bin(o, x, y) => { let (u, w) = (put(a, to, x, has), put(a, to, y, has)); if (u, w) == (x, y) { t } else { x86::tv_term::bin(a, o, u, w, 8) } }
            Node::Low(n, x) => { let u = put(a, to, x, has); if u == x { t } else { x86::tv_term::low(a, n, u) } }
            _ => t,
        };
        has.insert(t, r);
        r
    }
    if to.is_empty() { t } else { put(a, &to, t, &mut BTreeMap::new()) }
}

/// The node at a call with MIR's own terms in the slots and in the registers that the callee keeps, where those hold a value of MIR's that each side has put together in its own way: joined with
/// another call, the two would have a name each, and nothing would tell that these are one.
pub fn alike(h: &x86::ef_walk::Hit) -> x86::ef_walk::Hit {
    let mut h = x86::ef_walk::Hit { f: h.f, to: h.to, leaf: None, haul: h.haul, a: Arena { ns: h.a.ns.clone() }, facts: h.facts.clone(), m: x86::tv_mx::ms_clone(&h.m, h.m.pc), st: x86::ef_end::st_copy(&h.st) };
    let made = |a: &Arena, t: usize| matches!(a.ns[t], Node::Bin(..) | Node::Low(..));
    let mut has: Vec<(usize, usize)> = vec![];
    for o in h.st.obs.iter().filter(|o| o.live) { for c in &o.cs { if let CK::Int(t) = c.k { if (made(&h.a, t) || matches!(h.a.ns[t], Node::Var(_))) && !has.contains(&(t, c.n)) { has.push((t, c.n)); } } } }
    // (and a number of MIR's that the machine has as a choice, of which the facts tell the side)
    let nums: Vec<usize> = h.st.obs.iter().filter(|o| o.live).flat_map(|o| &o.cs).filter_map(|c| if let CK::Int(t) = c.k { matches!(h.a.ns[t], Node::Const(_)).then_some(t) } else { None }).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    for r in [3, 5, 12, 13, 14, 15] {
        let t = h.m.g[r];
        if !made(&h.a, t) { continue; }
        let u = x86::tv_mx::simp(&mut h.a, &h.facts, t, 16);
        let (lo, hi) = x86::tv_term::range(&h.a, &h.facts, u);
        if hi - lo > 0xff { continue; }
        for k in &nums { let Node::Const(c) = h.a.ns[*k] else { continue }; if lo <= c && c <= hi && trial::is(&mut h.a, &h.facts, t, c) { h.m.g[r] = *k; break; } }
    }
    // (of a term that is wider than the bytes it is in, those bytes: what the machine makes of them in a register has no more)
    for (t, n) in has.iter_mut() {
        if ![1, 2, 4].contains(n) || !made(&h.a, *t) || matches!(h.a.ns[*t], Node::Low(..)) || x86::tv_term::range(&h.a, &h.facts, *t).1 >> (8 * *n) == 0 { continue; }
        let l = x86::tv_term::low(&mut h.a, *n as u8, *t);
        for o in h.st.obs.iter_mut().filter(|o| o.live) { for c in o.cs.iter_mut().filter(|c| c.n == *n) { if let CK::Int(u) = &mut c.k { if *u == *t { *u = l; } } } }
        *t = l;
    }
    has.retain(|(t, n)| *n >= 8 || x86::tv_term::range(&h.a, &h.facts, *t).1 >> (8 * n) == 0);
    // (a number that no byte holds is as good as a term, however far the machine's choice could go without the facts)
    has.extend(nums.iter().filter(|k| matches!(h.a.ns[**k], Node::Const(c) if c > 0xff)).map(|k| (*k, 8)));
    if has.is_empty() || has.len() > 200 { return h; }
    // which slot or register, its term and its size
    let mut of: Vec<(Result<usize, usize>, usize, usize)> = h.m.stk.iter().enumerate().map(|(k, s)| (Ok(k), s.t, s.n as usize)).chain([3, 5, 12, 13, 14, 15].map(|r| (Err(r), h.m.g[r], 8))).collect();
    of.retain(|x| made(&h.a, x.1) && !has.iter().any(|y| y.0 == x.1));
    if of.is_empty() { return h; }
    // (the states of `prints` meet no fact that bounds a term, so what such facts decide is put in first)
    let vs: Vec<usize> = has.iter().map(|x| settled(&mut h.a, &h.facts, x.0)).collect();
    let ws: Vec<usize> = of.iter().map(|x| settled(&mut h.a, &h.facts, x.1)).collect();
    let (vs, ws) = (trial::prints(&h.a, &h.facts, vs.into_iter()), trial::prints(&h.a, &h.facts, ws.into_iter()));
    for (x, w) in of.iter().zip(ws) {
        // (a number below 256 is many things)
        for k in (0..has.len()).filter(|k| vs[*k] == w && (x.2 >= 8 || has[*k].1 == x.2)) {
            if !trial::same(&mut h.a, &h.facts, x.1, has[k].0, x86::ef_same::NEST) {
                if std::env::var("SHOW").is_ok() { eprintln!("  ALIKE {:x} {:?}: {} and {}", h.m.pc, x.0, super::term(&h.a, x.1), super::term(&h.a, has[k].0)); }
                continue;
            }
            match x.0 { Ok(i) => h.m.stk[i].t = has[k].0, Err(r) => h.m.g[r] = has[k].0 }
            break;
        }
    }
    // a few bytes of MIR's that are the low ones of a wider word, in which something else is left above them
    let few: Vec<(usize, usize)> = has.iter().zip(&vs).filter(|(x, _)| x.1 < 8 && made(&h.a, x.0)).map(|(x, _)| *x).filter(|(t, _)| !h.m.stk.iter().any(|s| s.t == *t) && ![3, 5, 12, 13, 14, 15].iter().any(|r| h.m.g[*r] == *t)).collect();
    if few.is_empty() { return h; }
    let wide: Vec<(usize, usize)> = h.m.stk.iter().map(|s| (s.t, s.n as usize)).chain([3, 5, 12, 13, 14, 15].map(|r| (h.m.g[r], 8))).filter(|x| made(&h.a, x.0)).collect();
    for (t, n) in few {
        let s = settled(&mut h.a, &h.facts, t);
        for &(w, k) in &wide {
            if k <= n || ![1, 2, 4].contains(&n) { continue; }
            let l = x86::tv_term::low(&mut h.a, n as u8, w);
            if l == t || l == w { continue; }
            let q = settled(&mut h.a, &h.facts, l);
            let v = trial::prints(&h.a, &h.facts, [s, q].into_iter());
            if v[0] != v[1] || !trial::same(&mut h.a, &h.facts, l, t, x86::ef_same::NEST) { continue; }
            for o in h.st.obs.iter_mut().filter(|o| o.live) { for c in o.cs.iter_mut().filter(|c| c.n == n) { if let CK::Int(u) = &mut c.k { if *u == t { *u = l; } } } }
            break;
        }
    }
    h
}

/// The site for a call at the node `h`, of a function that is `area` bytes of the caller's memory for its result.
pub fn site(h: &x86::ef_walk::Hit, u: &Fun, u2: &Fun) -> Option<Site> {
    let h = &alike(h);
    let (st, m) = (&h.st, &h.m);
    let n = st.frs.len() - 1;
    let (d, pc) = x86::ef_match::called_from(&h.a, m)?;
    let (dest, next) = (&st.frs[n].dest, st.frs[n].next);
    // the private objects that the caller's activations and the place of the result reach
    let mut keep: Vec<usize> = vec![];
    let own = |p: &PK, k: &mut Vec<usize>| if let PK::Own { ob, .. } = p { k.push(*ob) };
    for f in &st.frs[..n] {
        for l in &f.locs { if let LK::Priv(o) = l { keep.push(*o); } }
        if let Some(p) = &f.dest { own(&p.p, &mut keep); if let Some(q) = &p.meta { own(q, &mut keep); } }
    }
    if let Some(d) = dest { own(&d.p, &mut keep); }
    let mut i = 0;
    while i < keep.len() {
        for c in &st.obs[keep[i]].cs { if let CK::Own { ob, .. } = c.k { keep.push(ob); } }
        i += 1;
        let mut seen = std::collections::BTreeSet::new();
        let done: Vec<usize> = keep[..i].to_vec();
        seen.extend(done.iter().copied());
        let rest: Vec<usize> = keep[i..].iter().copied().filter(|x| seen.insert(*x)).collect();
        keep = done;
        keep.extend(rest);
    }
    // in the order of the locals, so that two ways to one call number them alike
    let mut seen = std::collections::BTreeSet::new();
    keep.retain(|o| seen.insert(*o));
    if keep.iter().any(|&o| o >= st.mark.1) { return None; }
    let ob = |o: usize| keep.iter().position(|x| *x == o).unwrap();
    // the slots of the caller's frame that the callee has nothing to do with
    let lent = u2.area.and_then(|k| x86::ef_match::past(&h.a, m.g[7], V_RSP).map(|o| (0u64.wrapping_sub(o), k)));
    let slots: Vec<&Slot> = m.stk.iter().filter(|s| x86::ef_enter::inside_x(u, d, s.off, s.n as u64) && lent.is_none_or(|(o, k)| s.off - s.n as u64 >= o || s.off <= o - k)).collect();
    // what it wrote to its own area, but where it lends that on: of each byte the last write
    let on = u2.area.and_then(|k| x86::ef_match::past(&h.a, m.g[7], V_GPR + 7).map(|e| (e, k)));
    let kept = in_area(&h.a, m, u, on);
    let bare = bare(h, u, lent, d);
    // all terms, those that others are made of first
    let mut ts: Vec<usize> = vec![];
    for r in [3, 5, 12, 13, 14, 15] { ts.push(m.g[r]); }
    if u2.area.is_some() { ts.push(m.g[7]); }
    for s in &slots { ts.push(s.t); }
    for s in &kept { ts.push(s.t); }
    for s in &bare { ts.push(s.t); }
    for f in &st.frs[..n] { for l in &f.locs { if let LK::Pub(t, ..) = l { ts.push(*t); } } if let Some(p) = &f.dest { pl_terms(p, &mut ts); } }
    for &o in &keep { for c in &st.obs[o].cs { match c.k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => ts.push(t), CK::Own { off, .. } => ts.push(off), _ => {} } } }
    if let Some(d) = dest { pl_terms(d, &mut ts); }
    ts.sort();
    ts.dedup();
    let mut t = Tr::new(&h.a, &h.facts, &ts);
    t.mem = Some(&h.m.log);
    let rsp = var(&mut t.b, V_RSP);
    let off = konst(&mut t.b, 8u64.wrapping_sub(d));
    let sp = intern(&mut t.b, Node::Bin(Op::Add, rsp, off));
    let zero = konst(&mut t.b, 0);
    for x in ts { t.term(x); }
    let g: Vec<usize> = (0..16).map(|r| match r { 4 => sp, 3 | 5 | 12.. => t.term(m.g[r]), _ => zero }).collect();
    let pk = |t: &mut Tr, p: &PK| match p { PK::Word(x) => PK::Word(t.term(*x)), PK::Own { ob: o, off } => PK::Own { ob: ob(*o), off: t.term(*off) } };
    let pl = |t: &mut Tr, p: &SPl| { let q = pk(t, &p.p); let meta = p.meta.as_ref().map(|d| pk(t, d)); SPl { p: q, meta, ty: p.ty, var: p.var } };
    let kept = kept.iter().map(|s| Slot { off: s.off, n: s.n, t: t.term(s.t) }).collect();
    let bare = bare.iter().map(|s| Slot { off: s.off, n: s.n, t: t.term(s.t) }).collect();
    let stk = slots.iter().map(|s| Slot { off: s.off, n: s.n, t: t.term(s.t) }).collect();
    let frs = st.frs[..n].iter().map(|f| SFr {
        inst: f.inst, bb: f.bb, out: f.out, next: f.next, dest: f.dest.as_ref().map(|p| pl(&mut t, p)),
        locs: f.locs.iter().map(|l| match l { LK::Priv(o) => LK::Priv(ob(*o)), LK::Pub(x, n, h) => LK::Pub(t.term(*x), *n, *h) }).collect(),
    }).collect();
    let obs: Vec<Ob> = keep.iter().map(|&o| Ob { live: st.obs[o].live, al: st.obs[o].al, pos: st.obs[o].pos, cs: st.obs[o].cs.iter().map(|c| Ck { n: c.n, k: match c.k {
        CK::Int(x) => CK::Int(t.term(x)), CK::Word(x) => CK::Word(t.term(x)), CK::Nil(x) => CK::Nil(t.term(x)), CK::Own { ob: o, off } => CK::Own { ob: ob(o), off: t.term(off) }, k => k,
    } }).collect() }).collect();
    let dest = dest.as_ref().map(|d| pl(&mut t, d));
    let area = if u2.area.is_some() { t.term(m.g[7]) } else { zero };
    if t.mem.is_some() { let mut seen = Default::default(); for f in &h.facts { if matches!(h.a.ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Slt, ..)) { t.bytes(f.t, &mut seen); } } }
    let mut facts: Vec<Fact> = vec![];
    for f in &h.facts {
        // what is in memory itself is said otherwise
        let Some(x) = t.old(f.t).or_else(|| if matches!(h.a.ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Slt, ..)) { t.told(f.t).map(|x| x86::tv_mx::simp(&mut t.b, &vec![], x, 16)) } else { None }) else { continue };
        // as it stands, and as the terms to come are written
        let y = if matches!(h.a.ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Slt, ..)) { x86::tv_mx::simp(&mut t.b, &vec![], x, 16) } else { x };
        for x in [x, y] { if !matches!(t.b.ns[x], Node::Const(_)) && !facts.iter().any(|g| (g.t, g.v) == (x, f.v)) { facts.push(Fact { t: x, v: f.v }); } }
    }
    small(h, &mut t, &mut facts);
    across(h, &mut t, &mut facts);
    below(h, &mut t, &mut facts);
    renamed(&mut t.b, &mut facts);
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc, log: vec![], x: vec![], hs: m.hs.clone() };
    let mark = (n, obs.len());
    let mut cans = cans(h, &mut t);
    if u2.still { olds(h, u, &mut t, &mut cans); }
    if u2.still { stays(h, &mut t, &mut cans); }
    if u2.still { news(h, &mut t, &mut cans); }
    // the callee may give any block back
    if !u2.keeps { for e in &mut cans { e.h = 0; } }
    Some(slim::site(Site { f: h.f, to: h.to, a: t.b, facts, m, st: SSt { frs, obs, log: vec![], mark, hint: vec![] }, nv: t.nv, area, dest, next, kept, bare, cans }))
}

// ---- the runtime ----

/// Where the runtime is: the parts of the allocator, and its routines, with those of the allocator that call them. The table checks each.
pub fn runtime(img: &Image, ss: &[Sym], nm: &BTreeMap<String, u64>) -> (ReTab, Vec<(Rou, u64)>) {
    let re = ReTab { alloc: nm["rt_alloc"], free: nm["rt_free"], cpy: nm["memcpy"], set: nm["memset"], recs: nm["rt_recs"] };
    let of = |p: &str| ss.iter().find(|s| s.name.ends_with(p)).unwrap().at;
    let (ze, ra) = (of("19___rust_alloc_zeroed"), of("14___rust_realloc"));
    let zeroed = Rou::Zeroed { y: x86::rt_re::check_zeroed(img, &re, ze).unwrap() };
    let realloc = Rou::Realloc { y: x86::rt_re::check_realloc(img, &re, ra).unwrap() };
    (re, vec![(Rou::Alloc, of("12___rust_alloc")), (Rou::Dealloc, of("14___rust_dealloc")), (Rou::Free { recs: re.recs }, re.free), (zeroed, ze), (realloc, ra), (Rou::Sys { nr: 0 }, nm["rt_sys6"]), (Rou::Exit, nm["rt_exit"])])
}

/// The words of which the machine holds several parts, each read by itself, where MIR may read them whole: with these, as further terms, the parts are of one name, as they are after MIR has read it.
fn words_of(h: &x86::ef_walk::Hit, ts: &[usize]) -> Option<(x86::ef_walk::Hit, Vec<usize>)> {
    let parts: Vec<(Vec<usize>, u64, u64, usize)> = ts.iter().filter_map(|&t| match h.a.ns[t] { Node::Load(n, at) if n < 8 => { let (b, c) = place(&h.a, at); Some((b, c, n as u64, at)) } _ => None }).collect();
    if parts.len() < 2 { return None; }
    let mut at: Vec<(Vec<usize>, u64, Vec<usize>)> = vec![];
    for f in h.facts.iter().filter(|f| f.v == 1) {
        let Node::Can(_, p, l) = h.a.ns[f.t] else { continue };
        let Node::Const(n) = h.a.ns[l] else { continue };
        let (b, c0) = place(&h.a, p);
        for (_, c, k, x) in parts.iter().filter(|e| e.0 == b && e.1.wrapping_sub(c0) < n) {
            let o = c.wrapping_sub(c0) & !7;
            if o + 8 > n || c.wrapping_sub(c0) - o + k > 8 { continue; }
            let w = c0.wrapping_add(o);
            match at.iter_mut().find(|e| e.0 == b && e.1 == w) { Some(e) => { if !e.2.contains(x) { e.2.push(*x); } } None => at.push((b.clone(), w, vec![*x])) }
        }
    }
    at.retain(|e| e.2.len() > 1);
    if at.is_empty() { return None; }
    let mut a = Arena { ns: h.a.ns.clone() };
    let mut more = vec![];
    for (_, w, xs) in at {
        let c = place(&a, xs[0]).1;
        let p = x86::tv_term::bin_c(&mut a, Op::Add, xs[0], w.wrapping_sub(c), 8);
        let l = intern(&mut a, Node::Load(8, p));
        if !ts.contains(&l) && x86::ef_logs::read(&mut a, &h.facts, &h.m.log, p, 8) == Some(l) && !more.contains(&l) { more.push(l); }
    }
    if more.is_empty() { return None; }
    Some((x86::ef_walk::Hit { f: h.f, to: h.to, leaf: None, haul: h.haul, a, facts: h.facts.clone(), m: x86::tv_mx::ms_clone(&h.m, h.m.pc), st: x86::ef_end::st_copy(&h.st) }, more))
}

/// The words that only memory has now, and of which one of `ts` is a sum with multiples of what the others tell: the machine counts `p + (h + i) * 56` in one register, has `h` and `i` beside it and reads `p` again.
fn ring_base(h: &x86::ef_walk::Hit, ts: &[usize]) -> Vec<usize> {
    let a = &h.a;
    // (`h + i` in a register tells of both, with `i` beside it)
    let had: Vec<usize> = ts.iter().flat_map(|&t| { let v = join::flat(a, t).0; if v.len() <= 2 && v.iter().all(|&p| matches!(a.ns[p], Node::Var(_))) { v } else { vec![] } }).collect();
    let told = |b: usize| h.facts.iter().any(|f| f.v == 0 && match a.ns[f.t] {
        Node::Bin(Op::Xor, x, y) => matches!(a.ns[x], Node::Load(8, _)) && y == b,
        Node::Bin(Op::Mul, l, x) => matches!(a.ns[l], Node::Live(..)) && matches!(a.ns[x], Node::Bin(Op::Xor, y, z) if z == b && matches!(a.ns[y], Node::Load(8, _))),
        _ => false,
    });
    let mut out = vec![];
    for &t in ts {
        let (parts, _) = join::flat(a, t);
        if parts.len() < 3 { continue; }
        let (many, one): (Vec<usize>, Vec<usize>) = parts.into_iter().partition(|&p| matches!(a.ns[p], Node::Bin(Op::Mul, v, z) if matches!(a.ns[z], Node::Const(_)) && had.contains(&v)));
        if let [b] = one[..] { if many.len() >= 2 && matches!(a.ns[b], Node::Var(_)) && !had.contains(&b) && !out.contains(&b) && told(b) { out.push(b); } }
    }
    out
}

/// A cut at the node `h`, whose stack pointer is `k` below the entry's: its terms are variables where no register, slot or object is left of what they are made of. `ret`: the return
/// address to be at the stack pointer; `d`: a place of MIR to have on the cut's terms; `old`: with what is known to be in memory.
pub fn cut_of(h: &x86::ef_walk::Hit, u: &Fun, k: u64, ret: Option<u64>, d: Option<&SPl>, old: bool) -> (Stop, Option<SPl>) {
    let (st, m, pc) = (&h.st, &h.m, ret.unwrap_or(h.m.pc));
    let own = |p: &PK, k: &mut Vec<usize>| if let PK::Own { ob, .. } = p { if !k.contains(ob) { k.push(*ob); } };
    let mut keep: Vec<usize> = vec![];
    for f in &st.frs {
        for l in &f.locs { if let LK::Priv(o) = l { if !keep.contains(o) { keep.push(*o); } } }
        if let Some(p) = &f.dest { own(&p.p, &mut keep); if let Some(q) = &p.meta { own(q, &mut keep); } }
    }
    if let Some(d) = d { own(&d.p, &mut keep); }
    let mut i = 0;
    while i < keep.len() { for c in &st.obs[keep[i]].cs { if let CK::Own { ob, .. } = c.k { if !keep.contains(&ob) { keep.push(ob); } } } i += 1; }
    let ob = |o: usize| keep.iter().position(|x| *x == o).unwrap();
    let slots: Vec<&Slot> = m.stk.iter().filter(|s| x86::ef_enter::inside_x(u, if d.is_none() { k + 8 } else { k }, s.off, s.n as u64)).collect();
    let mut ts: Vec<usize> = m.g.clone();
    ts.extend(slots.iter().map(|s| s.t));
    let kept = in_area(&h.a, m, u, None);
    ts.extend(kept.iter().map(|s| s.t));
    for f in &st.frs { for l in &f.locs { if let LK::Pub(t, ..) = l { ts.push(*t); } } if let Some(p) = &f.dest { pl_terms(p, &mut ts); } }
    for &o in &keep { for c in &st.obs[o].cs { match c.k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => ts.push(t), CK::Own { off, .. } => ts.push(off), _ => {} } } }
    if let Some(d) = d { pl_terms(d, &mut ts); }
    ts.extend(ring_base(h, &ts));
    ts.sort();
    ts.dedup();
    let more = words_of(h, &ts);
    let h = if let Some((h, w)) = &more { ts.extend(w); h } else { h };
    let (st, m) = (&h.st, &h.m);
    let mut t = Tr::new(&h.a, &h.facts, &ts);
    if old { t.mem = Some(&h.m.log); }
    let rsp = var(&mut t.b, V_RSP);
    let o0 = konst(&mut t.b, 0u64.wrapping_sub(k));
    let s0 = if k == 0 { rsp } else { intern(&mut t.b, Node::Bin(Op::Add, rsp, o0)) };
    let ret = ret.map(|pc| { let (base, back) = (var(&mut t.b, V_BASE), konst(&mut t.b, pc)); intern(&mut t.b, Node::Bin(Op::Add, base, back)) });
    // a choice between bytes last: the words that they are of have names by then
    let late = |x: &usize| matches!(h.a.ns[*x], Node::Low(1, s) if matches!(h.a.ns[s], Node::Bin(Op::Add, c, _) if choice(&h.a, c)));
    // and first a counter that is known by the next one: what is told by it, an address as many steps on, then is not a name of its own
    let soon = |x: &usize| matches!(h.a.ns[*x], Node::Bin(Op::Add, v, c) if matches!((h.a.ns[v], h.a.ns[c]), (Node::Var(_), Node::Const(_))));
    for &x in ts.iter().filter(|x| soon(x)).chain(ts.iter().filter(|x| !soon(x) && !late(x))).chain(ts.iter().filter(|x| late(x))) { t.term(x); }
    let mut g: Vec<usize> = (0..16).map(|r| t.term(m.g[r])).collect();
    g[4] = s0;
    let pk = |t: &mut Tr, p: &PK| match p { PK::Word(x) => PK::Word(t.term(*x)), PK::Own { ob: o, off } => PK::Own { ob: ob(*o), off: t.term(*off) } };
    let pl = |t: &mut Tr, p: &SPl| { let q = pk(t, &p.p); let meta = p.meta.as_ref().map(|d| pk(t, d)); SPl { p: q, meta, ty: p.ty, var: p.var } };
    let stk: Vec<Slot> = slots.iter().map(|s| Slot { off: s.off, n: s.n, t: t.term(s.t) }).collect();
    let frs: Vec<SFr> = st.frs.iter().map(|f| SFr {
        inst: f.inst, bb: f.bb, out: f.out, next: f.next, dest: f.dest.as_ref().map(|p| pl(&mut t, p)),
        locs: f.locs.iter().map(|l| match l { LK::Priv(o) => LK::Priv(ob(*o)), LK::Pub(x, n, h) => LK::Pub(t.term(*x), *n, *h) }).collect(),
    }).collect();
    let obs: Vec<Ob> = keep.iter().map(|&o| Ob { live: st.obs[o].live, al: st.obs[o].al, pos: st.obs[o].pos, cs: st.obs[o].cs.iter().map(|c| Ck { n: c.n, k: match c.k {
        CK::Int(x) => CK::Int(t.term(x)), CK::Word(x) => CK::Word(t.term(x)), CK::Nil(x) => CK::Nil(t.term(x)), CK::Own { ob: o, off } => CK::Own { ob: ob(o), off: t.term(off) }, k => k,
    } }).collect() }).collect();
    let d1 = d.map(|d| pl(&mut t, d));
    let rdi = var(&mut t.b, V_GPR + 7);
    let log: Vec<Wr> = kept.iter().map(|s| {
        let o = konst(&mut t.b, s.off);
        Wr { at: if s.off == 0 { rdi } else { intern(&mut t.b, Node::Bin(Op::Add, rdi, o)) }, n: s.n, t: t.term(s.t) }
    }).collect();
    if t.mem.is_some() { let mut seen = Default::default(); for f in &h.facts { if matches!(h.a.ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Slt, ..)) { t.bytes(f.t, &mut seen); } } }
    let mut facts: Vec<Fact> = vec![];
    for f in &h.facts {
        // what is in memory itself is said otherwise
        let Some(x) = t.old(f.t).or_else(|| if matches!(h.a.ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Slt, ..)) { t.told(f.t).map(|x| x86::tv_mx::simp(&mut t.b, &vec![], x, 16)) } else { None }) else { continue };
        // as it stands, and as the terms to come are written
        let y = if matches!(h.a.ns[f.t], Node::Bin(Op::Lt | Op::Eq | Op::Slt, ..)) { x86::tv_mx::simp(&mut t.b, &vec![], x, 16) } else { x };
        for x in [x, y] { if !matches!(t.b.ns[x], Node::Const(_)) && !facts.iter().any(|g| (g.t, g.v) == (x, f.v)) { facts.push(Fact { t: x, v: f.v }); } }
    }
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    let mut cans = cans(h, &mut t);

    if old { olds(h, u, &mut t, &mut cans); }
    if d.is_none() || old { news(h, &mut t, &mut cans); }
    if d.is_none() || old { stays(h, &mut t, &mut cans); }
    if d.is_none() { doubled(h, &mut t, &mut cans); }
    if d.is_some() && old { lives(h, &mut t, &mut cans); }
    // and the holes of the frame, whatever will be there: a block made by the call is none of it
    if d.is_some() && old { for x in &u.hs {
        if x.off == 0 { continue; }
        let p = { let r = var(&mut t.b, V_RSP); x86::tv_term::bin_c(&mut t.b, Op::Add, r, 0u64.wrapping_sub(x.off), 8) };
        match cans.iter_mut().find(|e| e.t == p) { Some(e) => { e.n = e.n.max(x.n); if e.w.is_none() { e.h = e.h.max(x.n); } } None => cans.push(Rd { t: p, n: x.n, w: None, h: x.n }) }
    } }
    if d.is_none() || old { fixed(h, &mut t, &mut cans); }
    // last: what has a name by now only because memory has it counts too
    small(h, &mut t, &mut facts);
    across(h, &mut t, &mut facts);
    below(h, &mut t, &mut facts);
    renamed(&mut t.b, &mut facts);
    let (nv, mark) = (t.nv, (frs.len(), obs.len()));
    let s = SSt { frs, obs, log: vec![], mark, hint: vec![] };
    let mut stk0 = stk;
    if let Some(t) = ret { stk0.push(Slot { off: k, n: 8, t }); }
    if std::env::var("VARS").is_ok_and(|d| d == "all") || std::env::var("VARS").is_ok_and(|d| u64::from_str_radix(&d, 16).is_ok_and(|d| d == pc)) { for (x, y) in &t.to { if let Some(Node::Var(k)) = t.b.ns.get(*y) { eprintln!("  VAR {pc:x} v{k} = {}", if *x < h.a.ns.len() { show(&h.a, *x, 12) } else { "?".into() }); } } }
    let c0 = Stop { f: h.f, a: std::mem::replace(&mut t.b, Arena { ns: vec![] }), facts, m: MS { g, fl, stk: stk0, pc: m.pc, log, x: vec![], hs: m.hs.clone() }, st: s, nv, cans };
    slim::stop(c0, d1)
}

/// The call of a routine at the node `h`, and the cut after it, which `Lc::to` is to number.
pub fn leaf_call(h: &x86::ef_walk::Hit, u: &Fun, rts: &[(Rou, u64)]) -> Result<(Lc, Stop), &'static str> {
    let (st, m, (l, c)) = (&h.st, &h.m, h.leaf.as_ref().unwrap());
    let (k, pc) = x86::ef_match::called_from(&h.a, m).ok_or("no return address")?;
    let tail = pc == OUT;
    let known = |r: usize| x86::tv_term::known(&h.a, &h.facts, m.g[r]);
    let r = match (l, rts.iter().find(|x| x.1 == m.pc).ok_or("no routine")?.0) {
        (Leaf::Alloc, Rou::Alloc) => Rou::Alloc,
        (Leaf::AllocZ, Rou::Zeroed { y }) => Rou::Zeroed { y },
        (Leaf::Realloc, Rou::Realloc { y }) => Rou::Realloc { y },
        (Leaf::Dealloc, r @ (Rou::Dealloc | Rou::Free { .. })) | (Leaf::Exit, r @ Rou::Exit) => r,
        (Leaf::Syscall, Rou::Sys { .. }) => Rou::Sys { nr: known(7).ok_or("a system call's number")? },
        _ => { if std::env::var("SHOW").is_ok() { eprintln!("OTHER {:x} mir {:?}; facts {}", m.pc, st.frs.iter().map(|f| (f.inst, f.bb)).collect::<Vec<_>>(), h.facts.iter().map(|f| format!("{} = {:x}", show(&h.a, f.t, 6), f.v)).collect::<Vec<_>>().join("; ")); } return Err("another routine than MIR's") },
    };
    let (c0, d1) = cut_of(h, u, k, (!tail).then_some(pc), Some(&c.d), !matches!(r, Rou::Sys { .. }));
    if std::env::var("CANS").is_ok_and(|d| u64::from_str_radix(&d, 16).is_ok_and(|d| d == pc)) {
        eprintln!("CANS {pc:x} {}", c0.cans.iter().map(|e| format!("[{}]{} h{} {}", show(&c0.a, e.t, 5), e.n, e.h, e.w.map_or(String::new(), |o| format!("is {} {}", o.n, show(&c0.a, o.t, 5))))).collect::<Vec<_>>().join("; "));
        eprintln!("FROM {pc:x} log {}; facts {}", h.m.log.iter().map(|w| format!("{}@{} = {}", w.n, show(&h.a, w.at, 5), show(&h.a, w.t, 5))).collect::<Vec<_>>().join("; "), h.facts.iter().map(|f| format!("{} = {}", show(&h.a, f.t, 6), f.v)).filter(|f| !f.contains('?') && !f.contains("= 1; can")).collect::<Vec<_>>().join("; "));
    }
    after_leaf(r, k, tail, c0, d1.unwrap(), c.k)
}

/// The call of the routine `r` at the cut `c0`, whose result goes to `d1`, before MIR goes on at `block`: the return address is `k` below the entry's.
pub fn after_leaf(r: Rou, k: u64, tail: bool, c0: Stop, d1: SPl, block: Option<usize>) -> Result<(Lc, Stop), &'static str> {
    let (nv, fl) = (c0.nv, SFl { cf: None, zf: None, sf: None, of: None, lt: None });
    let slots = |s: &[Slot]| -> Vec<Slot> { s.iter().filter(|s| tail || (s.off, s.n) != (k, 8)).map(|s| Slot { off: s.off, n: s.n, t: s.t }).collect() };
    let copy = |s: &SSt| x86::ef_end::st_copy(s);
    let mut a = Arena { ns: c0.a.ns.clone() };
    let pc = if tail { OUT } else { let t = c0.m.stk.iter().find(|s| (s.off, s.n) == (k, 8)).ok_or("no return address")?.t; let Node::Bin(Op::Add, _, c) = a.ns[t] else { return Err("no return address") }; let Node::Const(c) = a.ns[c] else { return Err("no return address") }; c };
    let (rsp, o1) = (var(&mut a, V_RSP), konst(&mut a, 8u64.wrapping_sub(k)));
    let s1 = intern(&mut a, Node::Bin(Op::Add, rsp, o1));
    // after the return: nine registers are new, rax the first
    let g1: Vec<usize> = (0..16).map(|r| match r { 0..=2 => var(&mut a, V_CUT + nv + r), 6..=11 => var(&mut a, V_CUT + nv + r - 3), 4 => s1, _ => c0.m.g[r] }).collect();
    let wrs = || -> Vec<Wr> { c0.m.log.iter().map(|w| Wr { at: w.at, n: w.n, t: w.t }).collect() };
    let m1 = |g: Vec<usize>| MS { g, fl, stk: slots(&c0.m.stk), pc, log: wrs(), x: vec![], hs: c0.m.hs.clone() };
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let ids: Vec<usize> = (0..nv + 9).map(|k| var(&mut a, V_CUT + k)).collect();
    let mut a2 = Arena { ns: a.ns.clone() };
    let c2 = match r {
        Rou::Exit => None,
        _ => {
            let cs = match r { Rou::Dealloc | Rou::Free { .. } => vec![], Rou::Sys { .. } => vec![Ck { n: 8, k: CK::Int(g1[0]) }], _ => vec![Ck { n: 8, k: CK::Word(g1[0]) }] };
            let s2 = x86::ef_put::put(&mut a2, copy(&c0.st), &d1, &cs, 8 * cs.len()).ok_or("where a leaf's result goes")?;
            Some(x86::ef_term::jump(s2, block.ok_or("a leaf that does not return")?).unwrap())
        }
    };
    let ps = (0..c0.st.obs.len()).collect();
    // over an allocation what is held stays, with what is in it; a block given back takes what is held
    let news = matches!(r, Rou::Alloc | Rou::Zeroed { .. });
    let again = || -> Vec<Rd> { c0.cans.iter().map(|e| match r {
        _ if news => Rd { t: e.t, n: e.n, w: e.w.filter(|w| w.n as u64 <= e.h), h: e.h },
        // (and what was in it nobody reads again)
        Rou::Dealloc | Rou::Free { .. } if x86::tv_ret::x_off(&c0.a, e.t, c0.m.g[7]).is_some_and(|d| d < 1 << 40) => Rd { t: e.t, n: e.n, w: None, h: 0 },
        Rou::Dealloc | Rou::Free { .. } | Rou::Exit => Rd { t: e.t, n: e.n, w: e.w, h: 0 },
        _ => Rd { t: e.t, n: e.n, w: None, h: 0 },
    }).collect() };
    let apart = |a: &mut Arena| -> Vec<Fact> { if news && c0.cans.iter().any(|e| e.h > 0) { x86::ef_apart::apart_facts(a, &c0.facts, &c0.cans, g1[0], c0.m.g[7]) } else { c0.facts.clone() } };
    let (f1, f2) = (apart(&mut a), apart(&mut a2));
    let next = Stop { f: c0.f, a: a2, facts: f2, m: m1(g1.clone()), st: c2.unwrap_or_else(|| copy(&c0.st)), nv: nv + 9, cans: again() };
    let c1 = Stop { f: c0.f, a, facts: f1, m: m1(g1), st: copy(&c0.st), nv: nv + 9, cans: again() };
    Ok((Lc { r, k, c0, y: Back { c1, d1, bs, ids, ps }, to: 0 }, next))
}

/// The copy of variable length at the node `h`, and the cut that MIR's terminator leads to, which `Hc::to` is to number.
pub fn haul_call(z: &Wk, h: &x86::ef_walk::Hit, u: &Fun) -> Result<(Hc, Stop), &'static str> {
    let (k, pc) = x86::ef_match::called_from(&h.a, &h.m).ok_or("no return address")?;
    let (c0, _) = cut_of(h, u, k, (pc != OUT).then_some(pc), None, true);
    after_haul(z, k, pc == OUT, c0)
}

/// The jump that is left of a call of `ptr::copy` once the bytes are copied.
pub fn left_of(c: &ctmir::sem_eff_xt::Cx, bd: &ctmir::mir::Body, k: &ctmir::mir::BasicBlock) -> Option<ctmir::mir::TerminatorKind> {
    Some(ctmir::mir::TerminatorKind::Goto { target: x86::ef_haul_x::ends_in(c, bd, k)?.by?.0 })
}

/// The copy at the cut `c0`, whose return address is `k` below the entry's.
pub fn after_haul(z: &Wk, k: u64, tail: bool, c0: Stop) -> Result<(Hc, Stop), &'static str> {
    let nv = c0.nv;
    let mut a = Arena { ns: c0.a.ns.clone() };
    let pc = if tail { OUT } else { let t = c0.m.stk.iter().find(|s| (s.off, s.n) == (k, 8)).ok_or("no return address")?.t; let Node::Bin(Op::Add, _, c) = a.ns[t] else { return Err("no return address") }; let Node::Const(c) = a.ns[c] else { return Err("no return address") }; c };
    let (rsp, o1) = (var(&mut a, V_RSP), konst(&mut a, 8u64.wrapping_sub(k)));
    let s1 = intern(&mut a, Node::Bin(Op::Add, rsp, o1));
    let g: Vec<usize> = (0..16).map(|r| match r { 0..=2 => var(&mut a, V_CUT + nv + r), 6..=11 => var(&mut a, V_CUT + nv + r - 3), 4 => s1, _ => c0.m.g[r] }).collect();
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut a, k)).collect();
    let m1 = || MS { g: g.clone(), fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: c0.m.stk.iter().filter(|s| tail || (s.off, s.n) != (k, 8)).map(|s| Slot { off: s.off, n: s.n, t: s.t }).collect(), pc,
        log: c0.m.log.iter().map(|w| Wr { at: w.at, n: w.n, t: w.t }).collect(), x: vec![], hs: c0.m.hs.clone() };
    let cans = || -> Vec<Rd> { c0.cans.iter().map(|e| Rd { t: e.t, n: e.n, w: None, h: 0 }).collect() };
    let mut a2 = Arena { ns: a.ns.clone() };
    let (bd, bb) = x86::ef_block::here_x(&z.c, &c0.st).ok_or("no block")?;
    let (mut ws, die) = x86::ef_block::term_x(z.rd, &mut a2, &z.c, bd, &c0.facts, &c0.st, left_of(&z.c, bd, bb).as_ref().unwrap_or(&bb.terminator.kind)).ok_or("what follows a copy")?;
    if die || ws.len() != 1 { return Err("what follows a copy"); }
    let w = ws.pop().unwrap();
    let next = Stop { f: c0.f, a: a2, facts: w.facts, m: m1(), st: w.st, nv: nv + 9, cans: cans() };
    let c1 = Stop { f: c0.f, a: Arena { ns: vec![] }, facts: c0.facts.clone(), m: m1(), st: x86::ef_end::st_copy(&c0.st), nv: nv + 9, cans: cans() };
    let (ids, ps) = ((0..nv + 9).map(|k| var(&mut a, V_CUT + k)).collect(), (0..c0.st.obs.len()).collect());
    let c1 = Stop { a, ..c1 };
    Ok((Hc { k, c0, c1, bs, ids, ps, to: 0 }, next))
}

/// A term, for a look.
pub fn show(a: &Arena, t: usize, d: usize) -> String {
    if d == 0 { return "..".into(); }
    match a.ns[t] { Node::Bin(o, x, y) => format!("({} {} {})", show(a, x, d - 1), match o { Op::Add => "+", Op::Sub => "-", Op::And => "&", Op::Or => "|", Op::Xor => "^", Op::Lt => "<", Op::Eq => "==", Op::Shr => ">>", Op::Shl => "<<", _ => "?" }, show(a, y, d - 1)), Node::Low(n, x) => format!("low{n}({})", show(a, x, d - 1)), Node::Load(n, x) => format!("[{}]{n}", show(a, x, d - 1)), Node::Var(k) => format!("v{k}"), Node::Const(c) => format!("{c:#x}"), Node::Can(..) => "can".into(), Node::Live(..) => "live".into() }
}
