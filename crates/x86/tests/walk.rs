//! The walk over the MIR and the machine together (docs/x86/calls.md §2.4a) on functions of the shipped executable (`X86_STATIC`: the file, `TV_STATIC`: `target/static`, from
//! `scripts/static-build.sh dump`). That what it accepts is right is proved; that it accepts the server's functions is not, and is tested here.

use std::collections::BTreeMap;

use x86::ef_reads::Tables;
use x86::ef_routine_x::Rou;
use x86::ef_table::{table, walk_all};
use x86::ef_walk::{Lg, Sort};
use x86::elf::Image;
mod known;
mod walks;
use walks::*;

/// How many nodes a walk from one cut may have: more where the code has no loop, as there it ends.
const NODES: [u64; 2] = [400, 900];
/// The most, for a function whose nodes are quickly looked at.
const MOST: u64 = 4000;
/// Milliseconds of a walk that is still tried with more nodes.
const LONG: u128 = 4000;
/// How many jumps to one place make it one where many ways meet.
const CROWD: usize = 6;

/// Where a search along `next` from each of the `n` places comes back to a place it is on the way from.
fn heads(n: usize, next: impl Fn(usize) -> Vec<usize>) -> Vec<usize> {
    // 1: on the way from where the search began; 2: seen with all that follows
    let (mut c, mut v) = (vec![0u8; n], vec![]);
    for r in 0..n {
        if c[r] != 0 { continue; }
        let mut way = vec![(r, 0)];
        c[r] = 1;
        while let Some((k, i)) = way.pop() {
            let Some(&n) = next(k).get(i) else { c[k] = 2; continue };
            way.push((k, i + 1));
            if c[n] == 1 && !v.contains(&n) { v.push(n); }
            if c[n] == 0 { c[n] = 1; way.push((n, 0)); }
        }
    }
    v
}

/// The term with others in the place of some of those it is made of.
fn instead(a: &mut x86::tv_term::Arena, t: usize, done: &mut std::collections::BTreeMap<usize, usize>, d: usize) -> usize {
    use x86::tv_term::Node;
    if let Some(u) = done.get(&t) { return *u; }
    if d == 0 { return t; }
    let n = match a.ns[t] {
        Node::Bin(op, x, y) => Node::Bin(op, instead(a, x, done, d - 1), instead(a, y, done, d - 1)),
        Node::Low(n, x) => Node::Low(n, instead(a, x, done, d - 1)),
        n => n,
    };
    let u = x86::tv_term::intern(a, n);
    done.insert(t, u);
    u
}

/// Where the code of `is` comes to twice, as far as its direct jumps tell.
fn loops(is: &[(u64, x86::isa::Instr)]) -> Vec<u64> { heads(is.len(), |k| goes(is, k)).into_iter().map(|k| is[k].0).collect() }

/// In how many loops the node `k` of a graph of `n` is, one that begins at it too: a loop is what comes back to its beginning without another way in.
fn nested(n: usize, next: impl Fn(usize) -> Vec<usize>, k: usize) -> usize {
    let to: Vec<Vec<usize>> = (0..n).map(&next).collect();
    let mut from = vec![vec![]; n];
    for (i, v) in to.iter().enumerate() { for &j in v { from[j].push(i); } }
    // what `g` leads to from `at`, but for the node `off`
    let reach = |g: &[Vec<usize>], at: Vec<usize>, off: usize| { let (mut seen, mut todo) = (vec![false; n], at); while let Some(i) = todo.pop() { if i != off && !std::mem::replace(&mut seen[i], true) { todo.extend(&g[i]); } } seen };
    heads(n, &next).into_iter().filter(|&h| {
        let other = reach(&to, vec![0], h);
        let ends: Vec<usize> = from[h].iter().copied().filter(|&t| !other[t]).collect();
        !ends.is_empty() && (k == h || reach(&from, ends, h)[k])
    }).count()
}

/// In how many loops the instruction at `pc` is.
fn nested_at(is: &[(u64, x86::isa::Instr)], pc: u64) -> usize { is.iter().position(|x| x.0 == pc).map_or(0, |k| nested(is.len(), |k| goes(is, k), k)) }

/// Whether many ways of the machine meet at `pc`.
fn crowded(is: &[(u64, x86::isa::Instr)], pc: u64) -> bool { is.iter().filter(|x| matches!(x.1, x86::isa::Instr::Jcc { t, .. } if t == pc)).count() >= CROWD }

/// In how many loops MIR is at a cut at `pc`, where the machine may have left a comparison that it had unrolled.
fn clear_at(is: &[(u64, x86::isa::Instr)], pc: u64) -> Option<usize> { crowded(is, pc).then(|| nested_at(is, pc)) }

/// Where the instruction `k` may go on, as far as its direct jumps tell.
fn goes(is: &[(u64, x86::isa::Instr)], k: usize) -> Vec<usize> {
    use x86::isa::{Instr, Target};
    let t = match is[k].1 { Instr::Jmp { t: Target::Direct(t) } | Instr::Jcc { t, .. } => is.binary_search_by_key(&t, |x| x.0).ok(), _ => None };
    let ends = matches!(is[k].1, Instr::Jmp { .. } | Instr::Ret | Instr::Ud2);
    t.into_iter().chain((!ends && k + 1 < is.len()).then_some(k + 1)).collect()
}

/// Where the machine goes on when it has left all loops, if it returns from there.
fn exits(is: &[(u64, x86::isa::Instr)]) -> Vec<u64> {
    let deep: Vec<bool> = (0..is.len()).map(|k| nested_at(is, is[k].0) > 0).collect();
    let back = |k: usize| { let (mut seen, mut todo) = (vec![false; is.len()], vec![k]); while let Some(i) = todo.pop() { if !std::mem::replace(&mut seen[i], true) { todo.extend(goes(is, i)); } } (0..is.len()).any(|i| seen[i] && matches!(is[i].1, x86::isa::Instr::Ret)) };
    let v: std::collections::BTreeSet<usize> = (0..is.len()).filter(|&k| deep[k]).flat_map(|k| goes(is, k)).filter(|&k| !deep[k]).collect();
    v.into_iter().filter(|&k| back(k)).map(|k| is[k].0).collect()
}

/// How far below the entry's `rsp` the bytes are that the instruction at `pc` reads from the frame and of which the state `at` knows nothing.
fn unwritten(is: &[(u64, x86::isa::Instr)], pc: u64, at: Option<&(x86::tv_term::Arena, Vec<x86::tv_term::Fact>, x86::ef_state::SSt, x86::tv_sym::MS)>, u: &x86::ef_act::Fun) -> Vec<u64> {
    use x86::tv_term::{Node, Op};
    let (Some((a, _, _, m)), Some(i)) = (at, is.iter().find(|x| x.0 == pc)) else { return vec![] };
    let Some((mm, w)) = x86::tv_rom::mem_of(&i.1) else { return vec![] };
    let (Some(b), false) = (mm.base, mm.rip) else { return vec![] };
    // (by a register that is a constant now: a loop that goes through the frame, as LLVM swaps two large values word by word)
    let by = match mm.index { None => 0, Some(r) => match a.ns[m.g[r as usize]] { Node::Const(c) => c.wrapping_mul(mm.scale as u64), _ => return vec![] } };
    let t = m.g[b as usize];
    let top = |t: usize| matches!(a.ns[t], Node::Var(x86::tv_sym::V_RSP));
    let c = match a.ns[t] { Node::Bin(Op::Add, x, y) if top(x) => match a.ns[y] { Node::Const(c) => c, _ => return vec![] }, _ if top(t) => 0, _ => return vec![] };
    let off = 0u64.wrapping_sub(c.wrapping_add(mm.disp as u64).wrapping_add(by));
    if off > u.g.stk || off < w as u64 { return vec![]; }
    let bare = |o: &u64| !m.stk.iter().any(|s| s.off >= *o && s.off - (s.n as u64) < *o) && !m.hs.iter().any(|h| h.off >= *o && h.off - h.n < *o) && !u.raws.contains(&(*o, 1));
    let v: Vec<u64> = (0..w as u64).map(|k| off - k).filter(&bare).collect();
    // the laps to come read what lies above, as far as nobody has written it
    if mm.index.is_none() || v.is_empty() { return v; }
    v.into_iter().chain((1..=off - w as u64).rev().take(1024).take_while(&bare)).collect()
}

/// Where the last `n` writes before `p` begin, in the straight piece of code that leads there.
fn before(is: &[(u64, x86::isa::Instr)], p: u64, n: usize) -> Option<u64> {
    use x86::isa::{Instr, Opnd};
    let (mut k, mut n) = (is.iter().position(|x| x.0 == p)?, n);
    while k > 0 {
        k -= 1;
        match is[k].1 {
            Instr::Mov { dst: Opnd::Mem(_), .. } | Instr::Un { dst: Opnd::Mem(_), .. } | Instr::Sse { dst: Opnd::Mem(_), .. } | Instr::Alu { dst: Opnd::Mem(_), .. } => { n -= 1; if n == 0 { return Some(whole(is, is[k].0)); } }
            Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Call { .. } | Instr::Ret | Instr::Ud2 => return None,
            _ => {}
        }
        if is.iter().any(|x| matches!(x.1, Instr::Jcc { t, .. } if t == is[k].0)) { return None; }
    }
    None
}

/// Whether an instruction addresses the frame by `rsp` and another register.
fn indexed(is: &[(u64, x86::isa::Instr)]) -> bool {
    use x86::isa::{Instr, Opnd};
    let to = |i: &Instr| match i { Instr::Mov { dst: Opnd::Mem(mm), .. } | Instr::Un { dst: Opnd::Mem(mm), .. } | Instr::Sse { dst: Opnd::Mem(mm), .. } => Some(*mm), _ => None };
    is.iter().any(|i| [x86::tv_rom::mem_of(&i.1).map(|x| x.0), to(&i.1)].iter().flatten().any(|mm| mm.base.is_some_and(|b| b as usize == 4) && mm.index.is_some()))
}

/// `p`, or the comparison before it whose flags are read after it: a cut keeps no flags.
fn whole(is: &[(u64, x86::isa::Instr)], p: u64) -> u64 {
    use x86::isa::{Alu, Instr};
    let Some(i) = is.iter().position(|x| x.0 == p) else { return p };
    let reads = |x: &Instr| matches!(x, Instr::Jcc { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } | Instr::Alu { op: Alu::Adc | Alu::Sbb, .. });
    let plain = |x: &Instr| matches!(x, Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Push { .. } | Instr::Pop { .. } | Instr::Nop | Instr::Sse { .. } | Instr::Conv { .. } | Instr::Cwd { .. } | Instr::Setcc { .. } | Instr::Cmov { .. });
    let next = is[i..].iter().find(|x| reads(&x.1) || !plain(&x.1));
    if !next.is_some_and(|x| reads(&x.1)) { return p; }
    is[..i].iter().rev().find(|x| !plain(&x.1)).map_or(p, |x| if matches!(x.1, Instr::Alu { .. } | Instr::Un { .. } | Instr::Sh { .. } | Instr::Bit { .. } | Instr::Scan { .. }) { x.0 } else { p })
}

/// Whether the loop of the machine at `head` goes round a constant number of times from where the registers hold `g`: no call, and each way out compares a register that is a constant there, and
/// that the loop only steps by constants, with another. LLVM makes such a loop of one large assignment or swap.
fn counted(is: &[(u64, x86::isa::Instr)], head: u64, g: impl Fn(usize) -> bool) -> bool {
    use x86::isa::{Alu, Instr, Opnd, Target};
    let at = |r: &x86::isa::Gpr| *r as usize;
    let Some(i) = is.iter().position(|x| x.0 == head) else { return false };
    let Some(j) = is.iter().rposition(|x| matches!(x.1, Instr::Jmp { t: Target::Direct(t) } | Instr::Jcc { t, .. } if t == head)).filter(|j| *j >= i) else { return false };
    let body = &is[i..=j];
    let steps = |x: &Instr, r: usize| match x { Instr::Alu { op: Alu::Add | Alu::Sub, dst: Opnd::Reg(d), src: Opnd::Imm(_), .. } | Instr::Un { op: x86::isa::Unary::Inc | x86::isa::Unary::Dec, dst: Opnd::Reg(d), .. } => at(d) == r, _ => false };
    let sets = |x: &Instr, r: usize| match x {
        Instr::Alu { op: Alu::Cmp | Alu::Test, .. } => false,
        Instr::Alu { dst: Opnd::Reg(d), .. } | Instr::Mov { dst: Opnd::Reg(d), .. } | Instr::Movx { dst: d, .. } | Instr::Lea { dst: d, .. } | Instr::Sh { dst: Opnd::Reg(d), .. } | Instr::Un { dst: Opnd::Reg(d), .. }
        | Instr::Imul { dst: d, .. } | Instr::Setcc { dst: Opnd::Reg(d), .. } | Instr::Cmov { dst: d, .. } | Instr::Pop { dst: Opnd::Reg(d) } | Instr::Sse { dst: Opnd::Reg(d), .. } => at(d) == r,
        _ => false,
    };
    body.iter().enumerate().all(|(k, x)| match x.1 {
        Instr::Alu { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Un { .. } | Instr::Sse { .. } | Instr::Nop | Instr::Jmp { t: Target::Direct(_) } => true,
        Instr::Jcc { .. } => body[..k].iter().rev().map(|x| x.1).find(|x| matches!(x, Instr::Alu { .. } | Instr::Un { .. })).is_some_and(|x| match x {
            Instr::Alu { op: Alu::Cmp | Alu::Add | Alu::Sub, dst: Opnd::Reg(d), src: Opnd::Imm(_), .. } | Instr::Un { dst: Opnd::Reg(d), .. } => g(at(&d)) && body.iter().all(|y| steps(&y.1, at(&d)) || !sets(&y.1, at(&d))),
            _ => false,
        }),
        _ => false,
    })
}

/// Whether the loop at `head`, which is `counted`, does nothing but move words from one place to another, at most `MOVES` times round: it is one assignment or swap, whatever loop MIR may be at.
fn moves(is: &[(u64, x86::isa::Instr)], head: u64) -> bool {
    use x86::isa::{Alu, Instr, Opnd, Target};
    let Some(i) = is.iter().position(|x| x.0 == head) else { return false };
    let Some(j) = is.iter().rposition(|x| matches!(x.1, Instr::Jmp { t: Target::Direct(t) } | Instr::Jcc { t, .. } if t == head)).filter(|j| *j >= i) else { return false };
    let mem = |o: &Opnd| matches!(o, Opnd::Mem(_));
    let ends: Vec<(u8, i64)> = is[i..=j].iter().filter_map(|x| match x.1 { Instr::Alu { op: Alu::Cmp, dst: Opnd::Reg(d), src: Opnd::Imm(n), .. } => Some((d as u8, n)), _ => None }).collect();
    let steps: Vec<(u8, i64)> = is[i..=j].iter().filter_map(|x| match x.1 { Instr::Alu { op: Alu::Add, dst: Opnd::Reg(d), src: Opnd::Imm(n), .. } => Some((d as u8, n)), Instr::Un { op: x86::isa::Unary::Inc, dst: Opnd::Reg(d), .. } => Some((d as u8, 1)), _ => None }).collect();
    matches!((&ends[..], &steps[..]), ([(r, n)], [(q, k)]) if r == q && *k > 0 && *n > 0 && n / k <= MOVES)
        && is[i..=j].iter().all(|x| match x.1 { Instr::Mov { dst, src, .. } | Instr::Sse { dst, src, .. } => mem(&dst) || mem(&src), Instr::Alu { op: Alu::Cmp | Alu::Add, dst: Opnd::Reg(_), .. } | Instr::Un { .. } | Instr::Nop | Instr::Jmp { .. } | Instr::Jcc { .. } => true, _ => false })
}
const MOVES: i64 = 64;

/// The blocks of a body that a loop begins at.
fn rounds(b: &ctmir::mir::Body) -> Vec<usize> { heads(b.blocks.len(), |k| nexts(&b.blocks[k])) }

/// Where the block may go on, unwinding aside.
fn nexts(k: &ctmir::mir::BasicBlock) -> Vec<usize> {
    use ctmir::mir::TerminatorKind::*;
    match &k.terminator.kind {
        Goto { target } | Drop { target, .. } | Assert { target, .. } => vec![*target],
        SwitchInt { targets, .. } => targets.branches.iter().map(|b| b.1).chain([targets.otherwise]).collect(),
        Call { target, .. } => target.iter().copied().collect(),
        _ => vec![],
    }
}

/// How many of the nodes at one stop are tried with the cuts there.
const TRIES: usize = 64;

/// The activations that MIR is in, and the block of each.
fn way(st: &x86::ef_state::SSt) -> Vec<(usize, usize)> { st.frs.iter().map(|f| (f.inst, f.bb)).collect() }

/// MIR is at one place in the two, and of its locals the same ones have places that others may know: only of such two is there one cut (a local that nothing was written to yet has none, as on the way
/// that never does).
fn alike(x: &x86::ef_state::SSt, y: &x86::ef_state::SSt) -> bool {
    use x86::ef_state::LK;
    let open = |st: &x86::ef_state::SSt| -> Vec<Vec<bool>> { st.frs.iter().map(|f| f.locs.iter().map(|l| matches!(l, LK::Pub(..))).collect()).collect() };
    way(x) == way(y) && open(x) == open(y)
}

/// The places of the cut `c` that lie at like distances and have the same in them, as the elements of an array that has just been filled: a loop that goes through them takes one after another
/// away, each in a round of its own. Those of the family are gone at once.
fn whole_row(c: &mut x86::ef_cut::Stop) {
    use x86::tv_term::{Node, Op};
    let of = |a: &x86::tv_term::Arena, e: &x86::ef_act::Rd| {
        let w = e.w?;
        let Node::Const(v) = a.ns[w.t] else { return None };
        let b = match a.ns[e.t] { Node::Bin(Op::Add, b, k) if matches!(a.ns[k], Node::Const(_)) => b, _ => e.t };
        Some((b, e.n, w.n, v))
    };
    let ks: Vec<_> = c.cans.iter().map(|e| of(&c.a, e)).collect();
    let many: Vec<bool> = ks.iter().map(|k| k.is_some() && ks.iter().filter(|x| *x == k).count() >= 4).collect();
    let mut i = 0;
    c.cans.retain(|_| { i += 1; !many[i - 1] });
}

/// Whether MIR at `g` is out of the loop that begins at `h`: in a function that both are in, it is where no way leads back.
fn left(m: &ctmir::mir::MirCrate, h: &[(usize, usize)], g: &[(usize, usize)]) -> bool {
    let Some(d) = h.iter().zip(g).position(|(x, y)| x != y) else { return h.len() > g.len() };
    if h[d].0 != g[d].0 { return false; }
    let b = m.insts[h[d].0].body.as_ref().unwrap();
    let (mut to, mut seen) = (vec![g[d].1], std::collections::BTreeSet::new());
    while let Some(k) = to.pop() { if k == h[d].1 { return false; } if seen.insert(k) { to.extend(nexts(&b.blocks[k])); } }
    true
}

/// Whether MIR at `g` is in the loop that begins at `h`, in the same activation: there is a way from the one to the other and back.
fn inside(m: &ctmir::mir::MirCrate, h: &[(usize, usize)], g: &[(usize, usize)]) -> bool {
    let n = h.len();
    if g.len() != n || h[..n - 1] != g[..n - 1] || h[n - 1].0 != g[n - 1].0 { return false; }
    let b = m.insts[h[n - 1].0].body.as_ref().unwrap();
    let goes = |x: usize, y: usize| {
        let (mut to, mut seen) = (nexts(&b.blocks[x]), std::collections::BTreeSet::new());
        while let Some(k) = to.pop() { if k == y { return true; } if seen.insert(k) { to.extend(nexts(&b.blocks[k])); } }
        false
    };
    goes(h[n - 1].1, g[n - 1].1) && goes(g[n - 1].1, h[n - 1].1)
}

/// Whether MIR at `g`, a place in the loop with the head `h`, may have come there straight from the head: no call is on the way.
fn straight(m: &ctmir::mir::MirCrate, h: &[(usize, usize)], g: &[(usize, usize)]) -> bool {
    let n = h.len();
    let b = m.insts[h[n - 1].0].body.as_ref().unwrap();
    let (mut to, mut seen) = (vec![h[n - 1].1], std::collections::BTreeSet::new());
    while let Some(k) = to.pop() {
        if k == g[n - 1].1 { return true; }
        if seen.insert(k) && !matches!(b.blocks[k].terminator.kind, ctmir::mir::TerminatorKind::Call { .. }) { to.extend(nexts(&b.blocks[k])); }
    }
    false
}

/// The places where the two logs leave something else, in pieces as small as `ef_logs` makes them.
fn differ(a: &mut x86::tv_term::Arena, fs: &Vec<x86::tv_term::Fact>, ml: &[x86::tv_mem::Wr], sl: &[x86::tv_mem::Wr]) {
    // without what both end with, as `logs_same` leaves it out
    let k = ml.iter().rev().zip(sl.iter().rev()).take_while(|(x, y)| x.n == y.n && walks::trial::same(a, fs, x.at, y.at, x86::ef_same::NEST) && walks::trial::same(a, fs, x.t, y.t, x86::ef_same::NEST)).count();
    let [l1, l2] = [ml, sl].map(|l| l[..l.len() - k].iter().map(|w| x86::tv_mem::Wr { at: w.at, n: w.n, t: w.t }).collect::<Vec<_>>());
    for w in l1.iter().chain(&l2) { // as `ef_logs::agree_x` halves it
        let mut todo = vec![(0u64, w.n)];
        while let Some((j, n)) = todo.pop() {
        let p = x86::tv_term::bin_c(a, x86::tv_term::Op::Add, w.at, j, 8);
        let r = [&l1, &l2].map(|l| x86::ef_logs::read(a, fs, l, p, n));
        if let [Some(x), Some(y)] = r { if walks::trial::same(a, fs, x, y, x86::ef_same::NEST) { continue; } }
        eprintln!("  DIF {} of {}: {}", n, walks::show(a, p, 6), r.map(|x| x.map_or("?".into(), |x| walks::show(a, x, 8))).join(" / "));
        if n > 1 { todo.push((j + n as u64 / 2, n / 2)); todo.push((j, n / 2)); }
    } }
}

/// A cut at one of the nodes `v` with the machine at one stop: one like a cut `on` that there is, else one where a loop of MIR begins, else the last, where MIR could not go on; but only
/// where both have written the same.
fn pin(m: &ctmir::mir::MirCrate, u: &x86::ef_act::Fun, v: &[x86::ef_walk::Hit], on: &[(usize, &x86::ef_cut::Stop)], to: &[usize], calls: &[usize], dead: &[usize], deep: usize, gone: bool, clear: Option<usize>, back: Option<&x86::ef_state::SSt>, early: &mut Early, flags: &mut Early) -> Result<(Option<usize>, x86::ef_cut::Stop), &'static str> {
    let wrote = all_of(v, |h| { let mut a = x86::tv_term::Arena { ns: h.a.ns.clone() }; x86::ef_logs::logs_same(&mut a, &h.facts, &h.m.log, &h.st.log, x86::ef_arrive::but_x(u)) });
    let same: Vec<&x86::ef_walk::Hit> = v.iter().zip(wrote).filter(|x| x.1).map(|x| x.0).collect();
    // the bytes that have been written otherwise
    if same.is_empty() && std::env::var("DIF").is_ok() { for h in v.iter().take(4) {
        let mut a = x86::tv_term::Arena { ns: h.a.ns.clone() };
        eprintln!("DIF {:x} {:?}", h.m.pc, way(&h.st));
        differ(&mut a, &h.facts, &h.m.log, &h.st.log);
    } }
    let make = |h: &x86::ef_walk::Hit| -> Result<x86::ef_cut::Stop, &'static str> {
        let k = x86::ef_match::past(&h.a, h.m.g[4], x86::tv_sym::V_RSP).ok_or("a pin: the stack pointer")?;
        // a register that nothing reads any more has a name of its own
        let mut h = walks::alike(h);
        for r in dead { h.m.g[*r] = x86::tv_term::intern(&mut h.a, x86::tv_term::Node::Var(1_000_000 + r)); }
        // and a selection of which the facts tell the side is that side
        for r in 0..16 {
            if r == 4 || !walks::chooses(&h.a, h.m.g[r], 16) { continue; }
            let t = x86::tv_mx::simp(&mut h.a, &h.facts, h.m.g[r], 16);
            if !walks::chooses(&h.a, t, 16) { h.m.g[r] = t; }
        }
        // and a value that the facts tell to be one that MIR has is that: by a name of its own it is not MIR's any more
        let mut has: Vec<(usize, usize)> = h.st.frs.iter().flat_map(|f| &f.locs).filter_map(|l| if let x86::ef_state::LK::Pub(t, n, _) = l { Some((*t, *n as usize)) } else { None }).collect();
        for o in h.st.obs.iter().filter(|o| o.live) { for c in &o.cs { if let x86::ef_val::CK::Int(t) = c.k { has.push((t, c.n as usize)); } } }
        for r in 0..16 {
            let t = h.m.g[r];
            if r == 4 || has.iter().any(|x| x.0 == t) || !matches!(h.a.ns[t], x86::tv_term::Node::Bin(..) | x86::tv_term::Node::Low(..) | x86::tv_term::Node::Load(..)) { continue; }
            let load = matches!(h.a.ns[t], x86::tv_term::Node::Load(..));
            let u = x86::tv_mx::simp(&mut h.a, &h.facts, t, 16);
            if u == t && !load { continue; }
            // cut to its size where it may be larger
            let x = has.iter().find(|x| x.0 == u || matches!(x.1, 1 | 2 | 4) && x86::tv_term::low(&mut h.a, x.1 as u8, x.0) == u).copied();
            // or in MIR's own words: a borrow, say, that each side works out in its own order, or half of a word that MIR has read whole
            let x = x.or_else(|| if load || matches!(h.a.ns[u], x86::tv_term::Node::Bin(..) | x86::tv_term::Node::Low(..)) { has.iter().find(|x| matches!(h.a.ns[x.0], x86::tv_term::Node::Bin(..) | x86::tv_term::Node::Low(..)) && walks::trial::same(&mut h.a, &h.facts, x.0, u, 1)).copied() } else { None });
            if let Some((x, n)) = x {
                let x = if x == u || n < 8 && (x86::tv_term::range(&h.a, &h.facts, x).1 >> (8 * n) == 0 || x86::tv_term::range(&h.a, &h.facts, u).1 >> (8 * n) == 0) { x } else { u };
                h.m.g[r] = x;
                // what has been asked of it, asked of what it is now
                for k in 0..h.facts.len() {
                    let x86::tv_term::Fact { t: q, v } = h.facts[k];
                    if let x86::tv_term::Node::Bin(op @ (x86::tv_term::Op::Lt | x86::tv_term::Op::Eq), y, z) = h.a.ns[q] { if y == t || z == t {
                        let q = x86::tv_term::bin(&mut h.a, op, if y == t { x } else { y }, if z == t { x } else { z }, 8);
                        // as far as who arrives can tell: a cut that knows more refuses the state it is made of
                        if walks::trial::is(&mut h.a, &h.facts, q, v) { h.facts.push(x86::tv_term::Fact { t: q, v }); }
                    } }
                }
            }
        }
        // and what comes to the same in every state tried, each side having put it together in its own way: a word of bytes, say
        let made = |a: &x86::tv_term::Arena, t: usize| matches!(a.ns[t], x86::tv_term::Node::Bin(..));
        let words: Vec<usize> = has.iter().filter(|x| x.1 == 8 && made(&h.a, x.0)).map(|x| x.0).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
        let regs: Vec<usize> = (0..16).filter(|r| *r != 4 && made(&h.a, h.m.g[*r]) && !has.iter().any(|x| x.0 == h.m.g[*r])).collect();
        if !words.is_empty() && !regs.is_empty() {
            let vs = walks::trial::prints(&h.a, &h.facts, words.iter().copied());
            let rs = walks::trial::prints(&h.a, &h.facts, regs.iter().map(|r| h.m.g[*r]).collect::<Vec<_>>().into_iter());
            for (r, v) in regs.iter().zip(rs) {
                let Some(k) = vs.iter().position(|w| *w == v) else { continue };
                let t = h.m.g[*r];
                // the same sum in another order is found out later, and the facts may speak of this one's parts
                if x86::tv_lin::off(&h.a, &h.facts, t, words[k]) == Some(0) { continue; }
                let ok = walks::trial::same(&mut h.a, &h.facts, t, words[k], x86::ef_same::NEST);
                if std::env::var("SHOW").is_ok() && !ok { eprintln!("  ALIKE {:x} r{r}: {} and {}", h.m.pc, term(&h.a, t), term(&h.a, words[k])); }
                if ok {
                    h.m.g[*r] = words[k];
                    // what the facts say of the one they say of the other
                    let mut done = std::collections::BTreeMap::from([(t, words[k])]);
                    for i in 0..h.facts.len() {
                        let f = h.facts[i];
                        let u = instead(&mut h.a, f.t, &mut done, 8);
                        if u != f.t { h.facts.push(x86::tv_term::Fact { t: u, v: f.v }); }
                    }
                }
            }
        }
        // an address that MIR has too, as MIR has it, and so what the machine has added up of it already
        let mut made: Vec<usize> = vec![];
        for f in &h.st.frs { for l in &f.locs { if let x86::ef_state::LK::Pub(t, ..) = l { made.push(*t); } } }
        for o in &h.st.obs { for c in &o.cs { if let x86::ef_val::CK::Word(t) = c.k { made.push(t); } } }
        for i in 0..made.len() { if let x86::tv_term::Node::Bin(x86::tv_term::Op::Add, x, y) = h.a.ns[made[i]] { for t in [x, y] { if matches!(h.a.ns[t], x86::tv_term::Node::Bin(x86::tv_term::Op::Mul, ..)) { made.push(t); } } } }
        made.retain(|t| walks::scaled(&h.a, *t));
        for r in 0..16 {
            let t = h.m.g[r];
            if r == 4 || made.contains(&t) || !walks::scaled(&h.a, t) { continue; }
            if let Some(u) = made.iter().copied().find(|u| walks::trial::same(&mut h.a, &h.facts, t, *u, x86::ef_same::NEST)) { h.m.g[r] = u; }
        }
        Ok(cut_of(&h, u, 0u64.wrapping_sub(k), None, None, true).0)
    };
    // (as far as MIR has come without a guess: a guess is one more fact about values, with the machine and what it has shown as they were; the same said in other words is none,
    // nor that a truth value is below 2)
    // two ways of the machine differ in what one of its branches has told; each node has an arena of its own, so terms are compared by what they are
    let keys: Vec<(*const x86::ef_walk::Hit, Vec<u64>, std::collections::BTreeMap<u64, u64>)> = if clear.is_none() { vec![] } else { v.iter().map(|h| {
        use std::hash::{Hash, Hasher};
        use x86::tv_term::{Node, Op};
        let mut a = x86::tv_term::Arena { ns: h.a.ns.clone() };
        let plain: Vec<(usize, u64)> = h.facts.iter().filter(|f| !matches!(a.ns[f.t], Node::Can(..) | Node::Live(..) | Node::Bin(Op::Xor, ..)) && !matches!(a.ns[f.t], Node::Bin(Op::Lt, _, b) if f.v == 1 && matches!(a.ns[b], Node::Const(2)))).map(|f| (f.t, f.v)).collect();
        let plain: Vec<(usize, u64)> = plain.into_iter().map(|(t, v)| {
            let (mut t, mut v) = (x86::tv_mx::simp(&mut a, &vec![], t, 16), v);
            while let Node::Bin(Op::Eq, x, z) = a.ns[t] { if matches!(a.ns[z], Node::Const(0)) && matches!(a.ns[x], Node::Bin(Op::Eq | Op::Lt | Op::Slt, ..)) { t = x; v = 1 - v; } else { break } }
            (t, v)
        }).collect();
        let mut ks: Vec<u64> = vec![];
        for n in &a.ns {
            let mut s = std::collections::hash_map::DefaultHasher::new();
            match *n {
                Node::Var(v) => (0u8, v).hash(&mut s),
                Node::Const(c) => (1u8, c).hash(&mut s),
                Node::Bin(op, x, y) => (2u8, op as u8, ks[x], ks[y]).hash(&mut s),
                Node::Low(n, x) => (3u8, n, ks[x]).hash(&mut s),
                Node::Load(n, x) => (4u8, n, ks[x]).hash(&mut s),
                Node::Can(w, p, n) => (5u8, w, ks[p], ks[n]).hash(&mut s),
                Node::Live(p, n) => (6u8, ks[p], ks[n]).hash(&mut s),
            }
            ks.push(s.finish());
        }
        (std::ptr::from_ref(h), h.m.g.iter().map(|t| ks[*t]).collect(), plain.into_iter().map(|(t, v)| (ks[t], v)).collect())
    }).collect() };
    let sure = |h: &x86::ef_walk::Hit| {
        let k = keys.iter().find(|k| std::ptr::eq(k.0, h)).unwrap();
        !keys.iter().any(|x| x.2.len() < k.2.len() && x.1 == k.1 && x.2.iter().all(|(t, v)| k.2.get(t).is_none_or(|w| w == v)))
    };
    // where many ways of the machine meet, no node counts that MIR has come to by a guess: a lap or more ahead it is at the same place as before
    let same = if clear.is_some() && same.iter().any(|h| sure(h)) { same.into_iter().filter(|h| sure(h)).collect() } else { same };
    let head = |h: &x86::ef_walk::Hit| { let f = h.st.frs.last().unwrap(); m.insts[f.inst].body.as_ref().is_some_and(|b| rounds(b).contains(&f.bb)) };
    // nor inside of a function that the machine is yet to call (`to`), nor past it: MIR waits at the call for it
    let within = |h: &x86::ef_walk::Hit| h.st.frs[1..].iter().position(|f| to.contains(&f.inst)).map(|j| way(&h.st)[..=j].to_vec());
    let at: Vec<_> = v.iter().filter_map(within).collect();
    let out: Vec<_> = same.iter().copied().filter(|h| within(h).is_none() && !at.iter().any(|w| left(m, w, &way(&h.st)))).collect();
    let same = if out.is_empty() { same } else { out };
    // not the beginning of a loop that MIR has left by the time it gets to that of another
    let heads: Vec<_> = same.iter().filter(|h| head(h)).map(|h| way(&h.st)).collect();
    // (unless the function has been lost by that: the machine may be at the first loop still, and MIR past it by a guess)
    let kept: Vec<_> = same.iter().copied().filter(|h| !head(h) || !heads.iter().any(|g| left(m, &way(&h.st), g))).collect();
    let same = if *early == Early::Taken { same } else { if kept.len() < same.len() { *early = Early::Open; } kept };
    // a call came back to where MIR's loop begins, and the machine has gone from there to where its own does: MIR must go on from cut to cut too, and is there again only a lap ahead
    let same = match back.map(way).and_then(|w| same.iter().position(|h| way(&h.st) == w).map(|k| (w, k))) {
        Some((w, k)) if *early != Early::Taken && k > 0 && head(same[k]) && same[..k].iter().any(|h| inside(m, &w, &way(&h.st))) => {
            *early = Early::Open;
            same.into_iter().take(k).filter(|h| inside(m, &w, &way(&h.st))).collect()
        }
        _ => same,
    };
    // the loop that is in as many others as the machine's
    let mut same = same;
    // a loop that the machine has unrolled: MIR has made as many laps when it holds the most of what the machine has written, on its own stack too
    let made = |h: &x86::ef_walk::Hit| {
        let has: std::collections::BTreeSet<usize> = h.st.obs.iter().filter(|o| o.live).flat_map(|o| &o.cs).filter_map(|c| if let x86::ef_val::CK::Int(t) | x86::ef_val::CK::Word(t) = c.k { Some(t) } else { None }).collect();
        h.m.log.iter().map(|w| w.t).chain(h.m.stk.iter().map(|s| s.t)).filter(|t| !matches!(h.a.ns[*t], x86::tv_term::Node::Const(_) | x86::tv_term::Node::Var(_)) && has.contains(t)).collect::<std::collections::BTreeSet<_>>().len()
    };
    // and when what is to lie in the machine's frame does so: it could only be put there with the same in it
    let out = |h: &x86::ef_walk::Hit| h.st.obs.iter().filter(|o| o.live && o.pos > 0).count();
    if clear.is_none() { same.sort_by_key(|h| (out(h), std::cmp::Reverse(made(h)))); }
    // MIR goes round a loop with a counter that it knows without a stop, and is at one place many times: first where it holds the most of what is in the machine's registers
    // (by what they come to: each side has its own words for the same; and of these, where the most of MIR's own places have one: a loop begins with copies of what it was given)
    let holds = |h: &x86::ef_walk::Hit| {
        // (not what the facts tell to be a number: a flag of MIR's that is 0 is no register that happens to be)
        let told: std::collections::BTreeSet<usize> = h.facts.iter().map(|f| f.t).collect();
        let made = |t: &usize| !matches!(h.a.ns[*t], x86::tv_term::Node::Const(_)) && !told.contains(t);
        let has = walks::trial::prints(&h.a, &h.facts, h.st.obs.iter().filter(|o| o.live).flat_map(|o| &o.cs).filter_map(|c| if let x86::ef_val::CK::Int(t) = c.k { Some(t) } else { None }).filter(|t| made(t)));
        let regs: std::collections::BTreeSet<_> = walks::trial::prints(&h.a, &h.facts, h.m.g.iter().copied().filter(|t| made(t))).into_iter().collect();
        (regs.iter().filter(|t| has.contains(t)).count(), has.iter().filter(|t| regs.contains(*t)).count())
    };
    if clear.is_none() && same.len() > 1 {
        // (not round again through a function that the machine is yet to call in the loop)
        let of = |h: &x86::ef_walk::Hit| v.iter().position(|x| std::ptr::eq(x, h)).unwrap();
        let round = |k: usize| { let (w, n) = (way(&same[k].st), of(same[k])); same[..k].iter().find(|g| way(&g.st) == w).is_some_and(|g| of(g) < n && v[of(g)..n].iter().any(|x| x.st.frs[1..].iter().any(|f| calls.contains(&f.inst)))) };
        let mut hs: Vec<((usize, usize), Vec<(usize, usize)>)> = all_of(&(0..same.len()).collect::<Vec<_>>(), |&k| (if round(k) { (0, 0) } else { holds(same[k]) }, way(&same[k].st)));
        for i in 0..same.len() {
            let Some(k) = (i..same.len()).filter(|k| hs[*k].1 == hs[i].1).max_by_key(|k| (hs[*k].0, std::cmp::Reverse(*k))) else { continue };
            if k > i && hs[k].0 > hs[i].0 { same.swap(i, k); hs.swap(i, k); }
        }
        // the laps where MIR has less of it are none to join the machine's with
        let keep: Vec<bool> = hs.iter().map(|h| !hs.iter().any(|g| g.1 == h.1 && g.0.0 > h.0.0 + 1)).collect();
        let mut k = 0;
        same.retain(|_| { k += 1; keep[k - 1] });
    }
    // of the beginnings of two loops, one after the other in a third, the one where MIR has made what the machine has: the machine may have unrolled the first
    let ways: std::collections::BTreeSet<_> = same.iter().filter(|h| head(h)).map(|h| way(&h.st)).collect();
    if clear.is_none() && ways.len() > 1 && ways.len() <= 4 {
        use x86::tv_term::Node;
        let score = |h: &x86::ef_walk::Hit| -> usize {
            let made = |t: &usize| matches!(h.a.ns[*t], Node::Bin(..));
            let has: std::collections::BTreeSet<_> = walks::trial::prints(&h.a, &h.facts, h.st.obs.iter().filter(|o| o.live).flat_map(|o| &o.cs).filter_map(|c| if let x86::ef_val::CK::Int(t) = c.k { Some(t) } else { None }).filter(|t| made(t))).into_iter().collect();
            walks::trial::prints(&h.a, &h.facts, h.m.g.iter().copied().enumerate().filter(|x| x.0 != 4).map(|x| x.1).chain(h.m.stk.iter().map(|s| s.t)).filter(|t| made(t))).into_iter().filter(|t| has.contains(t)).collect::<std::collections::BTreeSet<_>>().len()
        };
        // each where it is first
        let ss: Vec<(Vec<(usize, usize)>, usize)> = ways.into_iter().map(|w| { let h = same.iter().find(|h| way(&h.st) == w).unwrap(); let n = 2 * score(h) + on.iter().any(|(_, c)| alike(&c.st, &h.st)) as usize; (w, n) }).collect();
        if std::env::var("SHOW").is_ok() { eprintln!("  LOOPS {:x} {ss:?}", v[0].m.pc); }
        same.sort_by_key(|h| std::cmp::Reverse(ss.iter().find(|x| x.0 == way(&h.st)).map_or(0, |x| x.1)));
        // with nothing to tell by (there are only loads in the registers yet), where the machine begins a loop: of the outermost the last, which MIR has come to after the machine
        if ss.iter().all(|x| x.1 == 0) && loops(&dis(&u.g.code, u.g.sym)).contains(&v[0].m.pc) { same.sort_by_key(|h| { let w = way(&h.st); (!head(h), w.len(), std::cmp::Reverse(w)) }); }
    }
    if deep > 0 { same.sort_by_key(|h| h.st.frs.iter().map(|f| m.insts[f.inst].body.as_ref().map_or(0, |b| nested(b.blocks.len(), |k| nexts(&b.blocks[k]), f.bb))).sum::<usize>().abs_diff(deep)); }
    if std::env::var("PINS").is_ok() { for h in v { eprintln!("    AT {:x} {:?} out {} made {} holds {:?} {} {} {}", h.m.pc, way(&h.st), out(h), made(h), holds(h), same.iter().any(|g| std::ptr::eq(*g, h)), h.facts.len(), h.facts.last().map_or(String::new(), |f| format!("{} = {:x}", term(&h.a, f.t), f.v))); if std::env::var("PINS").is_ok_and(|p| format!("{:?}", way(&h.st)) == p) { node(&h.a, &h.facts, &h.st, &h.m); } } }
    // a cut that refuses the state it is made of is made badly
    let own = |h: &x86::ef_walk::Hit, y: &mut x86::ef_cut::Stop| {
        let mut a = x86::tv_term::Arena { ns: h.a.ns.clone() };
        let fs = x86::ef_lent::off_lent(vstd::prelude::Ghost::assume_new(), vstd::prelude::Ghost::assume_new(), u, &mut a, h.facts.clone(), &h.m.log);
        join::known_of(y, &a, &fs, &h.m, &h.st);
        if std::env::var("SHOW").is_ok() { if let Some(e) = join::missed(y, &a, &fs, &h.m, &h.st, &vec![]) { eprintln!("  OWN {:x} refuses its own: {e}, inst {}", h.m.pc, h.st.frs[0].inst); } }
    };
    // one with the cut that is there, unless that forgets what a term of each is made of, and there are not too many yet
    // (and of many nodes the first ones: each is made into a cut to try)
    let mut apart = None;
    for h in same.iter().take(TRIES) {
        let of: Vec<_> = on.iter().filter(|(_, c)| alike(&c.st, &h.st)).collect();
        if of.is_empty() { continue; }
        let mut y = make(h)?;
        own(h, &mut y);
        let mut best: Option<(usize, usize, x86::ef_cut::Stop)> = None;
        let mut bad = None;
        for ((k, _), j) in of.iter().zip(all_of(&of, |x| join::together(x.1, &y, None))) { match j { Ok((c, _, n)) => { let n = flagged(n, flags); if best.as_ref().is_none_or(|b| n < b.0) { best = Some((n, *k, c)); } }, Err(e) => bad = Some(e) } }
        match best {
            Some((n, k, c)) if n == 0 || of.len() >= if n < join::FLAG { WAYS } else { 3 * WAYS } => return Ok((Some(k), c)),
            Some(_) => { apart.get_or_insert(y); },
            // none has this shape, as where a local has its place in the frame from the second round on
            None if of.len() < WAYS => { apart.get_or_insert(y); },
            None => return Err(bad.unwrap()),
        }
    }
    if let Some(y) = apart { return Ok((None, y)); }
    // the machine has left a comparison that it had unrolled, at one of many bytes: where MIR has left it too, all these ways are one
    let loops_of = |h: &x86::ef_walk::Hit| h.st.frs.iter().map(|f| m.insts[f.inst].body.as_ref().map_or(0, |b| nested(b.blocks.len(), |k| nexts(&b.blocks[k]), f.bb))).sum::<usize>();
    let past = clear.and_then(|d| {
        let k = same.iter().rposition(|h| loops_of(h) == d && sure(h))?;
        // since the comparison MIR may have come to the next lap: the machine's loop has its cut at the beginning of that, and from one cut to the next both sides go on, so it is just before
        let from = same[..=k].iter().rposition(|h| loops_of(h) != d).map_or(0, |j| j + 1);
        let at = (from + 1..=k).rev().find(|j| head(same[*j]) && sure(same[*j]) && sure(same[*j - 1])).map_or(k, |j| j - 1);
        Some(&same[at])
    });
    // (facts and objects only get more on a way, and the nodes are not in the order of time where it was split)
    let sooner = |h: &x86::ef_walk::Hit, g: &x86::ef_walk::Hit| h.facts.len() <= g.facts.len() && h.st.obs.len() <= g.st.obs.len();
    // MIR may have gone in without a stop, where the first test needs no answer: at the beginning of the loop it is a lap ahead then, and the node before that in the loop is the one
    // (one that was in the loop from the start has not gone in, where the machine is out of it, or where MIR was past a call of the lap: when it is at the beginning, the lap is over)
    let first = same.iter().position(|h| head(h)).map(|k| { let w = way(&same[k].st); let in_it = v.first().is_some_and(|h| way(&h.st).get(..w.len()).is_some_and(|x| inside(m, &w, x) && (gone || !straight(m, &w, x)))); &same[if on.is_empty() && clear.is_none() && !in_it { same[..k].iter().position(|h| inside(m, &w, &way(&h.st)) && sooner(h, same[k])).unwrap_or(k) } else { k }] });
    let h = past.or(first).or(same.last()).ok_or(WRITES)?;
    let mut y = make(h)?;
    own(h, &mut y);
    Ok((None, y))
}
/// How much a join has forgotten: flags count when the function has been lost without them.
fn flagged(n: usize, flags: &mut Early) -> usize {
    if n < join::FLAG || *flags == Early::Taken { return n; }
    *flags = Early::Open;
    n % join::FLAG
}
/// Whether a function's cuts are made at the first of two loops of MIR that one stop of the machine may stand for: not yet asked, to be tried when the function is lost, done. The same of cuts of their own for the ways that a flag of MIR tells apart.
#[derive(Clone, Copy, PartialEq)]
enum Early { No, Open, Taken }
/// Why no cut was made: at no node there have both written the same.
const WRITES: &str = "a pin: the writes differ";

fn us_has(u: &x86::ef_act::Fun, pc: u64) -> bool { u.g.stops.contains(&pc) }

/// How many ways to one call are told apart.
/// How often a call may be refused by the join that it is in.
const REFUSED: usize = 3;
const WAYS: usize = 4;

struct In { m: ctmir::mir::MirCrate, img: Image, ss: Vec<Sym>, nm: BTreeMap<String, u64> }

fn load() -> Option<In> {
    let (Ok(x), Ok(d)) = (std::env::var("X86_STATIC"), std::env::var("TV_STATIC")) else { eprintln!("skipped: X86_STATIC or TV_STATIC is not set"); return None };
    let m = ctmir::schema::decode(ctmir::json::parse(&std::fs::read(format!("{d}/mir/mir-os_static-bin.json")).unwrap()).expect("parse")).expect("decode");
    let ss = syms(&m, &std::fs::read_to_string(format!("{d}/mir/image.txt")).unwrap());
    let out = std::process::Command::new("nm").arg(&x).output().expect("nm");
    let nm = String::from_utf8(out.stdout).unwrap().lines().filter_map(|l| { let mut f = l.split_whitespace(); let v = u64::from_str_radix(f.next()?, 16).ok()?; Some((f.nth(1)?.to_string(), v)) }).collect();
    Some(In { nm, img: x86::elf::read_elf(&std::fs::read(x).unwrap()).expect("read_elf"), m, ss })
}

/// The functions of the file that have a MIR: address, size and instance.
fn placed(ss: &[Sym]) -> Vec<(u64, u64, usize)> { ss.iter().filter_map(|s| Some((s.at, s.size, s.inst?))).collect() }

/// What the walk is asked for: the dump's tables, the constants of the file, its functions.
struct Ready<'a> { z: ctmir::sem_eff_xt::Cx<'a>, r: Tables, ds: Vec<u64> }

fn ready<'a>(m: &'a ctmir::mir::MirCrate, img: &Image, ss: &[Sym]) -> Ready<'a> {
    let tb = ctmir::eval_tab::tabs(m).expect("tabs");
    let rd = x86::ef_means::readable(m, &tb, &ctmir::sem_eff_search::largest(m, &tb).unwrap()).expect("readable");
    let k = known::constants(m, img, &placed(ss));
    let globs = (0..m.allocs.len()).map(|j| 0x200_0000_0000_0000 + ((j as u64) << 20) + k.copy.iter().find(|c| c.0 == j).map_or(0, |c| c.1 % 4096)).collect();
    let z = ctmir::sem_eff_xt::x_cx(m, ctmir::sem_eff_xm::XEnv { globs, base: 0, lim: 0, script: vec![], strict: false, num: true }).expect("tables");
    assert!(ctmir::sem_eff_idem::x_fit(&z));
    Ready { z, r: Tables { rd, k, spots: vec![] }, ds: dies(img, ss) }
}

fn log() -> Lg { Lg { left: 0, why: vec![], keep: true, at: None, ask: false, soft: false, hits: vec![], pins: vec![], gave: vec![] } }

/// Runs `f` on a thread with a deep stack.
/// What `f` makes of each of `v`, by all processors where there is more than one.
fn all_of<T: Sync, R: Send>(v: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    if v.len() < 2 { return v.iter().map(f).collect(); }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || { let mut out = vec![]; loop { let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if k >= v.len() { return out; } out.push((k, f(&v[k]))); } };
    let mut r: Vec<(usize, R)> = std::thread::scope(|s| { let hs: Vec<_> = (0..4).map(|_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, &work).unwrap()).collect(); hs.into_iter().flat_map(|h| h.join().unwrap()).collect() });
    r.sort_by_key(|x| x.0);
    r.into_iter().map(|x| x.1).collect()
}
fn deep<T: Send>(f: impl FnOnce() -> T + Send) -> T { std::thread::scope(|s| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, f).unwrap().join().unwrap()) }

fn show(why: BTreeMap<String, Vec<String>>, n: usize) {
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|x| std::cmp::Reverse(x.1.len()));
    for (w, v) in &why { eprintln!("  {} {w}: {:#?}", v.len(), &v[..v.len().min(n)]); }
}

/// Functions that call none and have no loop: which the walk takes, and where it refuses.
#[test]
fn functions_without_calls() {
    let Some(In { m, img, ss, nm }) = load() else { return };
    deep(|| {
        let (re, rts) = runtime(&img, &ss, &nm);
        let Ready { mut z, r, ds } = ready(&m, &img, &ss);
        let (mut ok, mut why, mut n) = (0, BTreeMap::<String, Vec<String>>::new(), 0);
        let only = std::env::var("ONLY").ok();
        for s in &ss {
            if only.as_ref().is_some_and(|o| !s.name.contains(o.as_str())) { continue; }
            use x86::isa::{Instr, Target};
            let far = |t: u64| t < s.at || t >= s.at + s.size;
            if dis(&bytes(&img, s.at, s.size), s.at).iter().any(|(p, i)| match i {
                Instr::Call { t: Target::Direct(t) } | Instr::Jmp { t: Target::Direct(t) } => (far(*t) || t <= p) && !ds.contains(t),
                Instr::Call { .. } | Instr::Jmp { .. } => true,
                Instr::Jcc { t, .. } => far(*t) || t <= p,
                _ => false,
            }) { continue; }
            n += 1;
            let (mut u, cut) = match row(&z, &img, s, 0) { Ok(x) => x, Err(e) => { why.entry(e.into()).or_default().push(s.name.clone()); continue } };
            u.g.stops = ds.clone();
            let (us, none) = (vec![u], vec![]);
            let t = match table(z, &r, &img, &us, &none, vec![cut], vec![], vec![], re, rts.clone(), ds.clone(), true, None, &vec![], 10_000) { Ok(t) => t, Err(e) => panic!("{}: {}", s.name, bad(e)) };
            let mut lg = log();
            if walk_all(&t, 5_000, 20_000, &mut lg) { ok += 1; } else {
                let w = last(&lg).map_or("no reason".into(), |w| format!("{} at block {} of {}", sort(w.sort), w.bb, w.inst));
                if let (true, Some(w)) = (std::env::var("SHOW").is_ok(), last(&lg)) {
                    let k = &z_body(&m, w.inst).blocks[w.bb];
                    eprintln!("{} {:x} {}: {} {}", s.name, w.pc, sort(w.sort), String::from_utf8_lossy(&m.insts[w.inst].name), w.bb);
                    for x in &k.statements { eprintln!("    {:?}", x.kind); }
                    eprintln!("    {:?}", k.terminator.kind);
                }
                if only.is_some() { eprintln!("{} {:?}", s.name, lg.why.iter().map(|w| format!("{:x} {} {} {}", w.pc, w.inst, w.bb, sort(w.sort))).collect::<Vec<_>>()); }
                why.entry(w.split(" at").next().unwrap().into()).or_default().push(format!("{w}, {}", s.name));
            }
            z = t.c;
        }
        eprintln!("{ok} of {n}");
        show(why, 40);
    });
}

/// A place of the relation: a cut, or the state after the return to a site.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum At { Cut(usize), Ret(usize) }

/// All functions in one table (`ALL`): from the entries the walk finds the calls, a site is made for each, and it goes on after the returns.
#[test]
fn all_functions() { deep(all) }

fn all() {
    if std::env::var("ALL").is_err() { return; }
    let Some(In { m, img, ss, nm }) = load() else { return };
    let (re, rts) = runtime(&img, &ss, &nm);
    let t0 = std::time::Instant::now();
    let Ready { mut z, mut r, ds } = ready(&m, &img, &ss);
    let mut why = BTreeMap::<String, Vec<String>>::new();
    let (mut us, mut cuts, mut at) = (vec![], vec![], vec![]);
    for (k, s) in ss.iter().enumerate() {
        if ds.contains(&s.at) { continue; }
        match row(&z, &img, s, us.len()) { Ok((u, c)) => { us.push(u); cuts.push(c); at.push(k); } Err(e) => why.entry(e.into()).or_default().push(s.name.clone()) }
    }
    let ts: Vec<Vec<u64>> = at.iter().map(|&k| targets(&img, &ss[k])).collect();
    for (u, t) in us.iter_mut().zip(&ts) { u.g.stops = ds.clone(); u.g.stops.extend(rts.iter().map(|r| r.1)); u.g.stops.extend(t.iter().filter(|t| at.iter().any(|&k| ss[k].at == **t))); }
    let calls: Vec<Vec<usize>> = ts.iter().map(|t| t.iter().filter_map(|t| at.iter().position(|&k| ss[k].at == *t)).collect()).collect();
    needs(&mut us, &calls);
    stills(&img, &ss, &mut us, &at, &calls, &ts, &ds, &rts);
    if std::env::var("SHOW").is_ok() { eprintln!("{} still", us.iter().filter(|u| u.still).count()); }
    let calls_of = calls;
    let (n, mut sites, mut todo, mut lost) = (us.len(), vec![], (0..us.len()).map(At::Cut).collect::<Vec<At>>(), vec![false; us.len()]);
    // `ROOT`: the functions of that name alone, and what they call
    if let Ok(root) = std::env::var("ROOT") {
        let mut in_: Vec<bool> = at.iter().map(|&k| ss[k].name.contains(&root)).collect();
        while let Some(j) = (0..n).filter(|&f| in_[f]).flat_map(|f| calls_of[f].iter().copied()).find(|&j| !in_[j]) { in_[j] = true; }
        for f in 0..n { lost[f] = !in_[f]; }
        todo.retain(|c| matches!(c, At::Cut(f) if in_[*f]));
    }
    // `COLD`: the run up to where the allocator is set up, which is a table of its own (`ef_turn`). `idle`: a site whose return the table does not go on from
    let cold = std::env::var("COLD").is_ok();
    let named = |f: usize, w: &str| ss[at[f]].name.contains(w);
    let idle = |sites: &[x86::ef_act::Site], k: usize| cold && named(sites[k].f, "5start4main") && named(sites[k].to, "5alloc4init");
    if cold {
        let mut in_: Vec<bool> = (0..n).map(|f| named(f, "5alloc4init")).collect();
        while let Some(j) = (0..n).filter(|&f| in_[f]).flat_map(|f| calls_of[f].iter().copied()).find(|&j| !in_[j]) { in_[j] = true; }
        for f in 0..n { in_[f] |= ss[at[f]].name == "rt_start" || named(f, "5start4main"); lost[f] = !in_[f]; }
        eprintln!("COLD {:?}", (0..n).filter(|&f| in_[f]).map(|f| &ss[at[f]].name).collect::<Vec<_>>());
        todo.retain(|c| matches!(c, At::Cut(f) if in_[*f]));
    }
    // functions with a cut or a site that changed since all of the function was looked at
    let mut stale = std::collections::BTreeSet::<usize>::new();
    let mut held = false;
    // what each function gives has been looked at so often; those whose callers have not been told; and whether this round looks at some of them for it
    let (mut told, mut owed, mut asking) = (vec![0; n], std::collections::BTreeSet::<usize>::new(), false);
    // those that are not walked at all
    let none = lost.clone();
    walks::join::ASKED.get_or_init(|| at.iter().map(|k| {
        use x86::isa::{Alu, Instr, Opnd};
        let is = dis(&bytes(&img, ss[*k].at, ss[*k].size), ss[*k].at);
        // (of a loop that is left where the counter is the number, the number is still among what it may be)
        let v: std::collections::BTreeSet<u64> = is.iter().enumerate().filter_map(|(i, x)| match x.1 { Instr::Alu { op: Alu::Cmp, src: Opnd::Imm(c), .. } if 2 < c && c < 0x1_0000 => Some((c as u64, matches!(is.get(i + 1), Some((_, Instr::Jcc { c: x86::isa::Cond::E | x86::isa::Cond::Ne, .. }))))), _ => None })
            .flat_map(|(c, eq)| std::iter::once(c).chain(eq.then_some(c + 1))).collect();
        v.into_iter().collect()
    }).collect());
    // and those that a branch back is made by: the bound of a loop's counter
    walks::join::BOUNDS.get_or_init(|| at.iter().map(|k| {
        use x86::isa::{Alu, Instr, Opnd};
        let is = dis(&bytes(&img, ss[*k].at, ss[*k].size), ss[*k].at);
        let v: std::collections::BTreeSet<u64> = is.windows(2).filter_map(|w| match (&w[0].1, &w[1].1) { (Instr::Alu { op: Alu::Cmp, src: Opnd::Imm(c), .. }, Instr::Jcc { t, .. }) if 2 < *c && *c < 0x1_0000 && *t < w[1].0 => Some(*c as u64), _ => None }).collect();
        v.into_iter().collect()
    }).collect());
    let mut nodes: Vec<u64> = at.iter().map(|k| NODES[loops(&dis(&bytes(&img, ss[*k].at, ss[*k].size), ss[*k].at)).is_empty() as usize]).collect();
    let mut leafs: Vec<x86::ef_led::Lc> = vec![];
    let mut hauls: Vec<x86::ef_haul_x::Hc> = vec![];
    let mut unfit = BTreeMap::<usize, usize>::new();
    let mut missed = BTreeMap::<usize, String>::new();
    let mut renewed = std::collections::BTreeSet::<usize>::new();
    let mut round = 0;
    // how often in a row a join has taken one place from a cut
    let mut thin = BTreeMap::<(usize, u64, Vec<(usize, usize)>), usize>::new();
    let (mut tries, mut again_of) = (vec![0; us.len()], vec![0; us.len()]);
    // the time that a function has taken, of the walk and of its cuts; past `most` it is given up. A function asked for by name has all there is
    let (mut spent, most) = (vec![std::time::Duration::ZERO; us.len()], std::time::Duration::from_secs(if std::env::var("ROOT").is_ok() { 600 } else { 100 }));
    // the entries by rustc's convention, and what of the arguments fits all calls seen
    if !cold {
        let lives = walks::live::Lives::new(z.m);
        for f in 0..n.min(cuts.len()) {
            let s = &ss[at[f]];
            if let Some(c) = args::closed(&cuts[f], |l| lives.asks(us[f].inst, l), walks::regs::asks(&dis(&bytes(&img, s.at, s.size), s.at))) {
                if std::env::var("SHOW").is_ok() { eprintln!("CLOSED {}", s.name); }
                cuts[f] = c;
            }
        }
    }
    let (home, mut fit) = (args::copies(&cuts), vec![None::<args::Fits>; n]);
    // an entry that says nothing of an argument is an attempt: if the function is lost from it, the calls that asked for it are at fault, and it is not tried again
    let (mut forgot, mut dead) = (vec![0; n], vec![false; n]);
    // lost because a routine is given another thing than MIR says, as where a constant that every call passes is in the function itself
    let mut poor = vec![false; n];
    // how often a call of a routine with something else has been passed over
    let mut astray = vec![0; n];
    // loop heads of the machine that MIR has no place for: LLVM's loop for one large assignment or swap. Its count is a constant, so the walk goes through it lap by lap
    let mut through = vec![Vec::<u64>::new(); n];
    let mut early = vec![Early::No; n];
    let mut flags = vec![Early::No; n];
    let (mut firm, mut seen) = (vec![false; n], vec![Vec::<(usize, args::Fits)>::new(); n]);
    // the entries whose ranges were in the way
    let mut flat = vec![false; n];
    let (lives, dim) = (walks::live::Lives::new(z.m), std::env::var("FULL").is_err());
    let pin_at = |t: &x86::ef_led::Wk, i: At, f: usize, pc: u64, v: &[x86::ef_walk::Hit], early: &mut Early, flags: &mut Early| {
        let s = &ss[at[f]];
        let is = dis(&bytes(&img, s.at, s.size), s.at);
        let on: Vec<(usize, &x86::ef_cut::Stop)> = (n..t.t.cuts.len()).filter(|k| t.t.cuts[*k].f == f && t.t.cuts[*k].m.pc == pc && !t.t.leafs.iter().any(|l| l.to == *k) && !t.t.hauls.iter().any(|l| l.to == *k)).map(|k| (k, &t.t.cuts[k])).collect();
        let rounds = loops(&is).contains(&pc);
        let to: Vec<usize> = calls_of[f].iter().filter(|&&k| !rounds || t.t.funs[k].never).map(|&k| t.t.funs[k].inst).collect();
        pin(&m, &t.t.funs[f], v, &on, &to, &calls_of[f].iter().map(|&k| t.t.funs[k].inst).collect::<Vec<_>>(), &walks::regs::dead(&is, pc), if rounds { nested_at(&is, pc) } else { 0 }, nested_at(&is, pc) == 0, clear_at(&is, pc), match i { At::Ret(k) => t.t.rets[k].as_ref().map(|r| &r.r.st), At::Cut(_) => None }, early, flags)
    };
    loop {
        round += 1;
        let t = match table(z, &r, &img, &us, &sites, cuts, leafs, hauls, re, rts.clone(), ds.clone(), !cold, None, &vec![], 10_000) { Ok(t) => t, Err(e) => panic!("{}", bad(e)) };
        let t1 = std::time::Instant::now();
        let next = std::sync::atomic::AtomicUsize::new(0);
        // the functions that took longest so far first, so that none of them is waited for alone at the end of the round
        todo.sort_by_key(|i| std::cmp::Reverse(spent[match *i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.sites[k].f }]));
        // what each function gives, where all of the table is looked at
        let gave = std::sync::Mutex::new(Vec::<(usize, Vec<Vec<(u64, u64)>>)>::new());
        let work = || deep(|| {
            let mut out = vec![];
            loop {
                let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(&i) = todo.get(k) else { return out };
                let c = match i { At::Cut(i) => &t.t.cuts[i], At::Ret(k) => &t.t.rets[k].as_ref().unwrap().r };
                let most = std::env::var("NODES").ok().and_then(|n| n.parse().ok()).unwrap_or(nodes[c.f]);
                let mut lg = Lg { left: most, ask: true, ..log() };
                let t1 = std::time::Instant::now();
                if std::env::var("STARTS").is_ok() { eprintln!("start {k} {}", ss[at[c.f]].name); }
                if std::env::var("CUT").is_ok_and(|d| u64::from_str_radix(&d, 16).is_ok_and(|d| d == c.m.pc)) { eprintln!("CUT {k} of {}", ss[at[c.f]].name); node(&c.a, &c.facts, &c.st, &c.m); for e in &c.cans { eprintln!("  can [{}]{} h{} {}", term(&c.a, e.t), e.n, e.h, e.w.map_or(String::new(), |o| format!("is {} {}", o.n, term(&c.a, o.t)))); } }
                let ok = x86::ef_table::walk_one(&t, c, 5_000, &mut lg);
                if let (true, Some((a, fs, st, m))) = (std::env::var("STARTS").is_ok(), lg.at.as_ref()) { eprintln!("end {k} arena {} facts {} log {} frames {} locals {} objects {} chunks {} mlog {} slots {}; hits {} pins {} why {}", a.ns.len(), fs.len(), st.log.len(), st.frs.len(), st.frs.iter().map(|f| f.locs.len()).sum::<usize>(), st.obs.len(), st.obs.iter().map(|o| o.cs.len()).sum::<usize>(), m.log.len(), m.stk.len(), lg.hits.len(), lg.pins.len(), lg.why.len()); }
                if std::env::var("TIME").is_ok() || t1.elapsed().as_secs() > 1 { eprintln!("slow: {:?} {} nodes, {}", t1.elapsed(), most - lg.left, ss[at[c.f]].name); }
                let took = t1.elapsed();
                if ok && (held || asking) { gave.lock().unwrap().push((c.f, std::mem::take(&mut lg.gave))); }
                if !ok { for h in lg.hits.iter_mut().chain(&mut lg.pins) { walks::slim::slim(h); } out.push((i, lg, took)); }
            }
        });
        let mut bads: Vec<(At, Lg, std::time::Duration)> = std::thread::scope(|s| { let hs: Vec<_> = (0..4).map(|_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, &work).unwrap()).collect(); hs.into_iter().flat_map(|h| h.join().unwrap()).collect() });
        bads.sort_by_key(|b| b.0);
        let walked = t1.elapsed();
        let mut new: Vec<x86::ef_act::Site> = vec![];
        let (mut again, mut drops) = (vec![], Vec::<(usize, Vec<usize>)>::new());
        // the locals that got a place: the function is walked again from its entry
        let (mut moved, mut fresh) = (Vec::<(x86::ef_state::Spot, u64)>::new(), std::collections::BTreeSet::new());
        let mut calls: Vec<(x86::ef_led::Lc, x86::ef_cut::Stop)> = vec![];
        let (mut copies, mut copied) = (Vec::<(x86::ef_haul_x::Hc, x86::ef_cut::Stop)>::new(), Vec::<(usize, (x86::ef_haul_x::Hc, x86::ef_cut::Stop))>::new());
        // cuts in a function's own code, new or in place of one that there is; and places for them
        let mut raw: Vec<(usize, u64)> = vec![];
        let (mut pinned, mut stop) = (Vec::<(Option<usize>, x86::ef_cut::Stop)>::new(), Vec::<(usize, u64)>::new());
        let mut merged: Vec<(usize, &x86::ef_led::Lc, (x86::ef_led::Lc, x86::ef_cut::Stop))> = vec![];
        let mut joined: Vec<(usize, x86::ef_act::Site)> = vec![];
        let mut refit = std::collections::BTreeSet::new();
        // functions whose limit of nodes has been raised in this round: once, however many of their cuts ran out
        let mut wider = std::collections::BTreeSet::new();
        // each call that the walk met by itself
        let bads = bads.into_iter().flat_map(|(i, mut lg, took)| {
            let mut hs: Vec<_> = lg.hits.drain(..).collect();
            // MIR before it reads what the machine may just have written elsewhere: after a cut there both sides know what is read, and MIR that is past it holds words of which nothing is
            // known. Of the nodes at the last stop those come last that hold fewest (a local that is not read again will be such a word too, so before that is said)
            // the nodes ran out behind a place where many ways of the machine meet, as those out of a comparison that is unrolled: a cut there, where MIR is in no loop further in
            if lg.left == 0 {
                let f = match i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.rets[k].as_ref().unwrap().r.f };
                if let Some(s) = at.get(f).map(|k| &ss[*k]) {
                    let is = dis(&bytes(&img, s.at, s.size), s.at);
                    let deep = |h: &x86::ef_walk::Hit| h.st.frs.iter().map(|f| m.insts[f.inst].body.as_ref().map_or(0, |b| nested(b.blocks.len(), |k| nexts(&b.blocks[k]), f.bb))).sum::<usize>();
                    let pcs: std::collections::BTreeSet<u64> = lg.pins.iter().map(|h| h.m.pc).collect();
                    let to = pcs.into_iter().find(|pc| crowded(&is, *pc) && !t.t.cuts.iter().any(|c| c.f == f && c.m.pc == *pc) && lg.pins.iter().any(|h| h.m.pc == *pc && deep(h) == nested_at(&is, *pc)));
                    if let Some(pc) = to { lg.pins.retain(|h| h.m.pc == pc); }
                }
            }
            if let Some(pc) = lg.pins.last().map(|h| h.m.pc) {
                let (mut v, w): (Vec<_>, Vec<_>) = lg.pins.drain(..).partition(|h| h.m.pc == pc);
                v.sort_by_key(|h| std::cmp::Reverse(h.st.obs.iter().flat_map(|o| &o.cs).filter(|c| matches!(c.k, x86::ef_val::CK::Any)).count()));
                lg.pins = w;
                lg.pins.extend(v);
            }
            for h in hs.iter_mut().chain(&mut lg.pins) { walks::by_name(h); }
            if dim { for h in hs.iter_mut().chain(&mut lg.pins) { lives.dim(&mut h.st); } }
            // MIR may be at another call of the routine than the machine, by a guess: a cut before it is tried first
            let f = match i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.rets[k].as_ref().unwrap().r.f };
            if !lg.pins.is_empty() && astray[f] < 8 {
                let off = |h: &x86::ef_walk::Hit| h.leaf.is_some() && leaf_call(h, &t.t.funs[f], &rts).is_ok_and(|(l, _)| !join::given(&l, h));
                if hs.iter().any(off) { astray[f] += 1; hs.retain(|h| !off(h)); }
            }
            if hs.is_empty() { vec![(i, None, lg, took)] } else { hs.into_iter().map(|h| (i, Some(h), log(), took)).collect() }
        }).collect::<Vec<_>>();
        // the cuts at places, which are most of the work between two walks, by all processors: the first that is asked for of each place. What has changed by the time it is wanted is done again
        let ready = {
            let mut had = std::collections::BTreeSet::new();
            let ks: Vec<usize> = bads.iter().enumerate().filter(|(_, (i, hit, lg, _))| {
                let f = match *i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.sites[k].f };
                let s = &ss[at[f]];
                hit.is_none() && !lost[f] && spent[f] <= most && lg.pins.last().is_some_and(|h| h.m.pc >= s.at && h.m.pc - s.at < s.size && had.insert((f, h.m.pc)))
            }).map(|x| x.0).collect();
            let next = std::sync::atomic::AtomicUsize::new(0);
            let work = || { let mut out = vec![]; loop {
                let Some(&k) = ks.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) else { return out };
                let (i, _, lg, _) = &bads[k];
                let f = match *i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.sites[k].f };
                let (t1, pc, (mut e, mut g)) = (std::time::Instant::now(), lg.pins.last().unwrap().m.pc, (early[f], flags[f]));
                let r = pin_at(&t, *i, f, pc, &lg.pins[lg.pins.iter().position(|h| h.m.pc == pc).unwrap()..], &mut e, &mut g);
                let d = t1.elapsed();
                if d.as_secs() >= 1 { eprintln!("slow pin: {d:?} at {pc:x} of {}", ss[at[f]].name); }
                out.push((k, ((early[f], flags[f]), (e, g), r, d)));
            } };
            std::thread::scope(|s| { let hs: Vec<_> = (0..4).map(|_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, &work).unwrap()).collect(); hs.into_iter().flat_map(|h| h.join().unwrap()).collect::<BTreeMap<_, _>>() })
        };
        let mut ready = ready;
        let (mut t2, mut prev, mut on) = (std::time::Instant::now(), None, None::<(At, usize)>);
        for (nth, (i, mut hit, mut lg, took)) in bads.into_iter().enumerate() {
            if t2.elapsed().as_secs() >= 1 { eprintln!("slow step: {:?} for {prev:?}", t2.elapsed()); }
            if let Some((_, f)) = on { spent[f] += t2.elapsed(); }
            (t2, prev) = (std::time::Instant::now(), Some((ss[at[match i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.sites[k].f }]].name.clone(), hit.as_ref().map(|h: &x86::ef_walk::Hit| (format!("{:x}", h.m.pc), h.leaf.is_some())))));
            let f = match i { At::Cut(i) => t.t.cuts[i].f, At::Ret(k) => t.t.sites[k].f };
            if on.is_none_or(|o| o.0 != i) { spent[f] += took; }
            on = Some((i, f));
            if lost[f] { continue; }
            if spent[f] > most { lost[f] = true; why.entry("takes too long".into()).or_default().push(ss[at[f]].name.clone()); continue; }
            let s = &ss[at[f]];
            if let Some(h) = hit.as_ref().filter(|h| h.leaf.is_some()) {
                let first = |l: &x86::ef_led::Lc, n: usize| if std::env::var("MERGE").is_ok_and(|d| s.name.contains(&d)) {
                    eprintln!("FIRST {:x} leaf {n}, round {round}, from {}", l.y.c1.m.pc, match i { At::Cut(i) => format!("cut {i} at {:x}, after leaf {:?}", t.t.cuts[i].m.pc, t.t.leafs.iter().position(|l| l.to == i)), At::Ret(k) => format!("site {k}") });
                    node(&h.a, &h.facts, &h.st, &h.m);
                    eprintln!("AS"); let c = &l.c0; node(&c.a, &c.facts, &c.st, &c.m);
                };
                let bad = match leaf_call(h, &t.t.funs[f], &rts) {
                    Err(e) => e,
                    Ok((l, _)) if !join::given(&l, h) => { poor[f] = true; "a routine's arguments" }
                    Ok((l, _)) if calls.iter().any(|y| y.0.c0.f == f && (y.0.y.c1.m.pc, y.0.c0.m.pc) == (l.y.c1.m.pc, l.c0.m.pc)) => { again.push(i); continue }
                    Ok((l, lc)) if t.t.leafs.iter().filter(|y| y.c0.f == f && (y.y.c1.m.pc, y.c0.m.pc) == (l.y.c1.m.pc, l.c0.m.pc) && alike(&y.c0.st, &l.c0.st)).count() >= WAYS => {
                        // one call instead of several, on what they have in common
                        let mine: Vec<usize> = (0..t.t.leafs.len()).filter(|&k| { let y = &t.t.leafs[k]; y.c0.f == f && (y.y.c1.m.pc, y.c0.m.pc) == (l.y.c1.m.pc, l.c0.m.pc) && alike(&y.c0.st, &l.c0.st) && !merged.iter().any(|(j, _, _)| *j == k) }).collect();
                        if mine.is_empty() { again.push(i); continue }
                        if matches!(l.r, Rou::Exit | Rou::Sys { .. }) && std::env::var("SHOW").is_ok() { for &k in &mine { let y = &t.t.leafs[k]; eprintln!("  SYS {:x} {}: {}", h.m.pc, s.name, join::missed_leaf(&t.c, t.t.funs, y, &t.t.cuts[y.to], h)); } }
                        // with the one that has most in common with it
                        let with = |k: usize| { let y = &t.t.leafs[k]; (k, if l.r != y.r { Err("too many calls of a leaf") } else { join::together(&y.c0, &l.c0, Some([&y.y.d1, &l.y.d1])).map(|(c, d, n)| (c, d.unwrap(), flagged(n, &mut flags[f].clone()))) }) };
                        let rs: Vec<_> = std::thread::scope(|w| { let hs: Vec<_> = mine.iter().map(|&k| { let with = &with; w.spawn(move || deep(|| with(k))) }).collect(); hs.into_iter().map(|h| h.join().unwrap()).collect() });
                        let (k, r) = rs.into_iter().min_by_key(|(_, r)| r.as_ref().map_or((1, 0, 0, 0), |(c, _, n)| (0, *n, c.nv, usize::MAX - c.facts.len()))).unwrap();
                        let ways = t.t.leafs.iter().filter(|y| y.c0.f == f && (y.y.c1.m.pc, y.c0.m.pc) == (l.y.c1.m.pc, l.c0.m.pc) && alike(&y.c0.st, &l.c0.st)).count();
                        if ways < 3 * WAYS && r.as_ref().is_ok_and(|r| r.2 >= 1000) && [&l.c0, &l.y.c1, &lc].iter().all(|c| x86::ef_table::stop_x(t.t.funs, c)) { first(&l, t.t.leafs.len() + calls.len()); calls.push((l, lc)); again.push(i); continue }
                        let y = &t.t.leafs[k];
                        let r = r.and_then(|(c0, d, _)| after_leaf(l.r, l.k, l.y.c1.m.pc == x86::ef_seg::OUT, c0, d, Some(t.t.cuts[y.to].st.frs.last().unwrap().bb)));
                        match r {
                            Ok((n, c)) if [&n.c0, &n.y.c1, &c].iter().all(|c| x86::ef_table::stop_x(t.t.funs, c)) => {
                                if std::env::var("MERGE").is_ok_and(|d| s.name.contains(&d)) {
                                    let ms: Vec<String> = t.t.leafs.iter().filter(|y| y.c0.f == f && (y.y.c1.m.pc, y.c0.m.pc) == (l.y.c1.m.pc, l.c0.m.pc)).map(|y| join::missed_leaf(&t.c, t.t.funs, y, &t.t.cuts[y.to], h)).collect();
                                    eprintln!("MERGE {:x} into leaf {k} {ms:?}", l.y.c1.m.pc);
                                    eprintln!("MERGED {:x} into leaf {k}, itself: {}; joined: {}", l.y.c1.m.pc, join::missed_leaf(&t.c, t.t.funs, &l, &c, h), join::missed_leaf(&t.c, t.t.funs, &n, &c, h));
                                    eprintln!("HIT {} {:x} -> {:x}, round {round} from {}", s.name, l.c0.m.pc, l.y.c1.m.pc, match i { At::Cut(i) => format!("cut {i} at {:x}, after leaf {:?}", t.t.cuts[i].m.pc, t.t.leafs.iter().position(|l| l.to == i)), At::Ret(k) => format!("site {k}") }); node(&h.a, &h.facts, &h.st, &h.m);
                                    for (w, c) in [("OLD", &y.c0), ("NEW", &l.c0), ("JOIN", &n.c0)] { eprintln!("{w} {} {:x} -> {:x}, round {round}", s.name, l.c0.m.pc, l.y.c1.m.pc); node(&c.a, &c.facts, &c.st, &c.m); }
                                }
                                // a call that what was made of it does not take: more ways do not help
                                let e = join::missed_leaf(&t.c, t.t.funs, &n, &c, h);
                                if e.starts_with("the writes: ") {
                                    let ps: Vec<_> = walks::spilled(h).into_iter().filter(|(p, n)| *n <= p.pos && p.pos <= t.t.funs[f].g.stk && !t.rd.spots.iter().chain(moved.iter().map(|(x, _)| x)).any(|q| (q.root, q.up, q.inst, q.loc) == (p.root, p.up, p.inst, p.loc))).collect();
                                    if !ps.is_empty() {
                                        if std::env::var("SHOW").is_ok() { eprintln!("SPILLED {} {:?}", s.name, ps.iter().map(|(p, n)| (p.up, p.inst, p.loc, p.pos, *n)).collect::<Vec<_>>()); }
                                        moved.extend(ps); fresh.insert(f); continue;
                                    }
                                }
                                if e.starts_with("the writes: ") || e.starts_with("the cut before it") {
                                    let e = if e.starts_with("the writes") { "a leaf's writes" } else { "a leaf's own cut" };
                                    let w = unfit.entry(k).or_insert(0);
                                    *w += 1;
                                    if *w >= REFUSED { lost[f] = true; why.entry(e.into()).or_default().push(format!("{:x} {}", h.m.pc, s.name)); continue; }
                                }
                                merged.push((k, y, (n, c))); again.push(i); continue
                            }
                            Ok(_) => "a leaf's cut that is none",
                            Err(e) => e,
                        }
                    }
                    Ok((l, c)) if ![&l.c0, &l.y.c1, &c].iter().all(|c| x86::ef_table::stop_x(t.t.funs, c)) => "a leaf's cut that is none",
                    Ok(x) => {
                        first(&x.0, t.t.leafs.len() + calls.len());
                        calls.push(x); again.push(i); continue
                    }
                };
                lost[f] = true;
                why.entry(bad.into()).or_default().push(format!("{:x} {}", h.m.pc, s.name));
                continue;
            }
            if let Some(h) = hit.as_ref().filter(|h| h.haul) {
                let like = |y: &x86::ef_haul_x::Hc, l: &x86::ef_haul_x::Hc| y.c0.f == f && (y.c1.m.pc, y.c0.m.pc) == (l.c1.m.pc, l.c0.m.pc) && alike(&y.c0.st, &l.c0.st);
                let sound = |x: &(x86::ef_haul_x::Hc, x86::ef_cut::Stop)| [&x.0.c0, &x.0.c1, &x.1].iter().all(|c| x86::ef_table::stop_x(t.t.funs, c));
                let bad = match haul_call(&t, h, &t.t.funs[f]) {
                    Err(e) => e,
                    Ok((l, _)) if copies.iter().any(|y| like(&y.0, &l)) => { again.push(i); continue }
                    Ok(x) if !sound(&x) => "a copy's cut that is none",
                    Ok((l, _)) if t.t.hauls.iter().filter(|y| like(y, &l)).count() >= WAYS => {
                        let Some(k) = (0..t.t.hauls.len()).find(|k| like(&t.t.hauls[*k], &l) && !copied.iter().any(|x| x.0 == *k)) else { again.push(i); continue };
                        match join::together(&t.t.hauls[k].c0, &l.c0, None).and_then(|(c, _, _)| after_haul(&t, l.k, l.c1.m.pc == x86::ef_seg::OUT, c)) {
                            Ok(x) if sound(&x) => { copied.push((k, x)); again.push(i); continue }
                            Ok(_) => "a copy's cut that is none",
                            Err(e) => e,
                        }
                    }
                    Ok(mut x) => {
                        if std::env::var("SHOW").is_ok() { eprintln!("COPY {} {:x}: {}", s.name, x.0.c1.m.pc, { x.0.to = 0; join::missed_haul(&t, &x.0, &x.1, h) }); }
                        copies.push(x); again.push(i); continue
                    }
                };
                lost[f] = true;
                why.entry(format!("copy: {bad}")).or_default().push(format!("{:x} {}", h.m.pc, s.name));
                continue;
            }
            if let Some(h) = hit.take() {
                // the arguments are not where the callee's cut has them
                let first = fit[h.to].is_none() && !firm[h.to];
                let right = refit.contains(&h.to) || args::right(&h, &t.t.cuts[h.to]);
                if !right || first && !refit.contains(&h.to) {
                    if let Some(v) = args::fits(&t.c, &h, &t.t.funs[h.f], t.t.funs[h.to].g.stk, &home[h.to]).filter(|v| !right || v.ranged()) {
                        if firm[h.to] {
                            // a range that this call does not keep goes, once for each argument
                            let e = fit[h.to].as_mut().unwrap();
                            if !v.has(e) && v.has(&e.wide()) {
                                e.widen(&v);
                                if std::env::var("SHOW").is_ok() { eprintln!("WIDE {} {e:?}", ss[at[h.to]].name); }
                                refit.insert(h.to);
                                again.push(i);
                                continue;
                            }
                            if !v.has(fit[h.to].as_ref().unwrap()) { if std::env::var("DUMP").is_ok_and(|d| s.name.contains(&d)) { eprintln!("ELSEWHERE {}: {v:?}", ss[at[h.to]].name); node(&h.a, &h.facts, &h.st, &h.m); } lost[f] = true; why.entry("an argument elsewhere".into()).or_default().push(format!("{:x} {}", h.m.pc, s.name)); continue; }
                        } else {
                            // a call that leaves nothing of what fitted the others
                            if fit[h.to].is_some() && v.clone().and(fit[h.to].as_ref()).loose() > fit[h.to].as_ref().unwrap().loose() && std::env::var("DUMP").is_ok_and(|d| s.name.contains(&d)) { eprintln!("ELSEWHERE {}", ss[at[h.to]].name); node(&h.a, &h.facts, &h.st, &h.m); }
                            if !seen[h.to].iter().any(|x| x.0 == f && x.1 == v) { seen[h.to].push((f, v.clone())); }
                            let v = v.and(fit[h.to].as_ref());
                            if Some(&v) != fit[h.to].as_ref() {
                                if std::env::var("SHOW").is_ok() { eprintln!("FIT {} {v:?}", ss[at[h.to]].name); }
                                fit[h.to] = Some(v);
                                refit.insert(h.to);
                                if poor[h.to] { (poor[h.to], lost[h.to], dead[h.to]) = (false, false, false); }
                            }
                        }
                    }
                }
                if refit.contains(&h.to) { again.push(i); continue; }
                let ps: Vec<_> = places(&h, &t.t.funs[h.to], &t.t.cuts[h.to]).into_iter().filter(|(p, n)| (*n == 0 || *n <= p.pos && p.pos <= t.t.funs[f].g.stk) && !t.rd.spots.iter().chain(moved.iter().map(|(x, _)| x)).any(|q| (q.root, q.up, q.inst, q.loc) == (p.root, p.up, p.inst, p.loc))).collect();
                if !ps.is_empty() { moved.extend(ps); fresh.insert(f); continue; }
                if fresh.contains(&f) { continue; }
                let gone = unknown(&h, &t.t.cuts[h.to]);
                if !gone.is_empty() { drops.push((h.to, gone)); again.push(i); continue; }
                let bad = match site(&h, &t.t.funs[f], &t.t.funs[h.to]) {
                    None => "no site",
                    Some(x) if t.t.sites.iter().filter(|y| (y.f, y.to, y.m.pc) == (f, x.to, x.m.pc) && alike(&y.st, &x.st)).count() >= WAYS => {
                        let mine: Vec<usize> = (0..t.t.sites.len()).filter(|&k| { let y = &t.t.sites[k]; (y.f, y.to, y.m.pc) == (f, x.to, x.m.pc) && alike(&y.st, &x.st) && !joined.iter().any(|(j, _)| *j == k) }).collect();
                        if mine.is_empty() { again.push(i); continue }
                        // an array of the frame that the machine goes through by a register, a call in each lap: a slot is at a fixed place
                        if indexed(&dis(&bytes(&img, s.at, s.size), s.at)) {
                            let to = h.st.frs.last().unwrap().inst;
                            let ps: Vec<_> = walks::arrays(&h).1.into_iter().filter(|(p, n)| p.inst != to && *n <= p.pos && p.pos <= t.t.funs[f].g.stk && !t.rd.spots.iter().chain(moved.iter().map(|(x, _)| x)).any(|q| (q.root, q.up, q.inst, q.loc) == (p.root, p.up, p.inst, p.loc))).collect();
                            if !ps.is_empty() {
                                if std::env::var("SHOW").is_ok() { eprintln!("ARRAY {} {:?}", s.name, ps.iter().map(|(p, n)| (p.up, p.inst, p.loc, p.pos, *n)).collect::<Vec<_>>()); }
                                moved.extend(ps); fresh.insert(f); continue;
                            }
                        }
                        let v: Vec<_> = std::thread::scope(|w| { let hs: Vec<_> = mine.iter().map(|&k| { let (y, x) = (&t.t.sites[k], &x); (k, w.spawn(move || deep(|| join::sites(y, x)))) }).collect(); hs.into_iter().map(|(k, h)| (k, h.join().unwrap())).collect() });
                        match v.into_iter().map(|(k, r)| r.map(|r| (k, r))).reduce(|a, b| match (a, b) { (Ok(a), Ok(b)) => Ok(if (a.1.nv, usize::MAX - a.1.facts.len()) <= (b.1.nv, usize::MAX - b.1.facts.len()) { a } else { b }), (Ok(a), _) => Ok(a), (_, b) => b }).unwrap() {
                            Ok((_, y)) if !x86::ef_table::site_x(t.t.funs, &y) => "a joined site that is none",
                            Ok((_, y)) if !t.t.funs[h.to].never && x86::ef_table::back(&t.c, &t.t.funs[f], &t.t.funs[h.to], &y).is_none() => "the state after a joined call",
                            Ok(y) => {
                                // as the walk asks: with the file at 0
                                let mut h = h; let v0 = x86::tv_term::intern(&mut h.a, x86::tv_term::Node::Var(x86::tv_sym::V_BASE)); h.facts.push(x86::tv_term::Fact { t: v0, v: 0 });
                                let e = if join::enters(t.t.funs, &y.1, &t.t.cuts[h.to], &h) { None } else { join::missed_call(&y.1, &t.t.cuts[h.to], t.t.funs[h.to].area.is_some(), x86::ef_bare::argc_x(&t.t.funs[h.to].g.gs), &h).or_else(|| Some(join::missed_enter(t.t.funs, &y.1, &t.t.cuts[h.to], &h))) };
                                if let Some(e) = e { let e = format!("call at {:x}: {e}", y.1.m.pc); if std::env::var("SHOW").is_ok() { eprintln!("  REFUSED {f} {e}"); } missed.insert(f, e); }
                                else if missed.get(&f).is_some_and(|e| e.starts_with(&format!("call at {:x}:", y.1.m.pc))) { missed.remove(&f); }
                                joined.push(y); again.push(i); continue
                            }
                            Err(e) => e,
                        }
                    }
                    Some(x) if t.t.sites.iter().chain(&new).any(|y| (y.f, y.to, y.m.pc) == (f, x.to, x.m.pc) && new.iter().any(|z| std::ptr::eq(z, y))) => { let _ = x; again.push(i); continue }
                    Some(x) if !x86::ef_enter::has_left_x(&t.t.funs[f], &t.t.funs[h.to], f == h.to, 8) => { let _ = x; "recursion" }
                    Some(x) if !x86::ef_table::site_x(t.t.funs, &x) => "a site that is none",
                    Some(x) if !t.t.funs[h.to].never && x86::ef_table::back(&t.c, &t.t.funs[f], &t.t.funs[h.to], &x).is_none() => "the state after a call",
                    Some(x) => { new.push(x); again.push(i); continue }
                };
                lost[f] = true;
                why.entry(bad.into()).or_default().push(format!("{:x} {}", h.m.pc, s.name));
                continue;
            }
            // the kernel is to have what MIR still holds to itself
            if let Some((a, fs, st, m1)) = lg.at.as_ref().filter(|x| rts.iter().any(|r| r.1 == x.3.pc && matches!(r.0, Rou::Sys { .. }))) {
                let ps: Vec<_> = walks::sent(a, fs, m1, st).into_iter().filter(|(p, n)| *n <= p.pos && p.pos <= t.t.funs[f].g.stk && !t.rd.spots.iter().chain(moved.iter().map(|(x, _)| x)).any(|q| (q.root, q.up, q.inst, q.loc) == (p.root, p.up, p.inst, p.loc))).collect();
                if !ps.is_empty() {
                    if std::env::var("SHOW").is_ok() { eprintln!("SENT {} {:?}", s.name, ps.iter().map(|(p, n)| (p.up, p.inst, p.loc, p.pos, *n)).collect::<Vec<_>>()); }
                    moved.extend(ps); fresh.insert(f); continue;
                }
            }
            // the machine waits at a stop of its own for MIR: a cut there
            if let Some(pc) = lg.pins.last().map(|h| h.m.pc).filter(|p| *p >= s.at && *p - s.at < s.size) {
                let v: Vec<x86::ef_walk::Hit> = lg.pins.drain(..).filter(|h| h.m.pc == pc).collect();
                if pinned.iter().any(|p: &(Option<usize>, x86::ef_cut::Stop)| p.1.f == f && p.1.m.pc == pc) { again.push(i); continue; }
                let on: Vec<(usize, &x86::ef_cut::Stop)> = (n..t.t.cuts.len()).filter(|k| t.t.cuts[*k].f == f && t.t.cuts[*k].m.pc == pc && !t.t.leafs.iter().any(|l| l.to == *k) && !t.t.hauls.iter().any(|l| l.to == *k)).map(|k| (k, &t.t.cuts[k])).collect();
                let own = |h: &x86::ef_walk::Hit| { let f = h.st.frs.last().unwrap(); m.insts[f.inst].body.as_ref().is_some_and(|b| rounds(b).contains(&f.bb)) };
                let rounds = loops(&dis(&bytes(&img, s.at, s.size), s.at)).contains(&pc);
                let lap = on.is_empty() && (!v.iter().any(own) || moves(&dis(&bytes(&img, s.at, s.size), s.at), pc)) && counted(&dis(&bytes(&img, s.at, s.size), s.at), pc, |r| v.iter().all(|h| matches!(h.a.ns[h.m.g[r]], x86::tv_term::Node::Const(_))));
                // nor out of the comparison that the machine has left
                if lg.left == 0 && nodes[f] < MOST && took.as_millis() < LONG {
                    if let Some(d) = clear_at(&dis(&bytes(&img, s.at, s.size), s.at), pc) {
                        let at = |st: &x86::ef_state::SSt| st.frs.iter().map(|f| m.insts[f.inst].body.as_ref().map_or(0, |b| nested(b.blocks.len(), |k| nexts(&b.blocks[k]), f.bb))).sum::<usize>();
                        if !v.iter().any(|h| own(h) && at(&h.st) == d) { if wider.insert(f) { nodes[f] *= 2; } again.push(i); continue; }
                    }
                }
                // MIR did not get round before the nodes ran out, though a cut has it at the loop that the machine is at, or not as far as any cut has it: more of them, in place of a cut in a loop further in
                if rounds && lg.left == 0 && nodes[f] < MOST && took.as_millis() < LONG {
                    let deep = nested_at(&dis(&bytes(&img, s.at, s.size), s.at), pc);
                    let at = |st: &x86::ef_state::SSt| st.frs.iter().map(|f| m.insts[f.inst].body.as_ref().map_or(0, |b| nested(b.blocks.len(), |k| nexts(&b.blocks[k]), f.bb))).sum::<usize>() <= deep;
                    if on.iter().any(|(_, c)| at(&c.st)) && (!v.iter().any(|h| own(h) && at(&h.st)) || !v.iter().any(|h| on.iter().any(|(_, c)| way(&c.st) == way(&h.st)))) { if wider.insert(f) { nodes[f] *= 2; } again.push(i); continue; }
                }
                // an array of the frame that the machine goes through by a register: a slot is at a fixed place
                if rounds && !lap && indexed(&dis(&bytes(&img, s.at, s.size), s.at)) {
                    // (seen where MIR is not a lap ahead)
                    let ps: Vec<_> = v.iter().map(walks::arrays).filter(|x| !x.1.is_empty()).reduce(|x, y| if y.0 > x.0 { y } else { x }).unwrap_or_default().1.into_iter().filter(|(p, n)| *n <= p.pos && p.pos <= t.t.funs[f].g.stk && !t.rd.spots.iter().chain(moved.iter().map(|(x, _)| x)).any(|q| (q.root, q.up, q.inst, q.loc) == (p.root, p.up, p.inst, p.loc))).collect();
                    if !ps.is_empty() {
                        if std::env::var("SHOW").is_ok() { eprintln!("ARRAY {} {:?}", s.name, ps.iter().map(|(p, n)| (p.up, p.inst, p.loc, p.pos, *n)).collect::<Vec<_>>()); }
                        moved.extend(ps); fresh.insert(f); continue;
                    }
                }
                // why each cut that is there does not take it
                if std::env::var("MERGE").is_ok_and(|d| s.name.contains(&d)) { for (k, c) in &on { for h in &v { if way(&h.st) == way(&c.st) { let mut a = x86::tv_term::Arena { ns: h.a.ns.clone() }; let fs = x86::ef_lent::off_lent(vstd::prelude::Ghost::assume_new(), vstd::prelude::Ghost::assume_new(), &t.t.funs[f], &mut a, h.facts.clone(), &h.m.log); eprintln!("  NOT {pc:x} by cut {k}: {:?}", join::missed(c, &a, &fs, &h.m, &h.st, &vec![])); } } } }
                match if lap { Err(WRITES) } else {
                    match ready.remove(&nth).filter(|r| r.0 == (early[f], flags[f])) {
                        Some((_, (e, g), r, d)) => { (early[f], flags[f]) = (e, g); spent[f] += d; r }
                        None => pin_at(&t, i, f, pc, &v, &mut early[f], &mut flags[f]),
                    } } {
                    Ok((_, c)) if !x86::ef_table::stop_x(t.t.funs, &c) => { lost[f] = true; why.entry("a pin that is no cut".into()).or_default().push(format!("{pc:x} {}", s.name)); continue }
                    Ok(x) => { if std::env::var("MERGE").is_ok_and(|d| s.name.contains(&d)) { node(&x.1.a, &x.1.facts, &x.1.st, &x.1.m); for e in &x.1.cans { eprintln!("  can [{}]{} h{} {}", term(&x.1.a, e.t), e.n, e.h, e.w.map_or(String::new(), |o| format!("is {} {}", o.n, term(&x.1.a, o.t)))); } }
                        if std::env::var("SHOW").is_ok() { eprintln!("  PIN {pc:x} {:?} {} {}", way(&x.1.st), x.0.is_some(), s.name); } pinned.push(x); again.push(i); continue }
                    Err(WRITES) if on.is_empty() && !through[f].contains(&pc) && us_has(&t.t.funs[f], pc) => {
                        if std::env::var("SHOW").is_ok() { eprintln!("  THROUGH {pc:x} {}", s.name); }
                        through[f].push(pc);
                        nodes[f] = MOST;
                        fresh.insert(f);
                        continue
                    }
                    Err(e) if !on.is_empty() => if std::env::var("SHOW").is_ok() { eprintln!("  NO PIN {pc:x} {e} {}", s.name); },
                    Err(e) => if on.is_empty() { lost[f] = true; if std::env::var("DUMP").is_ok_and(|d| s.name.contains(&d)) { for h in &v { eprintln!("==== pin {:?}", way(&h.st)); node(&h.a, &h.facts, &h.st, &h.m); } } why.entry(e.into()).or_default().push(format!("{pc:x} {}", s.name)); continue }
                }
            }
            // the machine reads bytes of its frame that nobody has written
            else if let Some(v) = last(&lg).map(|l| unwritten(&dis(&bytes(&img, s.at, s.size), s.at), l.pc, lg.at.as_ref(), &t.t.funs[f])).filter(|v| !v.is_empty()) {
                if std::env::var("SHOW").is_ok() { eprintln!("  RAW {:x?} {}", v, s.name); }
                again.push(i);
                raw.extend(v.into_iter().map(|o| (f, o)));
                continue;
            }
            else if let Some(l) = last(&lg).filter(|_| tries[f] <= 40) {
                let own = |p: &u64| *p >= s.at && *p - s.at < s.size;
                let stops: Vec<u64> = t.t.funs[f].g.stops.iter().chain(&through[f]).copied().collect();
                // where the machine is, or the call it has made
                let here = || lg.at.iter().filter_map(|(a, _, _, m)| if own(&l.pc) { Some(l.pc) } else {
                    let to = x86::ef_match::called_from(a, m)?.1;
                    dis(&bytes(&img, s.at, s.size), s.at).windows(2).find(|w| w[1].0 == to).map(|w| w[0].0)
                }).map(|p| whole(&dis(&bytes(&img, s.at, s.size), s.at), p)).filter(|p| own(p) && !stops.contains(p)).collect::<Vec<u64>>();
                if std::env::var("DUMP").is_ok_and(|d| s.name.contains(&d)) { for w in &lg.why { eprintln!("  WHY {:x} {} {} {}", w.pc, w.inst, w.bb, sort(w.sort)); } }
                if std::env::var("SHOW").is_ok() { eprintln!("  LAST {:x} {:?} left {} of {} took {:?} {}", l.pc, matches!(l.sort, Sort::Fuel), lg.left, nodes[f], took, s.name); }
                if let (true, Some((a, fs, st, m1))) = (std::env::var("ATLAST").is_ok(), lg.at.as_ref()) { node(a, fs, st, m1); if matches!(l.sort, Sort::Gives | Sort::Block) && st.frs.len() == 1 { let b = x86::tv_term::Arena { ns: a.ns.clone() }; ungiven(t.rd, b, &t.c, fs, st, m1, &t.t.funs[f]); } if matches!(l.sort, Sort::Block) { let (mut b, g, s1) = (x86::tv_term::Arena { ns: a.ns.clone() }, x86::tv_seg::facts_clone(fs), x86::ef_end::st_copy(st)); eprintln!("  refused {}", refused(t.rd, &mut b, &t.c, g, s1)); } eprintln!("  as {}", sort(l.sort)); }
                let bare = |f: usize| loops(&dis(&bytes(&img, s.at, s.size), s.at)).iter().all(|p| stops.contains(p)) && f < nodes.len();
                // every loop has its cut, and many ways meet at a place that has none
                if lg.left == 0 && bare(f) {
                    let is = dis(&bytes(&img, s.at, s.size), s.at);
                    let ps: std::collections::BTreeSet<u64> = is.iter().filter_map(|x| if let x86::isa::Instr::Jcc { t, .. } = x.1 { Some(t) } else { None }).filter(|p| own(p) && !stops.contains(p) && nested_at(&is, *p) > 0 && crowded(&is, *p)).collect();
                    if !ps.is_empty() { again.push(i); stop.extend(ps.into_iter().map(|p| (f, p))); continue; }
                }
                // every loop has its cut, and one lap is longer than that
                if lg.left == 0 && bare(f) && nodes[f] < MOST && took.as_millis() < if loops(&dis(&bytes(&img, s.at, s.size), s.at)).is_empty() { 8000 } else { LONG } { if wider.insert(f) { nodes[f] *= 2; } again.push(i); continue; }
                let ps: Vec<u64> = match l.sort {
                    Sort::Fuel => { let v: Vec<u64> = loops(&dis(&bytes(&img, s.at, s.size), s.at)).into_iter().filter(|p| !stops.contains(p)).collect(); if v.is_empty() { here() } else { v } }
                    // the last refusal is only where the fuel ran out: a loop without a cut has been followed round and round
                    _ if lg.left == 0 && loops(&dis(&bytes(&img, s.at, s.size), s.at)).iter().any(|p| !stops.contains(p)) => loops(&dis(&bytes(&img, s.at, s.size), s.at)).into_iter().filter(|p| !stops.contains(p)).collect(),
                    // the machine is at a panic that a lap of a loop without a cut has led to: a cut there would keep the machine from what the loop knows
                    Sort::Block if t.t.dies.contains(&l.pc) && !bare(f) => loops(&dis(&bytes(&img, s.at, s.size), s.at)).into_iter().filter(|p| !stops.contains(p)).collect(),
                    // (MIR may be before what the machine has written last, in a block that then reads what a write before may have changed: where both have written the same)
                    Sort::Block if lg.at.as_ref().is_some_and(|x| !x.3.log.is_empty()) => {
                        let n = lg.at.as_ref().map_or(0, |x| if x.2.log.is_empty() { 0 } else { x.3.log.len().saturating_sub(x.2.log.len()) });
                        let v: Vec<u64> = if n == 0 { vec![] } else { here().into_iter().filter_map(|p| before(&dis(&bytes(&img, s.at, s.size), s.at), p, n)).filter(|p| !stops.contains(p)).collect() };
                        if v.is_empty() { here() } else { v }
                    }
                    _ => vec![],
                };
                // an array of the frame that a loop writes at an index, and that is the result: after a cut behind the loop it is what is in memory, whatever the last lap was
                let ps = if ps.is_empty() && matches!(l.sort, Sort::Gives | Sort::End | Sort::Block) && l.pc != 0 && !t.t.funs[f].hs.is_empty() && indexed(&dis(&bytes(&img, s.at, s.size), s.at)) {
                    let v: Vec<u64> = exits(&dis(&bytes(&img, s.at, s.size), s.at)).into_iter().filter(|p| !stops.contains(p)).collect();
                    // the cuts that there are further on were made without it
                    if !v.is_empty() { fresh.insert(f); }
                    v
                } else { ps };
                // whatever the last refusal is, a loop that has no cut yet may be the reason: where the walk goes round, the last of many ways is that of a later lap
                let ps = if ps.is_empty() { loops(&dis(&bytes(&img, s.at, s.size), s.at)).into_iter().filter(|p| !stops.contains(p)).collect() } else { ps };
                if !ps.is_empty() { again.push(i); stop.extend(ps.into_iter().map(|p| (f, p))); continue; }
            }
            // out of fuel where another way has just got a cut that this one may end at
            if lg.left == 0 && pinned.iter().any(|p| p.1.f == f) { again.push(i); continue; }
            if early[f] == Early::Open {
                if std::env::var("SHOW").is_ok() { eprintln!("  EARLY {}", s.name); }
                early[f] = Early::Taken;
                fresh.insert(f);
                continue;
            }
            // or two ways that MIR has told apart by a flag had one cut
            if flags[f] == Early::Open {
                if std::env::var("SHOW").is_ok() { eprintln!("  FLAGS {}", s.name); }
                flags[f] = Early::Taken;
                fresh.insert(f);
                continue;
            }
            lost[f] = true;
            if last(&lg).is_none() && std::env::var("SHOW").is_ok() {
                let c = match i { At::Cut(i) => &t.t.cuts[i], At::Ret(k) => &t.t.rets[k].as_ref().unwrap().r };
                eprintln!("  NONE {} x {} hs {:x?} stk {:x?} log {} cans {}", s.name, c.m.x.len(), c.m.hs.iter().map(|h| (h.off, h.n)).collect::<Vec<_>>(), c.m.stk.iter().map(|s| (s.off, s.n)).collect::<Vec<_>>(), c.m.log.len(), c.cans.len());
            }
            let Some(l) = last(&lg).copied() else { why.entry("no reason".into()).or_default().push(format!("{} {} left {}", match i { At::Cut(i) => format!("cut {:x}", t.t.cuts[i].m.pc), At::Ret(k) => format!("return {:x}", t.t.rets[k].as_ref().unwrap().r.m.pc) }, s.name, lg.left)); continue };
            use x86::isa::Instr;
            let is = dis(&bytes(&img, s.at, s.size), s.at);
            let mach = match is.iter().find(|x| x.0 == l.pc).map(|x| x.1) { Some(Instr::Call { .. }) => "call", Some(Instr::Jmp { .. }) => "jump", Some(Instr::Jcc { .. }) => "branch", Some(Instr::Ret) => "ret", Some(_) => "step", None => "outside" };
            let at = lg.at.take();
            if let Some((a, fs, st, m1)) = at.as_ref().filter(|_| std::env::var("DUMP").is_ok_and(|d| s.name.contains(&d))) { let c = match i { At::Cut(i) => &t.t.cuts[i], At::Ret(k) => &t.t.rets[k].as_ref().unwrap().r }; eprintln!("==== from"); node(&c.a, &c.facts, &c.st, &c.m); eprintln!("==== to"); node(a, fs, st, m1); if matches!(l.sort, Sort::Gives) { gives(t.rd, &x86::tv_term::Arena { ns: a.ns.clone() }, &t.c, fs, st, &t.t.funs[f].res); } eprintln!("  why {mach} / {:?} in {}", sort(l.sort), s.name); }
            let w = match (l.sort, at) { (Sort::Block, Some((mut a, f, st, m1))) => { let _ = m1; deep(|| refused(t.rd, &mut a, &t.c, f, st)) }
                (Sort::End, Some((mut a, f, st, _))) => deep(|| format!("{}{}", if st.frs.len() != 1 { "" } else { "last: " }, refused(t.rd, &mut a, &t.c, f, st))),
                (Sort::Gives, Some((a, fs, st, m1))) => format!("result: {}", deep(|| ungiven(t.rd, a, &t.c, &fs, &st, &m1, &t.t.funs[f]))),
                _ => sort(l.sort).into() };
            let holes = if t.t.funs[f].hs.is_empty() { "" } else { "+ " };
            why.entry(format!("{mach} / {w}")).or_default().push(format!("{holes}{:x} {} {} {}{}", l.pc, l.inst, l.bb, if let At::Cut(..) = i { "" } else { "(after a call) " }, s.name));
        }
        if std::env::var("SHOW").is_ok() {
            let kb = std::fs::read_to_string("/proc/self/status").unwrap_or_default().lines().find(|l| l.starts_with("VmRSS")).map(|l| l.to_string()).unwrap_or_default();
            let sizes = |v: Vec<(usize, usize)>| { let mut v = v; v.sort(); let s: usize = v.iter().map(|x| x.0).sum(); format!("{s} nodes, most {:?}", v.last()) };
            eprintln!("  SIZE {kb}; cuts {}; sites {}", sizes(t.t.cuts.iter().map(|c| (c.a.ns.len(), c.f)).collect()), sizes(t.t.sites.iter().map(|c| (c.a.ns.len(), c.f)).collect()));
        }
        eprintln!("round {round}: {:?} (walk {walked:?} of {:?}), {} looked at, {} sites, {} leaf calls, {} new, {} functions lost", t0.elapsed(), t1.elapsed(), todo.len(), t.t.sites.len(), t.t.leafs.len(), new.len() + calls.len(), lost.iter().filter(|x| **x).count());
        let merged: Vec<(usize, (x86::ef_led::Lc, x86::ef_cut::Stop))> = merged.into_iter().map(|(k, _, x)| (k, x)).collect();
        (cuts, leafs, hauls) = (t.t.cuts, t.t.leafs, t.t.hauls);
        z = t.c;
        let old = sites.len();
        for k in 0..n {
            if !lost[k] || refit.contains(&k) || fit[k].is_none() { continue; }
            let e = fit[k].as_ref().unwrap();
            if e.ranged() && !flat[k] {
                // a number that LLVM's range fixes is written another way than MIR has it: the entry without ranges, which every call that fitted fits
                flat[k] = true;
                fit[k] = Some(e.wide());
                lost[k] = false;
                refit.insert(k);
                continue;
            }
            if firm[k] || e.loose() == 0 { continue; }
            firm[k] = true;
            let v = args::Fits::most(&seen[k], &home[k], sites.iter().filter(|s| s.to == k && !seen[k].iter().any(|x| x.0 == s.f)).count());
            let v = if flat[k] { v.wide() } else { v };
            for (f, w) in &seen[k] { if *f != k && !lost[*f] && !w.has(&v) { lost[*f] = true; why.entry("an argument elsewhere".into()).or_default().push(format!("{} of {}", ss[at[*f]].name, ss[at[k]].name)); } }
            fit[k] = Some(v);
            lost[k] = false;
            refit.insert(k);
        }
        // what a function showed of its callees from an entry that it no longer has is forgotten, and what one showed that is refused
        let mut left: Vec<usize> = refit.iter().copied().collect();
        for f in 0..n { if lost[f] && !dead[f] { left.push(f); } dead[f] = lost[f]; }
        while let Some(f) = left.pop() {
            for j in 0..n {
                if j == f || forgot[j] > 7 || !seen[j].iter().any(|x| x.0 == f) { continue; }
                seen[j].retain(|x| x.0 != f);
                let v = seen[j].iter().fold(None::<args::Fits>, |a, x| Some(x.1.clone().and(a.as_ref()))).map(|v| if flat[j] { v.wide() } else { v });
                if v == fit[j] { continue; }
                forgot[j] += 1;
                firm[j] = false;
                fit[j] = v;
                // from the better entry it may do
                if lost[j] && forgot[j] <= 3 { lost[j] = false; dead[j] = false; }
                if refit.insert(j) { left.push(j); }
            }
        }
        for &k in &refit {
            // the callee from its new entry, and all its callers once more
            cuts[k] = match &fit[k] { Some(v) => v.entry(&home[k]), None => args::copy(&home[k]) };
            fresh.insert(k);
            let by: Vec<usize> = (0..n).filter(|&f| !lost[f] && sites.iter().any(|s| s.f == f && s.to == k)).collect();
            again.extend((0..cuts.len()).filter(|&i| by.contains(&cuts[i].f)).map(At::Cut));
            again.extend((0..old).filter(|&i| by.contains(&sites[i].f) && !us[sites[i].to].never).map(At::Ret));
        }
        again.retain(|&i| !lost[match i { At::Cut(i) => cuts[i].f, At::Ret(k) => sites[k].f }]);
        for (mut l, c) in calls {
            if lost[c.f] { continue; }
            if !matches!(l.r, x86::ef_routine_x::Rou::Exit) { l.to = cuts.len(); again.push(At::Cut(cuts.len())); cuts.push(c); }
            leafs.push(l);
        }
        for (mut l, c) in copies { if lost[c.f] { continue; } l.to = cuts.len(); again.push(At::Cut(cuts.len())); cuts.push(c); hauls.push(l); }
        // a joined one stands where the first stood, and the function is looked at again from its entry
        let mut anew = std::collections::BTreeSet::new();
        // a join that leaves the site as it was, though the callee's entry was refused, will not do better the next time
        let size = |y: &x86::ef_act::Site| (y.nv, y.facts.len(), y.cans.len(), y.m.stk.len(), y.m.log.len());
        for (k, y) in joined {
            if lost[y.f] { continue; }
            if size(&sites[k]) == size(&y) && missed.contains_key(&y.f) { tries[y.f] += 6; }
            anew.insert(y.f); if !us[y.to].never { again.push(At::Ret(k)); } sites[k] = y;
        }
        for (f, v) in through.iter().enumerate() { us[f].g.stops.retain(|p| !v.contains(p)); }
        for (f, o) in raw { if !us[f].raws.contains(&(o, 1)) { us[f].raws.push((o, 1)); anew.insert(f); } }
        for (f, p) in stop { if !us[f].g.stops.contains(&p) && !through[f].contains(&p) { us[f].g.stops.push(p); anew.insert(f); } }
        for (k, c) in pinned {
            if lost[c.f] { continue; }
            let mut c = c;
            if let Some(k) = k {
                let slow = thin.entry((c.f, c.m.pc, way(&c.st))).or_insert(0);
                let less = cuts[k].cans.len().saturating_sub(c.cans.len());
                *slow = if less == 1 { *slow + 1 } else { 0 };
                if *slow >= 3 { whole_row(&mut c); }
            }
            match k { Some(k) => { anew.insert(c.f); again.push(At::Cut(k)); cuts[k] = c; } None => { again.push(At::Cut(cuts.len())); cuts.push(c); } }
        }
        for (k, (mut l, c)) in merged { if lost[c.f] { continue; } anew.insert(c.f); l.to = leafs[k].to; if !matches!(l.r, x86::ef_routine_x::Rou::Exit) { again.push(At::Cut(l.to)); cuts[l.to] = c; } leafs[k] = l; }
        for (k, (mut l, c)) in copied { if lost[c.f] { continue; } anew.insert(c.f); l.to = hauls[k].to; again.push(At::Cut(l.to)); cuts[l.to] = c; hauls[k] = l; }
        // a function with many calls has joins at each of them, in rounds of their own; and one that lacks nothing that could be named is on its way
        let mut calls_in: std::collections::HashMap<usize, usize> = Default::default();
        for s in &sites { *calls_in.entry(s.f).or_default() += 1; }
        for &f in &anew { tries[f] += 1; if tries[f] > 40 + calls_in.get(&f).copied().unwrap_or(0) / 4 + if missed.contains_key(&f) { 0 } else { 40 } && !lost[f] {
            // its first cuts may be of a time when less was known of what its callees give: once more from its entry
            if renewed.insert(f) { if std::env::var("SHOW").is_ok() { eprintln!("RENEWED {}", ss[at[f]].name); } fresh.insert(f); continue; }
            lost[f] = true; why.entry("joins without end".into()).or_default().push(format!("{} {}", ss[at[f]].name, missed.get(&f).map_or("", |e| e))); } }
        stale.extend(anew);
        drops.retain(|d| !refit.contains(&d.0));
        for (k, gone) in &drops { if std::env::var("SHOW").is_ok() { eprintln!("drop {} {gone:?} of {:?}", ss[at[*k]].name, cuts[*k].cans.len()); } }
        for (k, gone) in drops { forget(&mut cuts[k], &gone); again.push(At::Cut(k)); if std::mem::take(&mut lost[k]) { again.extend((0..cuts.len()).filter(|&i| cuts[i].f == k).map(At::Cut)); again.extend((0..old).filter(|&i| sites[i].f == k && !us[sites[i].to].never).map(At::Ret)); } }
        again.sort();
        again.dedup();
        new.retain(|s| !lost[s.f]);
        sites.extend(new);
        again.extend((old..sites.len()).filter(|&k| !us[sites[k].to].never).map(At::Ret));
        for (p, n) in moved {
            for &f in &fresh { if us[f].inst == p.root && n > 0 { us[f].hs.push(x86::tv_sym::Hole { off: p.pos, n }); } }
            r.spots.push(p);
            // a local that is there from the entry on is told its place there
            for &f in &fresh { if us[f].inst == p.root && p.up == 0 && p.inst == p.root && n > 0 {
                let st = &mut cuts[f].st;
                if let Some(x86::ef_state::LK::Priv(o)) = st.frs.last().and_then(|x| x.locs.get(p.loc)) { st.obs[*o].pos = p.pos; }
            } }
        }
        // what a function always gives is said of it, if one that calls it has been lost: LLVM knows it there. And of what that one's callees call, since they may give what they are given: those are walked again
        // by themselves with what has been said, till nothing more comes of it
        if (held || asking) && again.is_empty() && fresh.is_empty() && stale.is_empty() {
            let mut of: Vec<Option<Vec<(u64, u64)>>> = vec![None; n];
            for (f, vs) in gave.into_inner().unwrap() { for v in vs { match &mut of[f] { None => of[f] = Some(v), Some(w) => for (x, y) in w.iter_mut().zip(v) { *x = (x.0.min(y.0), x.1.max(y.1)); } } } }
            let wants: Vec<bool> = (0..n).map(|g| lost[g] && !none[g] && again_of[g] < 12 && spent[g] < most).collect();
            let (mut near, mut left) = (vec![false; n], (0..n).filter(|g| wants[*g]).collect::<Vec<_>>());
            while let Some(g) = left.pop() { for &f in &calls_of[g] { if !lost[f] && !near[f] { near[f] = true; left.push(f); } } }
            let mut more = std::collections::BTreeSet::new();
            for f in 0..n {
                let Some(v) = of[f].take().filter(|_| !lost[f] && near[f] && told[f] < 3) else { continue };
                let mut new = false;
                for (r, (lo, hi)) in us[f].res.iter_mut().zip(v) {
                    let all = if r.n < 8 { (1u64 << (8 * r.n)) - 1 } else { u64::MAX };
                    if matches!(r.k, x86::ef_act::Rk::Un) || r.n > 8 || (lo == 0 && hi >= all) || (r.n == 1 && (lo, hi) == (0, 1)) { continue; }
                    let hi = if hi >= all { u64::MAX } else { hi };
                    if lo < r.lo || hi > r.hi || (lo, hi) == (r.lo, r.hi) { continue; }
                    (r.lo, r.hi, new) = (lo, hi, true);
                }
                if new { told[f] += 1; if std::env::var("SHOW").is_ok() { eprintln!("GIVES {} {:x?}", ss[at[f]].name, us[f].res.iter().map(|r| (r.n, r.lo, r.hi)).collect::<Vec<_>>()); } more.insert(f); }
            }
            let ask: Vec<usize> = (0..n).filter(|&g| !lost[g] && near[g] && told[g] < 3 && !us[g].res.is_empty() && calls_of[g].iter().any(|f| more.contains(f))).collect();
            owed.extend(more);
            asking = !ask.is_empty();
            if asking {
                again.extend((0..cuts.len()).filter(|&i| ask.contains(&cuts[i].f)).map(At::Cut));
                again.extend((0..sites.len()).filter(|&i| ask.contains(&sites[i].f) && !us[sites[i].to].never).map(At::Ret));
            } else {
                let anew: Vec<usize> = (0..n).filter(|&g| wants[g] && calls_of[g].iter().any(|f| owed.contains(f))).collect();
                owed.clear();
                if std::env::var("SHOW").is_ok() { for &g in &anew { eprintln!("ONCE MORE {}", ss[at[g]].name); } }
                fresh.extend(anew);
            }
        } else { asking = false; }
        // what is not still any more is that for its callers too, who said what is in memory after it
        let noisy = settle(&mut us, &calls_of);
        if !noisy.is_empty() { let by: Vec<usize> = (0..n).filter(|&f| calls_of[f].iter().any(|k| noisy.contains(k)) && !lost[f]).collect(); fresh.extend(by); }
        // an entry that has been told a place says more than before, which its callers have not been asked for
        stale.extend((0..n).filter(|&f| !lost[f] && calls_of[f].iter().any(|k| fresh.contains(k))));
        // what is begun anew has its rounds before it again, though not without end
        for &f in &fresh { if again_of[f] < 12 { again_of[f] += 1; tries[f] = 0; } }
        for &f in &fresh { lost[f] = false; cuts[f].m.hs = us[f].hs.iter().map(|h| x86::tv_sym::Hole { off: h.off, n: h.n }).collect(); }
        if !fresh.is_empty() {
            // without the sites, the leafs and the later cuts of those, and with new numbers for the rest
            let (ks, cs): (Vec<bool>, Vec<bool>) = (sites.iter().map(|s| !fresh.contains(&s.f)).collect(), cuts.iter().enumerate().map(|(i, c)| i < n || !fresh.contains(&c.f)).collect());
            let nth = |v: &[bool], i: usize| v[..i].iter().filter(|x| **x).count();
            again = again.into_iter().filter_map(|i| match i { At::Cut(i) => cs[i].then(|| At::Cut(nth(&cs, i))), At::Ret(k) => ks[k].then(|| At::Ret(nth(&ks, k))) }).collect();
            again.extend(fresh.iter().map(|&f| At::Cut(f)));
            leafs.retain(|l| !fresh.contains(&l.c0.f));
            hauls.retain(|l| !fresh.contains(&l.c0.f));
            for l in &mut hauls { l.to = nth(&cs, l.to); }
            for l in &mut leafs { if !matches!(l.r, x86::ef_routine_x::Rou::Exit) { l.to = nth(&cs, l.to); } }
            let mut i = 0;
            sites.retain(|_| { i += 1; ks[i - 1] });
            let mut i = 0;
            cuts.retain(|_| { i += 1; cs[i - 1] });
            again.sort();
            again.dedup();
        }
        if again.is_empty() {
            for f in std::mem::take(&mut stale).into_iter().filter(|f| !lost[*f]) {
                again.extend((0..cuts.len()).filter(|&i| cuts[i].f == f).map(At::Cut));
                again.extend((0..sites.len()).filter(|&i| sites[i].f == f && !us[sites[i].to].never).map(At::Ret));
            }
            again.sort();
        }
        // what has been walked is walked once more against the table as it is now, till all of it holds: a row may say more than when it was asked for
        if !again.is_empty() { held = false; }
        if again.is_empty() && !held {
            held = true;
            again.extend((0..cuts.len()).filter(|&i| !lost[cuts[i].f]).map(At::Cut));
            again.extend((0..sites.len()).filter(|&i| !lost[sites[i].f] && !us[sites[i].to].never).map(At::Ret));
            if std::env::var("SHOW").is_ok() { eprintln!("ALL OF IT, round {round}: {}", again.len()); }
        }
        todo = again;
        todo.retain(|i| !matches!(i, At::Ret(k) if idle(&sites, *k)));
        if todo.is_empty() || t0.elapsed().as_secs() > std::env::var("SECS").ok().and_then(|s| s.parse().ok()).unwrap_or(95) { break; }
    }
    // what the time did not reach is not walked, and is said so: a count with these in it is a lower bound
    for &i in &todo {
        let f = match i { At::Cut(i) => cuts[i].f, At::Ret(k) => sites[k].f };
        if !std::mem::replace(&mut lost[f], true) { why.entry("out of time".into()).or_default().push(ss[at[f]].name.clone()); }
    }
    // accepted: with all that they call
    if std::env::var("ROOT").is_ok() { for f in (0..n).filter(|&f| !lost[f]) { eprintln!("WALKED {}", ss[at[f]].name); } }
    let walked = lost.iter().filter(|x| !**x).count();
    // of a function that was refused more than once, or refused and then walked, what holds at the end
    let gone: std::collections::HashSet<&str> = at.iter().map(|k| ss[*k].name.as_str()).zip(&lost).filter(|(_, l)| !**l).map(|(n, _)| n).collect();
    for v in why.values_mut() { v.retain(|x| !x.split(" of ").next().unwrap().split_whitespace().any(|w| gone.contains(w))); v.sort(); v.dedup(); }
    why.retain(|_, v| !v.is_empty());
    loop {
        let bad: Vec<usize> = (0..n).filter(|&f| !lost[f] && sites.iter().any(|s| s.f == f && lost[s.to])).collect();
        if bad.is_empty() { break; }
        for f in bad { lost[f] = true; }
    }
    // the first pair is at the entry of `rt_start`
    if let Some(f) = (0..n).find(|&f| ss[at[f]].name == "rt_start") {
        let (c, u) = (&cuts[f], &us[f]);
        let (ps, os): (Vec<u64>, Vec<usize>) = (c.st.obs.iter().map(|o| o.pos).collect(), (0..c.st.obs.len()).collect());
        let bt = x86::rt_boot::Boot { start: 0, main: ss[at[f]].at, recs: 0 };
        let first = c.nv == 0 && x86::ef_first::first_x(&z, vstd::prelude::Ghost::assume_new(), u, c, u.inst, &ps, &vec![], &os);
        eprintln!("FIRST {first}, stack for it {} ({} bytes), {} variables, never {}", x86::ef_first::root_x(&img, &us, vstd::prelude::Ghost::assume_new(), &bt, f, u.inst, u.need + 126 * u.rec), u.need, c.nv, u.never);
        if !first { eprintln!("  mark {:?} out {} dest {:?} next {:?} fl {:?} x {} hs {} {} plain {} f {} inst {}", c.st.mark, c.st.frs[0].out, c.st.frs[0].dest.is_some(), c.st.frs[0].next, c.m.fl.cf, c.m.x.len(), c.m.hs.len(), u.hs.len(), x86::ef_arrive::plain_x(&c.a), c.st.frs.len(), c.st.frs[0].inst == u.inst);
            eprintln!("  stk {:?} pc {:x} sym {:x} log {} sizes {:?}", c.m.stk.iter().map(|x| (x.off, x.n)).collect::<Vec<_>>(), c.m.pc, u.g.sym, c.m.log.len(), x86::ef_callee::sizes(&z, z.m.insts[u.inst].body.as_ref().unwrap()));
            eprintln!("  locs {:?} ks {:?}", c.st.frs[0].locs.iter().map(|l| match l { x86::ef_state::LK::Priv(o) => *o as i64, _ => -1 }).collect::<Vec<_>>(), c.st.obs.iter().map(|o| o.cs.iter().map(|k| match k.k { x86::ef_val::CK::Un => 0, x86::ef_val::CK::Any => 1, _ => 2 }).collect::<Vec<_>>()).collect::<Vec<_>>());
            eprintln!("  root {} {} {} {} argc {} holds {:?}", u.never, u.area.is_none(), u.need % 8, u.g.sym == bt.main, x86::ef_bare::argc_x(&u.g.gs), us.iter().zip(&at).filter(|(u, _)| !x86::mem_img::holds_x(&img, u.g.sym, &u.g.code)).map(|(u, _)| (u.g.sym, u.g.code.len())).take(5).collect::<Vec<_>>());
            eprintln!("  cans {:?} facts {}", c.cans.iter().map(|d| (term(&c.a, d.t), d.n, d.h)).collect::<Vec<_>>(), c.facts.len()); for (r, g) in c.m.g.iter().enumerate() { eprintln!("  r{r} {}", term(&c.a, *g)); } for (k, o) in c.st.obs.iter().enumerate() { eprintln!("  {k}: {} al {} pos {} {}", o.live, o.al, o.pos, o.cs.iter().map(|k| match k.k { x86::ef_val::CK::Int(t) => format!("{} int {}", k.n, term(&c.a, t)), x86::ef_val::CK::Word(t) => format!("{} word {}", k.n, term(&c.a, t)), _ => format!("{}", k.n) }).collect::<Vec<_>>().join(", ")); } }
    }
    // the first table, all of it and by itself
    if cold {
        let (keep, on): (Vec<bool>, Vec<bool>) = (cuts.iter().map(|c| !lost[c.f]).collect(), sites.iter().map(|s| !lost[s.f]).collect());
        let nth = |v: &[bool], i: usize| v[..i].iter().filter(|x| **x).count();
        let (g, k) = ((0..n).find(|&f| ss[at[f]].name == "rt_start").unwrap(), (0..sites.len()).find(|&k| idle(&sites, k)));
        let e = nth(&keep, g);
        for l in &mut leafs { if !lost[l.c0.f] && !matches!(l.r, x86::ef_routine_x::Rou::Exit) { l.to = nth(&keep, l.to); } }
        for l in &mut hauls { if !lost[l.c0.f] { l.to = nth(&keep, l.to); } }
        leafs.retain(|l| !lost[l.c0.f]);
        hauls.retain(|l| !lost[l.c0.f]);
        let k = k.map(|k| nth(&on, k));
        let (mut i, mut j) = (0, 0);
        cuts.retain(|_| { i += 1; keep[i - 1] });
        sites.retain(|_| { j += 1; on[j - 1] });
        let part = x86::ef_rows::Part { cuts, leafs, hauls, rts };
        let whole = lost.iter().filter(|x| !**x).count();
        let (mut sites, mut part, bad) = (sites, part, std::env::var("COLD").unwrap());
        // what must be refused: a table that says nothing of one call, and one that takes for granted what no caller gives
        let mut k = k;
        if bad == "less" { let j = (0..sites.len()).rev().find(|j| Some(*j) != k).unwrap(); sites.remove(j); k = k.map(|k| k - (j < k) as usize); }
        if bad == "more" { for (f, c) in part.cuts.iter_mut().filter(|c| us[c.f].g.sym == c.m.pc && us[c.f].inst != us[g].inst).enumerate() { if f == 0 { let (d, z) = (c.m.g[7], x86::tv_term::konst(&mut c.a, 0)); let t = x86::tv_term::bin(&mut c.a, x86::tv_term::Op::Eq, d, z, 8); c.facts.push(x86::tv_term::Fact { t, v: 1 }); } } }
        // and one that has a function give more than it does (`Rp::lo`)
        if bad == "gives" { let f = (0..n).find(|&f| !lost[f] && !us[f].res.is_empty()).unwrap(); us[f].res[0].lo = u64::MAX; }
        show(why, 4);
        assert_eq!(lost.iter().filter(|x| !**x).count(), walked, "a function of the first table has no walk");
        let row = k.ok_or("the allocator's set-up is not called".to_string()).and_then(|k| cold::row(z, &r, &img, &nm, cold::Cold { funs: us, sites, part }, re, ds, g, e, k));
        match &row { Ok((i, b, _)) => eprintln!("THE FIRST TABLE HOLDS, {whole} functions; the second goes on at {i}:{b}"), Err(e) => eprintln!("the first table: {e}") }
        assert_eq!(row.is_ok(), !matches!(&bad[..], "less" | "more" | "gives"), "the first table");
        return;
    }
    eprintln!("{walked} of {} walked, {} with all they call; {} sites", ss.len(), lost.iter().filter(|x| !**x).count(), sites.len());
    show(why, std::env::var("LIST").ok().and_then(|x| x.parse().ok()).unwrap_or(4));
}

/// What is known at a node (`DUMP`).
fn node(a: &x86::tv_term::Arena, fs: &[x86::tv_term::Fact], st: &x86::ef_state::SSt, m: &x86::tv_sym::MS) {
    eprintln!("---- at {:x}", m.pc);
    for f in fs { eprintln!("  fact {} = {:#x}", term(a, f.t), f.v); }
    for (k, r) in m.g.iter().enumerate() { eprintln!("  r{k} {}", term(a, *r)); }
    if std::env::var("SLOTS").is_ok() { for x in &m.stk { eprintln!("  slot {:x} {} {}", x.off, x.n, term(a, x.t)); } }
    for w in &m.log { eprintln!("  wrote {} [{}] {}", w.n, term(a, w.at), term(a, w.t)); }
    for w in &st.log { eprintln!("  mir wrote {} [{}] {}", w.n, term(a, w.at), term(a, w.t)); }
    for (k, o) in st.obs.iter().enumerate() { for c in &o.cs { if let (1, x86::ef_val::CK::Int(t)) = (c.n, c.k) { eprintln!("  byte of {k}: {}", term(a, t)); } } }
    // OBS=k: all of that object
    if let Some(k) = std::env::var("OBS").ok().and_then(|k| k.parse::<usize>().ok()) { if let Some(o) = st.obs.get(k) { for c in &o.cs { eprintln!("  of {k}: {} {}", c.n, match c.k { x86::ef_val::CK::Int(t) => format!("int {}", term(a, t)), x86::ef_val::CK::Word(t) => format!("word {}", term(a, t)), x86::ef_val::CK::Un => "un".into(), x86::ef_val::CK::Any => "any".into(), x86::ef_val::CK::Own { ob, off } => format!("own {ob}+{off:x}"), x86::ef_val::CK::Nil(t) => format!("nil {}", term(a, t)) }); } } }
    eprintln!("  frames {:?}", st.frs.iter().map(|x| (x.inst, x.bb)).collect::<Vec<_>>());
    let from = if std::env::var("FRAMES").is_ok() { 0 } else { st.frs.len().saturating_sub(1) };
    for (i, f) in st.frs.iter().enumerate().skip(from) { for (k, l) in f.locs.iter().enumerate() { if let x86::ef_state::LK::Priv(o) = l { eprintln!("  local {}{k} {}", if i + 1 == st.frs.len() { String::new() } else { format!("{i}:") }, chunks(a, &st.obs[*o].cs)); } } }
    for (i, f) in st.frs.iter().enumerate() { for (k, l) in f.locs.iter().enumerate() { if let x86::ef_state::LK::Pub(t, n, h) = l { eprintln!("  seen {i}:{k} {n:#x} at {}{}", term(a, *t), if *h { ", alive" } else { "" }); } } }
}

fn chunks(a: &x86::tv_term::Arena, cs: &[x86::ef_val::Ck]) -> String {
    cs.iter().map(|c| match c.k { x86::ef_val::CK::Un => format!("{}:un ", c.n), x86::ef_val::CK::Any => format!("{}:any ", c.n), x86::ef_val::CK::Nil(t) => format!("{}:nil {} ", c.n, term(a, t)), x86::ef_val::CK::Int(t) => format!("{}:{} ", c.n, term(a, t)), x86::ef_val::CK::Word(t) => format!("{}:word {} ", c.n, term(a, t)), x86::ef_val::CK::Own { ob, off } => format!("{}:own {ob}+{} ", c.n, term(a, off)) }).collect()
}

/// What MIR returns, and what the function is to give.
fn gives(r: &Tables, a: &x86::tv_term::Arena, c: &ctmir::sem_eff_xt::Cx, f: &Vec<x86::tv_term::Fact>, st: &x86::ef_state::SSt, res: &[x86::ef_act::Rp]) {
    let mut a = x86::tv_term::Arena { ns: a.ns.clone() };
    let Some((_, cs, ty)) = x86::ef_block::ret_block_x(r, &mut a, c, f, x86::ef_end::st_copy(st), &res.to_vec()) else { return };
    eprintln!("  returns {:?}: {}", c.m.tys.iter().find(|t| t.id == ty).map(|t| format!("{:?}", t.kind).chars().take(60).collect::<String>()), chunks(&a, &cs));
    let cut = x86::ef_recut::recut(&mut a, &cs, &res.to_vec());
    eprintln!("  recut {}", cut.map_or("none".into(), |d| chunks(&a, &d)));
    eprintln!("  to give {}", res.iter().map(|p| format!("{}:{}@{}", p.n, match p.k { x86::ef_act::Rk::Un => "un", x86::ef_act::Rk::Int => "int", x86::ef_act::Rk::Word => "word" }, match p.at { x86::ef_act::Rl::Reg { d, s } => format!("{}+{s}", if d { "rdx" } else { "rax" }), x86::ef_act::Rl::Area(o) => format!("area+{o}") })).collect::<Vec<_>>().join(" "));
}

/// The parts of the result in the area lent that are not MIR's.
fn parts(a: &mut x86::tv_term::Arena, fs: &Vec<x86::tv_term::Fact>, m: &x86::tv_sym::MS, u: &x86::ef_act::Fun, cs: &Vec<x86::ef_val::Ck>) {
    for (r, c) in u.res.iter().zip(cs) {
        let x86::ef_act::Rl::Area(o) = r.at else { continue };
        let t = match c.k { x86::ef_val::CK::Int(t) | x86::ef_val::CK::Word(t) => t, x86::ef_val::CK::Un => continue, _ => { eprintln!("  PART {}@{o:x}: MIR has neither a number nor a word", r.n); continue } };
        let t = x86::tv_term::low(a, r.n as u8, t);
        let rdi = var(a, x86::tv_sym::V_GPR + 7);
        let p = x86::tv_words::offset(a, rdi, o);
        match x86::ef_logs::read(a, fs, &m.log, p, r.n as u8) {
            None => eprintln!("  PART {}@{o:x}: not read, MIR {}", r.n, term(a, t)),
            Some(x) => if !walks::trial::same(a, fs, x, t, x86::ef_same::NEST) { eprintln!("  PART {}@{o:x}: {}, MIR {}", r.n, term(a, x), term(a, t)); },
        }
    }
}

/// What of a return is not as the function is to give it.
fn ungiven(r: &Tables, mut a: x86::tv_term::Arena, c: &ctmir::sem_eff_xt::Cx, f: &Vec<x86::tv_term::Fact>, st: &x86::ef_state::SSt, m: &x86::tv_sym::MS, u: &x86::ef_act::Fun) -> &'static str {
    let Some((y, cs, _)) = x86::ef_block::ret_block_x(r, &mut a, c, f, x86::ef_end::st_copy(st), &u.res) else { return "none" };
    let Some(cs) = x86::ef_recut::recut(&mut a, &cs, &u.res) else { return "shape" };
    if std::env::var("SHOW").is_ok() { parts(&mut a, &y.facts, m, u, &cs); }
    if x86::ef_logs::logs_same(&mut a, &y.facts, &m.log, &y.st.log, x86::ef_arrive::but_x(u)) { "value" } else { if std::env::var("DIF").is_ok() { differ(&mut a, &y.facts, &m.log, &y.st.log); } "memory" }
}

/// The statement of the block that is refused, in short.
fn refused(r: &Tables, a: &mut x86::tv_term::Arena, c: &ctmir::sem_eff_xt::Cx, mut f: Vec<x86::tv_term::Fact>, mut st: x86::ef_state::SSt) -> String {
    let (i, b) = st.frs.last().map(|x| (x.inst, x.bb)).unwrap();
    let bd = z_body(c.m, i);
    let d = std::env::var("DUMP").is_ok();
    let short = |s: String| { let s = s.replace("Place ", "").replace("Constant(ConstOperand", "K("); s.split("local:").next().unwrap().split("ty: ").next().unwrap().chars().take(70).collect::<String>() };
    for k in &bd.blocks[b].statements {
        match x86::ef_block::stmt_x(r, a, c, bd, &f, st, &k.kind) {
            Some((f1, s1)) => { f = f1; st = s1; }
            None => { if d { eprintln!("  mir {i}:{b} {}", tidy(&format!("{:?}", k.kind))); } return match &k.kind { ctmir::mir::StatementKind::Assign(_, rv) => short(format!("{rv:?}")), k => short(format!("{k:?}")) } },
        }
    }
    if x86::ef_block::term_x(r, a, c, bd, &f, &st, &bd.blocks[b].terminator.kind).is_none() { if d { eprintln!("  mir {i}:{b} {}", tidy(&format!("{:?}", bd.blocks[b].terminator.kind))); callee(c.m, &bd.blocks[b].terminator.kind); } return format!("T {}", format!("{:?}", bd.blocks[b].terminator.kind).split([' ', '{', '(']).next().unwrap()); }
    "nothing".into()
}

fn z_body(m: &ctmir::mir::MirCrate, i: usize) -> &ctmir::mir::Body { m.insts[i].body.as_ref().unwrap() }
/// Where the walk gave up: a refused return comes before the block that shows it was none.
fn last(lg: &Lg) -> Option<&x86::ef_walk::Why> { let w = lg.why.last()?; if lg.why.len() > 1 { let v = &lg.why[lg.why.len() - 2]; if matches!(w.sort, Sort::Block) && matches!(v.sort, Sort::Gives | Sort::End) && (v.inst, v.bb) == (w.inst, w.bb) { return Some(v); } } Some(w) }
fn sort(s: Sort) -> &'static str { match s { Sort::Call => "a call", Sort::Fuel => "fuel", Sort::Block => "a block", Sort::Panic => "a panic", Sort::Lost => "lost", Sort::Back => "returns to a site", Sort::End => "the last block", Sort::Gives => "the result" } }
fn bad(b: x86::ef_table::Bad) -> String { use x86::ef_table::Bad::*; match b { Fun(k) => format!("function {k}"), Rom(k) => format!("words of function {k}"), Site(k) => format!("site {k}"), Back(k) => format!("back {k}"), Routine(k) => format!("routine {k}"), Leaf(k) => format!("leaf call {k}"), Haul(k) => format!("copy {k}"), Cut(k) => format!("cut {k}"), Die => "dies".into() } }

/// The first steps of the function `STEPS`, side by side, to see why a walk stops.
#[test]
fn steps() {
    let Ok(name) = std::env::var("STEPS") else { return };
    let Some(In { m, img, ss, .. }) = load() else { return };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let tb = ctmir::eval_tab::tabs(&m).expect("tabs");
        let rd = x86::ef_means::readable(&m, &tb, &ctmir::sem_eff_search::largest(&m, &tb).unwrap()).expect("readable");
        let k = known::constants(&m, &img, &placed(&ss));
        let globs = (0..m.allocs.len()).map(|j| 0x200_0000_0000_0000 + ((j as u64) << 20) + k.copy.iter().find(|c| c.0 == j).map_or(0, |c| c.1 % 4096)).collect();
        let c = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs, base: 0, lim: 0, script: vec![], strict: false, num: true }).expect("tables");
        let r = Tables { rd, k, spots: vec![] };
        let s = ss.iter().find(|s| s.name.contains(&name)).unwrap();
        let (u, cut) = row(&c, &img, s, 0).unwrap();
        let x86::ef_cut::Stop { mut a, facts, mut m, st, .. } = cut;
        let mut ws = vec![(facts, st)];
        while ws.len() == 1 {
            let (f, st) = ws.pop().unwrap();
            let (i, b) = (st.frs.last().unwrap().inst, st.frs.last().unwrap().bb);
            let k = &z_body(c.m, i).blocks[b];
            eprintln!("-- block {b} of {i}\n    {:?}\n    {:?}", k.statements.iter().map(|x| &x.kind).collect::<Vec<_>>(), k.terminator.kind);
            let n = f.len();
            for f in &f { eprintln!("  fact {} = {}", term(&a, f.t), f.v); }
            for (k, o) in st.obs.iter().enumerate() { eprintln!("  ob {k} {}", chunks(&a, &o.cs)); }
            let _ = n;
            let mut m1 = x86::tv_mx::ms_clone(&m, m.pc);
            loop {
                let pc = m1.pc;
                match x86::tv_glue::one(&u.g, &mut a, &f, &mut m1) { Some((x86::tv_step::Go::On, _)) => eprintln!("  {pc:x} on: rax {}", term(&a, m1.g[0])), x => { eprintln!("  {pc:x} {}", if x.is_some() { "goes" } else { "refused" }); break } }
            }
            m = x86::tv_mx::ms_clone(&m1, m1.pc);
            let Some((w, die)) = x86::ef_block::block_x(&r, &mut a, &c, &f, st) else { eprintln!("  no block"); break };
            eprintln!("  {} ways, {die}", w.len());
            ws = w.into_iter().map(|w| (w.facts, w.st)).collect();
        }
    }).unwrap().join().unwrap();
}

/// A term, cut off where it is deep.
fn term(a: &x86::tv_term::Arena, t: usize) -> String { term_at(a, t, 14) }

fn term_at(a: &x86::tv_term::Arena, t: usize, d: usize) -> String {
    if d == 0 { return "..".into(); }
    let term = |a: &x86::tv_term::Arena, t: usize| term_at(a, t, d - 1);
    use x86::tv_term::Node::*;
    match a.ns[t] {
        Var(k) => format!("v{k}"),
        Const(c) => format!("{c:#x}"),
        Bin(o, x, y) => format!("({} {} {})", term(a, x), match o { x86::tv_term::Op::Add => "+", x86::tv_term::Op::Sub => "-", x86::tv_term::Op::Mul => "*", x86::tv_term::Op::Mulh => "*h", x86::tv_term::Op::Div => "/", x86::tv_term::Op::And => "&", x86::tv_term::Op::Or => "|", x86::tv_term::Op::Xor => "^", x86::tv_term::Op::Shl => "<<", x86::tv_term::Op::Shr => ">>", x86::tv_term::Op::Lt => "<", x86::tv_term::Op::Slt => "<s", x86::tv_term::Op::Eq => "==" }, term(a, y)),
        Low(n, x) => format!("low{n}({})", term(a, x)),
        Load(n, x) => format!("[{}]{n}", term(a, x)),
        Can(w, x, n) => format!("can{}({}, {})", if w { "w" } else { "r" }, term(a, x), term(a, n)),
        Live(x, n) => format!("live({}, {})", term(a, x), term(a, n)),
    }
}

/// Blocks of MIR (`BODY`: `instance:block`, with commas between), to see what the walk refused.
#[test]
fn bodies() {
    let (Ok(bs), Some(In { m, .. })) = (std::env::var("BODY"), load()) else { return };
    for b in bs.split(',') {
        let (i, k) = b.split_once(':').unwrap();
        let (i, k): (usize, usize) = (i.parse().unwrap(), k.parse().unwrap());
        eprintln!("---- {b} of {}", String::from_utf8_lossy(&m.insts[i].name));
        let Some(bd) = &m.insts[i].body else { eprintln!("no body: {:?}", m.insts[i].kind); continue };
        for (j, l) in bd.locals.iter().enumerate() { eprintln!("  _{j}: {}", tidy(&m.tys.iter().find(|t| t.id == l.ty).map(|t| format!("{} {:?}", l.ty, t.kind)).unwrap_or_default())); }
        for s in &bd.blocks[k].statements { eprintln!("  {}", tidy(&format!("{:?}", s.kind))); }
        let t = &bd.blocks[k].terminator.kind;
        eprintln!("  {}", tidy(&format!("{t:?}")));
        callee(&m, t);
    }
}

fn callee(m: &ctmir::mir::MirCrate, t: &ctmir::mir::TerminatorKind) {
        if let ctmir::mir::TerminatorKind::Call { func: ctmir::mir::Operand::Constant(c), .. } = t {
            let ty = m.tys.iter().find(|t| t.id == c.const_.ty).map(|t| format!("{:?}", t.kind)).unwrap_or_default();
            let j = m.calls.iter().find(|r| r.fn_ty == c.const_.ty).and_then(|r| r.resolved).and_then(|r| m.insts.iter().position(|i| i.id == r));
            eprintln!("  calls {} {}", j.map(|j| format!("{j} {} {:?}", String::from_utf8_lossy(&m.insts[j].path), m.insts[j].kind)).unwrap_or_default(), ty.chars().take(300).collect::<String>());
        }
}

fn tidy(s: &str) -> String { s.replace("Place ", "").replace("projection: ", "").replace(" { span: ", "{").chars().take(400).collect() }

/// Which leaves of `ctmir` the blocks of the file's functions call, and how often (`LEAFS`).
#[test]
fn leaves() {
    let (Ok(_), Some(In { m, .. })) = (std::env::var("LEAFS"), load()) else { return };
    let mut n = BTreeMap::<String, usize>::new();
    for i in &m.insts {
        let Some(b) = &i.body else { continue };
        for k in &b.blocks {
            let ctmir::mir::TerminatorKind::Call { func: ctmir::mir::Operand::Constant(c), .. } = &k.terminator.kind else { continue };
            let Some(ctmir::mir::TyKind::RigidTy(ctmir::mir::RigidTy::FnDef(d, g))) = m.tys.iter().find(|t| t.id == c.const_.ty).map(|t| &t.kind) else { continue };
            let Some(j) = m.calls.iter().find(|c| c.def == *d && c.args == *g).and_then(|c| c.resolved).and_then(|r| m.insts.iter().position(|i| i.id == r)) else { *n.entry("unresolved".into()).or_default() += 1; continue };
            if let Some(l) = ctmir::sem_eff_xl::x_leaf_of(&m.insts[j]) { let _ = l; *n.entry(String::from_utf8_lossy(&m.insts[j].path).into_owned() + " " + &String::from_utf8_lossy(&m.insts[j].krate)).or_default() += 1; }
        }
    }
    let mut v: Vec<_> = n.into_iter().collect();
    v.sort_by_key(|x| std::cmp::Reverse(x.1));
    for (k, c) in v { eprintln!("  {c} {k}"); }
}

/// How many registers the arguments of each function take by rustc's convention, and its locals' types (`ARGS`).
#[test]
fn arguments() {
    let (Ok(_), Some(In { m, img, ss, .. })) = (std::env::var("ARGS"), load()) else { return };
    let Ready { z, .. } = ready(&m, &img, &ss);
    for s in &ss {
        let Some(b) = s.inst.and_then(|i| m.insts[i].body.as_ref()) else { continue };
        let r = matches!(travel(&z, b.locals[0].ty), Some(None)) as usize;
        let v: Vec<_> = (1..=b.arg_count).map(|k| match travel(&z, b.locals[k].ty) { Some(Some(p)) => p.len().to_string(), Some(None) => "m".into(), None => "?".into() }).collect();
        eprintln!("ARG {:x} {} {} {r} {}", s.at, s.size, s.inst.unwrap(), v.join(","));
    }
}
