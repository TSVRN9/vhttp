//! The executable twin of `sem_eff`, part six: system calls (`sem_eff_sys`), answered from the environment's script.
#![allow(unused_variables)] // some are read by proofs only
#[cfg(verus_keep_ghost)]
use crate::look::{lemma_find, lemma_find_spec};
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::*;
use crate::sem_eff_xb::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_xe::*;
use crate::sem_eff_xm::*;
use crate::sem_eff_xt::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::apart;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ exchanges and results

pub struct XCall { pub nr: u64, pub args: Vec<u64>, pub sent: Vec<u8> }

pub open spec fn vcall(c: XCall) -> IoCall { IoCall { nr: c.nr, args: c.args@, sent: c.sent@ } }

pub open spec fn vret(r: XRet) -> IoRet { IoRet { ret: r.ret, got: r.got@ } }

pub open spec fn vio(s: Seq<(XCall, XRet)>) -> Io { Seq::new(s.len(), |i: int| (vcall(s[i].0), vret(s[i].1))) }

/// What a leaf call gives: the bytes of its result, or the end of the process.
pub enum XL { Val(Vec<XB>), Exit }

pub open spec fn r_l(r: X<XL>, mem: Mem, io: Io, s: LRes) -> bool {
    match r { Ok(XL::Val(bs)) => s == LRes::Val(mem, io, vbs(bs@)), Ok(XL::Exit) => s == LRes::Exit(io), Err(Halt::E(e)) => s == LRes::Err(e), Err(Halt::Gave) => true }
}

/// The kernel's answer.
fn x_answer(env: &XEnv, io: &Vec<(XCall, XRet)>, c: &XCall) -> (r: XRet)
    ensures vret(r) == (ev(*env).io)(vio(io@), vcall(*c)),
{
    let k = io.len();
    if k < env.script.len() {
        let got = env.script[k].got.clone();
        proof { assert(got@ =~= env.script@[k as int].got@); }
        XRet { ret: env.script[k].ret, got }
    } else {
        let got: Vec<u8> = Vec::new();
        proof { assert(got@ =~= seq![]); }
        if (c.nr == 1 || c.nr == 44) && c.args.len() >= 2 { XRet { ret: c.args[1], got } } else { XRet { ret: 0xffff_ffff_ffff_ffda, got } }
    }
}

/// `num_arg`.
pub fn x_num_arg(v: &XEV) -> (r: X<u64>)
    ensures match r { Ok(n) => num_arg(vev(*v)) == Ok::<nat, Er>(n as nat), Err(h) => herr(h, num_arg(vev(*v))) },
{
    if v.bs.len() > 16 { return Err(Halt::Gave); }
    proof { assert(vbs(v.bs@).subrange(0, v.bs@.len() as int) =~= vbs(v.bs@)); }
    match x_dec(&v.bs, 0, v.bs.len()) { Some(n) => if n > 0xffff_ffff_ffff_ffff { Err(Halt::Gave) } else { Ok(n as u64) }, None => ub(Uk::Invalid) }
}

// ------------------------------------------------------------------ memory by address

/// `holds`, of object `i`.
fn x_holds(mem: &XMem, i: usize, a: u64, n: u64, w: bool) -> (r: bool)
    requires mem_ok(*mem), i < mem.objs@.len(),
    ensures r == holds(mem.g@.objs[i as int], a as nat, n as nat, w), r ==> mem.objs@[i as int] is Some && mem.g@.objs[i as int] == vobj(*mem.objs@[i as int]->Some_0),
{
    proof { assert(obj_ok(mem.objs@[i as int], mem.g@.objs[i as int], mem.strict, mem.g@.log, i as int)); }
    match &mem.objs[i] {
        Some(o) => o.addr <= a && a as u128 + n as u128 <= o.addr as u128 + o.bytes.len() as u128 && (!w || o.wr),
        None => false,
    }
}

pub fn x_obj_at(mem: &XMem, a: u64, n: u64, w: bool) -> (r: Option<usize>)
    requires mem_ok(*mem),
    ensures match r {
        Some(k) => obj_at(mem.g@, a as nat, n as nat, w) == Some(k as nat) && k < mem.objs@.len() && holds(mem.g@.objs[k as int], a as nat, n as nat, w)
            && mem.objs@[k as int] is Some && mem.g@.objs[k as int] == vobj(*mem.objs@[k as int]->Some_0),
        None => obj_at(mem.g@, a as nat, n as nat, w) is None,
    },
{
    let ghost p = |o: Obj| holds(o, a as nat, n as nat, w);
    let mut i: usize = 0;
    while i < mem.objs.len()
        invariant i <= mem.objs@.len(), mem_ok(*mem), p == (|o: Obj| holds(o, a as nat, n as nat, w)), forall|j: int| 0 <= j < i ==> !p(#[trigger] mem.g@.objs[j]),
        decreases mem.objs.len() - i,
    {
        if x_holds(mem, i, a, n, w) { proof { lemma_find(mem.g@.objs, p, i as nat); } return Some(i); }
        i += 1;
    }
    proof { lemma_find(mem.g@.objs, p, i as nat); }
    None
}

pub fn x_can_w(mem: &XMem, a: u64, n: u64) -> (r: bool)
    requires mem_ok(*mem),
    ensures r == can_w(mem.g@, a as nat, n as nat),
{
    n == 0 || x_obj_at(mem, a, n, true).is_some()
}

pub open spec fn vob(o: Option<Vec<u8>>) -> Option<Seq<u8>> { match o { Some(v) => Some(v@), None => None } }

#[verifier::loop_isolation(false)]
pub fn x_kread(mem: &XMem, a: u64, n: u64) -> (r: Option<Vec<u8>>)
    requires mem_ok(*mem),
    ensures vob(r) == kread(mem.g@, a as nat, n as nat), r matches Some(v) ==> v@.len() == n,
{
    let mut out: Vec<u8> = Vec::new();
    if n == 0 { proof { assert(out@ =~= seq![]); } return Some(out); }
    let k = match x_obj_at(mem, a, n, false) { Some(k) => k, None => return None };
    let o = match &mem.objs[k] { Some(o) => o, None => return None };
    let _ = o.bytes.len();
    let off = (a - o.addr) as usize;
    let n = n as usize;
    let ghost bs = vbs(o.bytes@).subrange(off as int, off + n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, off + n <= o.bytes@.len() <= usize::MAX, bs == vbs(o.bytes@).subrange(off as int, off + n), out@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] bs[j]) is By && out@[j] == bs[j]->By_0,
        decreases n - i,
    {
        proof { assert(bs[i as int] == vb(o.bytes@[off + i])); }
        match &o.bytes[off + i] { XB::By(x, _) => out.push(*x), XB::Un => { proof { assert(!(bs[i as int] is By)); } return None; } }
        i += 1;
    }
    proof { assert(out@ =~= Seq::new(n as nat, |i: int| bs[i]->By_0)); }
    Some(out)
}

/// `kwrite` of `got[at..at + k]`.
pub fn x_kwrite(mem: &mut XMem, a: u64, n: u64, got: &Vec<u8>, at: usize, k: usize) -> (r: X<()>)
    requires mem_ok(*old(mem)), log_ok(old(mem).g@.log), at + k <= got@.len(),
    ensures mem_ok(*final(mem)), log_ok(final(mem).g@.log), final(mem).strict == old(mem).strict, r matches Err(h) ==> h is Gave,
        r is Ok ==> final(mem).g@ == kwrite(old(mem).g@, a as nat, n as nat, got@.subrange(at as int, at + k)),
{
    if n == 0 { return Ok(()); }
    let i = match x_obj_at(mem, a, n, true) { Some(i) => i, None => return Ok(()) };
    let (ad, len) = match &mem.objs[i] { Some(o) => (o.addr, o.bytes.len()), None => return Err(Halt::Gave) };
    let off = (a - ad) as usize;
    let n = n as usize;
    let ghost s = got@.subrange(at as int, at + k);
    let mut bs: Vec<XB> = Vec::with_capacity(n);
    let mut j: usize = 0;
    let _ = got.len();
    while j < n
        invariant j <= n, bs@.len() == j, at + k <= got@.len() <= usize::MAX, s == got@.subrange(at as int, at + k), forall|q: int| 0 <= q < j ==> vb(#[trigger] bs@[q]) == if q < s.len() { AB::By(s[q], None) } else { AB::Un },
        decreases n - j,
    {
        bs.push(if j < k { XB::By(got[at + j], None) } else { XB::Un });
        j += 1;
    }
    proof { assert(vbs(bs@) =~= Seq::new(n as nat, |q: int| if q < s.len() { AB::By(s[q], None) } else { AB::Un })); }
    x_put(mem, i, off, &bs)
}

/// `le4` of four bytes from `at`.
fn x_le4(s: &Vec<u8>, at: usize) -> (r: u64)
    requires at + 4 <= s@.len(),
    ensures r as nat == le4(s@.subrange(at as int, at + 4)), r <= 0xffff_ffff,
{
    let _ = s.len();
    s[at] as u64 + 256 * s[at + 1] as u64 + 65536 * s[at + 2] as u64 + 16777216 * s[at + 3] as u64
}

/// The string at `a`, when only one object holds its first byte.
fn x_cstr(mem: &XMem, a: u64) -> (r: X<Vec<u8>>)
    requires mem_ok(*mem),
    ensures r matches Err(h) ==> h is Gave,
        r matches Ok(s) ==> (exists|n: nat| cstr(mem.g@, a as nat, n)) && kread(mem.g@, a as nat, choose|n: nat| cstr(mem.g@, a as nat, n)) == Some(s@),
{
    let k = match x_obj_at(mem, a, 1, false) { Some(k) => k, None => return Err(Halt::Gave) };
    let mut i: usize = k + 1;
    while i < mem.objs.len()
        invariant k < i <= mem.objs@.len(), mem_ok(*mem), forall|j: int| k < j < i ==> !holds(#[trigger] mem.g@.objs[j], a as nat, 1, false),
        decreases mem.objs.len() - i,
    {
        if x_holds(mem, i, a, 1, false) { return Err(Halt::Gave); }
        i += 1;
    }
    let mut n: u64 = 0;
    while n < 4095
        invariant mem_ok(*mem), n <= 4095,
        decreases 4095 - n,
    {
        match x_kread(mem, a, n + 1) { Some(s) => if s[n as usize] == 0 { break; }, None => return Err(Halt::Gave) }
        n += 1;
    }
    let s = match x_kread(mem, a, n + 1) { Some(s) => s, None => return Err(Halt::Gave) };
    if s[n as usize] != 0 { return Err(Halt::Gave); }
    let mut j: usize = 0;
    while j < n as usize
        invariant j <= n, s@.len() == n + 1, forall|q: int| 0 <= q < j ==> s@[q] != 0,
        decreases n - j,
    {
        if s[j] == 0 { return Err(Halt::Gave); }
        j += 1;
    }
    let t = match x_kread(mem, a, n) { Some(t) => t, None => return Err(Halt::Gave) };
    proof {
        let (g, ad) = (mem.g@, a as nat);
        assert(cstr(g, ad, n as nat));
        let c = choose|n: nat| cstr(g, ad, n);
        assert(cstr(g, ad, c));
        lemma_holder(g, ad, k as nat, (n + 1) as nat);
        lemma_holder(g, ad, k as nat, c + 1);
        let u = kread(g, ad, c + 1)->Some_0;
        let o = g.objs[k as int];
        let (x, y) = (o.bytes.subrange(ad - o.addr, ad - o.addr + n + 1), o.bytes.subrange(ad - o.addr, ad - o.addr + c + 1));
        if c < n { assert(x[c as int] == y[c as int]); assert(s@[c as int] == u[c as int]); }
        if n < c { assert(x[n as int] == y[n as int]); assert(s@[n as int] == u[n as int]); }
    }
    Ok(t)
}

/// The one object that holds the byte at `a` holds every range from `a` that has a holder.
proof fn lemma_holder(mem: Mem, a: nat, k: nat, n: nat)
    requires n > 0, k < mem.objs.len(), obj_at(mem, a, 1, false) == Some(k), forall|j: int| k < j < mem.objs.len() ==> !holds(#[trigger] mem.objs[j], a, 1, false),
        kread(mem, a, n) is Some,
    ensures obj_at(mem, a, n, false) == Some(k), holds(mem.objs[k as int], a, n, false),
{
    broadcast use lemma_find_spec;
    let i = obj_at(mem, a, n, false)->Some_0;
    assert(holds(mem.objs[i as int], a, n, false));
    assert(holds(mem.objs[i as int], a, 1, false));
}

// ------------------------------------------------------------------ the rows

pub struct XSCall { pub args: Vec<u64>, pub sent: Vec<u8>, pub outs: Vec<(u64, u64)> }

pub open spec fn vouts(s: Seq<(u64, u64)>) -> Seq<(nat, nat)> { Seq::new(s.len(), |i: int| (s[i].0 as nat, s[i].1 as nat)) }

pub open spec fn vsc(c: XSCall) -> SCall { SCall { args: c.args@, sent: c.sent@, outs: vouts(c.outs@) } }

pub open spec fn vnats(s: Seq<u64>) -> Seq<nat> { Seq::new(s.len(), |i: int| s[i] as nat) }

fn lo(x: u64) -> (r: u64)
    ensures r as nat == low32(x as nat), r <= 0xffff_ffff, u(low32(x as nat)) == r,
{
    x % 0x1_0000_0000
}

fn w1(a: u64) -> (r: Vec<u64>) ensures r@ == seq![a], { let mut v = Vec::new(); v.push(a); proof { assert(v@ =~= seq![a]); } v }

fn w2(a: u64, b: u64) -> (r: Vec<u64>) ensures r@ == seq![a, b], { let mut v = w1(a); v.push(b); proof { assert(v@ =~= seq![a, b]); } v }

fn w3(a: u64, b: u64, c: u64) -> (r: Vec<u64>) ensures r@ == seq![a, b, c], { let mut v = w2(a, b); v.push(c); proof { assert(v@ =~= seq![a, b, c]); } v }

fn w4(a: u64, b: u64, c: u64, d: u64) -> (r: Vec<u64>) ensures r@ == seq![a, b, c, d], { let mut v = w3(a, b, c); v.push(d); proof { assert(v@ =~= seq![a, b, c, d]); } v }

fn b0() -> (r: Vec<u8>) ensures r@ == Seq::<u8>::empty(), { Vec::new() }

fn o0() -> (r: Vec<(u64, u64)>) ensures vouts(r@) == Seq::<(nat, nat)>::empty(), { let v = Vec::new(); proof { assert(vouts(v@) =~= seq![]); } v }

fn o1(a: u64, n: u64) -> (r: Vec<(u64, u64)>)
    ensures vouts(r@) == seq![(a as nat, n as nat)], r@ == seq![(a, n)],
{
    let mut v = Vec::new();
    v.push((a, n));
    proof { assert(vouts(v@) =~= seq![(a as nat, n as nat)]); assert(v@ =~= seq![(a, n)]); }
    v
}

fn cat8(mut a: Vec<u8>, mut b: Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == a@ + b@,
{
    a.append(&mut b);
    a
}

fn x_outs_apart(o: &Vec<(u64, u64)>) -> (r: bool)
    ensures r == outs_apart(vouts(o@)),
{
    let ghost s = vouts(o@);
    let mut i: usize = 0;
    while i < o.len()
        invariant i <= o@.len(), s == vouts(o@), forall|p: int, q: int| 0 <= p < i && p < q < s.len() ==> (#[trigger] s[p]).1 == 0 || (#[trigger] s[q]).1 == 0 || apart(s[p].0, s[p].1, s[q].0, s[q].1),
        decreases o.len() - i,
    {
        let mut j: usize = i + 1;
        let (a, n) = o[i];
        while j < o.len()
            invariant i < j <= o@.len(), s == vouts(o@), (a, n) == o@[i as int], forall|q: int| i < q < j ==> s[i as int].1 == 0 || (#[trigger] s[q]).1 == 0 || apart(s[i as int].0, s[i as int].1, s[q].0, s[q].1),
            decreases o.len() - j,
        {
            let (b, k) = o[j];
            if !(n == 0 || k == 0 || a as u128 + n as u128 <= b as u128 || b as u128 + k as u128 <= a as u128) {
                proof { assert(s[i as int] == (a as nat, n as nat) && s[j as int] == (b as nat, k as nat)); }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

pub open spec fn r_sc(r: Option<XSCall>, s: Option<SCall>) -> bool { match r { Some(c) => s == Some(vsc(c)), None => s is None } }

fn x_scall_out(mem: &XMem, args: Vec<u64>, a: u64, n: u64) -> (r: Option<XSCall>)
    requires mem_ok(*mem),
    ensures r_sc(r, if can_w(mem.g@, a as nat, n as nat) { Some(SCall { args: args@, sent: seq![], outs: seq![(a as nat, n as nat)] }) } else { None }),
{
    if x_can_w(mem, a, n) { Some(XSCall { args, sent: b0(), outs: o1(a, n) }) } else { None }
}

fn x_scall_in(mem: &XMem, args: Vec<u64>, a: u64, n: u64) -> (r: Option<XSCall>)
    requires mem_ok(*mem),
    ensures r_sc(r, match kread(mem.g@, a as nat, n as nat) { Some(s) => Some(SCall { args: args@, sent: s, outs: seq![] }), None => None }),
{
    match x_kread(mem, a, n) { Some(sent) => Some(XSCall { args, sent, outs: o0() }), None => None }
}

fn x_recvfrom(mem: &XMem, a: &Vec<u64>) -> (r: Option<XSCall>)
    requires mem_ok(*mem), a@.len() == 6,
    ensures r_sc(r, scall(mem.g@, nr_recvfrom(), vnats(a@))),
{
    let c = match x_kread(mem, a[5], 4) { Some(c) => c, None => return None };
    proof { assert(c@.subrange(0, 4) =~= c@); }
    let cap = x_le4(&c, 0);
    let mut outs = o1(a[1], a[2]);
    outs.push((a[5], 4));
    outs.push((a[4], cap));
    proof { assert(vouts(outs@) =~= seq![(a@[1] as nat, a@[2] as nat), (a@[5] as nat, 4), (a@[4] as nat, cap as nat)]); }
    if x_can_w(mem, a[1], a[2]) && lo(a[3]) == 0 && a[4] != 0 && a[5] != 0 && x_can_w(mem, a[5], 4) && x_can_w(mem, a[4], cap) && x_outs_apart(&outs) {
        Some(XSCall { args: w4(lo(a[0]), a[2], lo(a[3]), cap), sent: b0(), outs })
    } else { None }
}

fn x_ppoll(mem: &XMem, a: &Vec<u64>) -> (r: Option<XSCall>)
    requires mem_ok(*mem), a@.len() == 6,
    ensures r_sc(r, scall(mem.g@, nr_ppoll(), vnats(a@))),
{
    let t: u64 = if a[2] == 0 { 0 } else { 16 };
    let n = lo(a[1]) * 8;
    let mut outs = o1(a[0], n);
    outs.push((a[2], t));
    proof { assert(vouts(outs@) =~= seq![(a@[0] as nat, n as nat), (a@[2] as nat, t as nat)]); }
    match (x_kread(mem, a[0], n), x_kread(mem, a[2], t)) {
        (Some(s), Some(w)) => if x_can_w(mem, a[0], n) && x_can_w(mem, a[2], t) && a[3] == 0 && x_outs_apart(&outs) {
            Some(XSCall { args: w2(lo(a[1]), if a[2] == 0 { 0 } else { 1 }), sent: cat8(s, w), outs })
        } else { None },
        _ => None,
    }
}

fn x_sendto(mem: &XMem, a: &Vec<u64>) -> (r: Option<XSCall>)
    requires mem_ok(*mem), a@.len() == 6,
    ensures r_sc(r, scall(mem.g@, nr_sendto(), vnats(a@))),
{
    match (x_kread(mem, a[1], a[2]), x_kread(mem, a[4], lo(a[5]))) {
        (Some(s), Some(t)) => if lo(a[3]) == 0 || lo(a[3]) == 0x4000 { Some(XSCall { args: w4(lo(a[0]), a[2], lo(a[3]), lo(a[5])), sent: cat8(s, t), outs: o0() }) } else { None },
        _ => None,
    }
}

fn x_openat(mem: &XMem, a: &Vec<u64>) -> (r: X<Option<XSCall>>)
    requires mem_ok(*mem), a@.len() == 6,
    ensures r matches Err(h) ==> h is Gave, r matches Ok(c) ==> r_sc(c, scall(mem.g@, nr_openat(), vnats(a@))),
{
    if !(lo(a[2]) == 0 || lo(a[2]) == 0x8_0000) { return Ok(None); }
    let sent = x_cstr(mem, a[1])?;
    Ok(Some(XSCall { args: w2(lo(a[0]), lo(a[2])), sent, outs: o0() }))
}

/// `scall`; a path is only read when one object holds its first byte.
pub fn x_scall(mem: &XMem, nr: u64, a: &Vec<u64>) -> (r: X<Option<XSCall>>)
    requires mem_ok(*mem), a@.len() == 6,
    ensures r matches Err(h) ==> h is Gave, r matches Ok(c) ==> r_sc(c, scall(mem.g@, nr as nat, vnats(a@))),
{
    Ok(match nr {
        0 => x_scall_out(mem, w2(lo(a[0]), a[2]), a[1], a[2]),
        1 => x_scall_in(mem, w2(lo(a[0]), a[2]), a[1], a[2]),
        3 | 231 => Some(XSCall { args: w1(lo(a[0])), sent: b0(), outs: o0() }),
        5 => x_scall_out(mem, w1(lo(a[0])), a[1], 144),
        228 => x_scall_out(mem, w1(lo(a[0])), a[1], 16),
        41 => Some(XSCall { args: w3(lo(a[0]), lo(a[1]), lo(a[2])), sent: b0(), outs: o0() }),
        49 => x_scall_in(mem, w2(lo(a[0]), lo(a[2])), a[1], lo(a[2])),
        54 => x_scall_in(mem, w4(lo(a[0]), lo(a[1]), lo(a[2]), lo(a[4])), a[3], lo(a[4])),
        44 => x_sendto(mem, a),
        45 => x_recvfrom(mem, a),
        257 => return x_openat(mem, a),
        271 => x_ppoll(mem, a),
        318 => x_scall_out(mem, w2(a[1], lo(a[2])), a[0], a[1]),
        _ => None,
    })
}

// ------------------------------------------------------------------ the result

pub open spec fn von(o: Option<Vec<u64>>) -> Option<Seq<nat>> { match o { Some(v) => Some(vnats(v@)), None => None } }

fn x_delivered(nr: u64, outs: &Vec<(u64, u64)>, r: &XRet) -> (o: Option<Vec<u64>>)
    requires nr == 45 ==> outs@.len() == 3,
    ensures von(o) == delivered(nr as nat, vouts(outs@), vret(*r)),
{
    let e = r.ret >= 0xffff_ffff_ffff_f001;
    if !e && (nr == 0 || nr == 318) { let v = w1(r.ret); proof { assert(vnats(v@) =~= seq![r.ret as nat]); } return Some(v); }
    if !e && nr == 45 {
        let n = r.got.len();
        if n < 4 || r.ret > (n - 4) as u64 { return None; }
        let l = x_le4(&r.got, r.ret as usize);
        let v = w3(r.ret, 4, if l <= outs[2].1 { l } else { outs[2].1 });
        proof { assert(vnats(v@) =~= seq![r.ret as nat, 4, if l <= outs@[2].1 { l as nat } else { outs@[2].1 as nat }]); }
        return Some(v);
    }
    let mut v: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < outs.len()
        invariant i <= outs@.len(), v@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] v@[j] == if e { 0 } else { outs@[j].1 },
        decreases outs.len() - i,
    {
        v.push(if e { 0 } else { outs[i].1 });
        i += 1;
    }
    proof { assert(vnats(v@) =~= if e { Seq::new(outs@.len(), |_i: int| 0nat) } else { Seq::new(outs@.len(), |i: int| vouts(outs@)[i].1) }); }
    Some(v)
}

fn x_ret_ok(nr: u64, a: &Vec<u64>, r: u64) -> (b: bool)
    requires a@.len() == 6,
    ensures b == ret_ok(nr as nat, vnats(a@), r as nat),
{
    r >= 0xffff_ffff_ffff_f001 || if nr == 0 || nr == 1 || nr == 44 || nr == 45 { r <= a[2] }
    else if nr == 318 { r <= a[1] }
    else if nr == 271 { r <= lo(a[1]) }
    else if nr == 257 || nr == 41 { r <= 0x7fff_ffff }
    else { r == 0 }
}

/// `total`, below `2^64`.
fn x_total(ns: &Vec<u64>) -> (r: Option<u64>)
    ensures r matches Some(t) ==> t as nat == total(vnats(ns@), ns@.len()),
{
    let mut t: u64 = 0;
    let mut k: usize = 0;
    while k < ns.len()
        invariant k <= ns@.len(), t as nat == total(vnats(ns@), k as nat),
        decreases ns.len() - k,
    {
        t = match t.checked_add(ns[k]) { Some(t) => t, None => return None };
        k += 1;
    }
    Some(t)
}

proof fn lemma_total(ns: Seq<nat>, k: nat, n: nat)
    requires k <= n <= ns.len(),
    ensures total(ns, k) <= total(ns, n),
    decreases n - k,
{
    if k < n { lemma_total(ns, k, (n - 1) as nat); }
}

fn x_write_outs(mem: &mut XMem, outs: &Vec<(u64, u64)>, ns: &Vec<u64>, got: &Vec<u8>) -> (r: X<()>)
    requires mem_ok(*old(mem)), log_ok(old(mem).g@.log), ns@.len() == outs@.len(), got@.len() == total(vnats(ns@), ns@.len()),
    ensures mem_ok(*final(mem)), log_ok(final(mem).g@.log), final(mem).strict == old(mem).strict, r matches Err(h) ==> h is Gave,
        r is Ok ==> final(mem).g@ == write_outs(old(mem).g@, vouts(outs@), vnats(ns@), got@, ns@.len()),
{
    let ghost m0 = mem.g@;
    let mut at: usize = 0;
    let mut k: usize = 0;
    let _ = got.len();
    while k < ns.len()
        invariant k <= ns@.len(), ns@.len() == outs@.len(), got@.len() <= usize::MAX, got@.len() == total(vnats(ns@), ns@.len()), at as nat == total(vnats(ns@), k as nat),
            mem_ok(*mem), log_ok(mem.g@.log), mem.strict == old(mem).strict, mem.g@ == write_outs(m0, vouts(outs@), vnats(ns@), got@, k as nat),
        decreases ns.len() - k,
    {
        proof { lemma_total(vnats(ns@), (k + 1) as nat, ns@.len()); }
        let n = ns[k] as usize;
        x_kwrite(mem, outs[k].0, outs[k].1, got, at, n)?;
        at += n;
        k += 1;
    }
    Ok(())
}

/// **One system call.**
#[verifier::loop_isolation(false)]
pub open spec fn vbufs(s: Seq<(usize, u64)>) -> Seq<(nat, nat)> { Seq::new(s.len(), |i: int| (s[i].0 as nat, s[i].1 as nat)) }

fn b1(i: usize, n: u64) -> (r: Vec<(usize, u64)>) ensures vbufs(r@) == seq![(i as nat, n as nat)], r@ == seq![(i, n)], { let mut v = Vec::new(); v.push((i, n)); proof { assert(vbufs(v@) =~= seq![(i as nat, n as nat)]); } v }

fn b2(i: usize, n: u64, j: usize, k: u64) -> (r: Vec<(usize, u64)>)
    ensures vbufs(r@) == seq![(i as nat, n as nat), (j as nat, k as nat)], r@ == seq![(i, n), (j, k)],
{
    let mut v = Vec::new();
    v.push((i, n));
    v.push((j, k));
    proof { assert(vbufs(v@) =~= seq![(i as nat, n as nat), (j as nat, k as nat)]); }
    v
}

fn x_bufs(mem: &XMem, nr: u64, a: &Vec<u64>) -> (r: Vec<(usize, u64)>)
    requires mem_ok(*mem), a@.len() == 6,
    ensures vbufs(r@) == bufs(mem.g@, nr as nat, vnats(a@)), forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).0 < 6,
{
    let ghost g = vnats(a@);
    proof { assert(forall|i: int| 0 <= i < 6 ==> #[trigger] g[i] == a@[i] as nat); }
    let r = if nr == 0 || nr == 1 { b1(1, a[2]) }
    else if nr == 5 { b1(1, 144) }
    else if nr == 228 { b1(1, 16) }
    else if nr == 49 { b1(1, lo(a[2])) }
    else if nr == 54 { b1(3, lo(a[4])) }
    else if nr == 44 { b2(1, a[2], 4, lo(a[5])) }
    else if nr == 45 {
        let c = match x_kread(mem, a[5], 4) { Some(c) => x_le4(&c, 0), None => 0 };
        let mut v = b2(1, a[2], 4, c);
        let ghost v0 = v@;
        v.push((5, 4));
        proof { assert(vbufs(v@) =~= vbufs(v0).push((5nat, 4nat))); assert(vbufs(v@) =~= seq![(1nat, g[2]), (4nat, c as nat), (5nat, 4nat)]); }
        v
    } else if nr == 257 { b1(1, 1) }
    else if nr == 271 { b2(0, lo(a[1]) * 8, 2, if a[2] == 0 { 0 } else { 16 }) }
    else if nr == 318 { b1(0, a[1]) }
    else { let v = Vec::new(); proof { assert(vbufs(v@) =~= seq![]); } v };
    r
}

/// `names`.
fn x_names(mem: &XMem, v: &XEV, n: u64) -> (r: bool)
    requires mem_ok(*mem),
    ensures r == names(mem.g@, vev(*v), n as nat),
{
    match x_dec_pv_all(&v.bs) {
        Some(p) => match p.prov { Some(XProv::Obj { id, .. }) => (id as usize) < mem.objs.len() && x_holds(mem, id as usize, p.addr, n, false), _ => false },
        None => false,
    }
}

fn x_named(mem: &XMem, nr: u64, a: &Vec<u64>, vs: &Vec<XEV>) -> (r: bool)
    requires mem_ok(*mem), a@.len() == 6, vs@.len() == 7,
    ensures r == named(mem.g@, nr as nat, vnats(a@), vevs(vs@)),
{
    let b = x_bufs(mem, nr, a);
    let ghost g = bufs(mem.g@, nr as nat, vnats(a@));
    let mut i: usize = 0;
    while i < b.len()
        invariant i <= b@.len(), mem_ok(*mem), vs@.len() == 7, g == vbufs(b@), g == bufs(mem.g@, nr as nat, vnats(a@)), forall|j: int| 0 <= j < b@.len() ==> (#[trigger] b@[j]).0 < 6,
            forall|j: int| 0 <= j < i && (#[trigger] g[j]).1 > 0 ==> names(mem.g@, vevs(vs@)[g[j].0 as int + 1], g[j].1),
        decreases b.len() - i,
    {
        let (k, n) = b[i];
        proof { assert(g[i as int] == (k as nat, n as nat)); assert(vevs(vs@)[k + 1] == vev(vs@[k + 1])); }
        if n > 0 && !x_names(mem, &vs[k + 1], n) { return false; }
        i += 1;
    }
    true
}

/// The seven arguments as numbers.
fn x_args(vs: &Vec<XEV>) -> (r: X<Vec<u64>>)
    requires vs@.len() == 7,
    ensures match r {
        Ok(a) => a@.len() == 7 && forall|j: int| 0 <= j < 7 ==> num_arg(#[trigger] vevs(vs@)[j]) == Ok::<nat, Er>(a@[j] as nat),
        Err(h) => h is Gave || h == Halt::E(Er::Ub(Uk::Invalid)) && exists|j: int| 0 <= j < 7 && num_arg(#[trigger] vevs(vs@)[j]) is Err,
    },
{
    let ghost s = vevs(vs@);
    let mut a: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < 7
        invariant i <= 7, vs@.len() == 7, s == vevs(vs@), a@.len() == i, forall|j: int| 0 <= j < i ==> num_arg(#[trigger] s[j]) == Ok::<nat, Er>(a@[j] as nat),
        decreases 7 - i,
    {
        proof { assert(s[i as int] == vev(vs@[i as int])); }
        match x_num_arg(&vs[i]) {
            Ok(n) => a.push(n),
            Err(Halt::Gave) => return Err(Halt::Gave),
            Err(Halt::E(_)) => { proof { assert(num_arg(s[i as int]) is Err); } return ub(Uk::Invalid); },
        }
        i += 1;
    }
    Ok(a)
}

pub fn x_sys_leaf(c: &Cx, mem: &mut XMem, io: &mut Vec<(XCall, XRet)>, vs: &Vec<XEV>) -> (r: X<XL>)
    requires st_ok(*c, *old(mem)), vs@.len() == 7,
    ensures st_ok(*c, *final(mem)), r_l(r, final(mem).g@, vio(final(io)@), sys_leaf(ev(c.env), old(mem).g@, vio(old(io)@), vevs(vs@))),
{
    let ghost s = vevs(vs@);
    let a = match x_args(vs) { Ok(a) => a, Err(h) => return Err(h) };
    let ghost a7 = a@;
    let nr = a[0];
    let mut a6: Vec<u64> = Vec::new();
    let mut i: usize = 1;
    while i < 7
        invariant 1 <= i <= 7, a@.len() == 7, a6@.len() == i - 1, forall|j: int| 0 <= j < i - 1 ==> #[trigger] a6@[j] == a@[j + 1],
        decreases 7 - i,
    {
        a6.push(a[i]);
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < 6 implies num_arg(#[trigger] s[j + 1]) == Ok::<nat, Er>(a6@[j] as nat) by {};
        assert(vnats(a6@) =~= Seq::new(6, |i: int| num_arg(s[i + 1])->Ok_0));
        assert(num_arg(s[0]) == Ok::<nat, Er>(nr as nat));
    }
    if nr == 9 { return Err(Halt::Gave); }
    if !x_named(mem, nr, &a6, vs) { return ub(Uk::Sys); }
    let z = match x_scall(mem, nr, &a6)? { Some(c) => c, None => return ub(Uk::Sys) };
    let (args, sent, outs) = (z.args, z.sent, z.outs);
    let q = XCall { nr, args, sent };
    let rt = x_answer(&c.env, io, &q);
    let ghost (h0, vq, vr) = (vio(io@), vcall(q), vret(rt));
    let mut res: X<XL> = Ok(XL::Exit);
    if nr != 231 {
        match x_delivered(nr, &outs, &rt) {
            Some(ns) => {
                let t = match x_total(&ns) { Some(t) => t, None => return Err(Halt::Gave) };
                if ns.len() != outs.len() { return Err(Halt::Gave); }
                if !x_ret_ok(nr, &a6, rt.ret) || rt.got.len() as u64 != t { return Err(Halt::E(Er::Env)); }
                x_write_outs(mem, &outs, &ns, &rt.got)?;
                res = Ok(XL::Val(x_enc(rt.ret as u128, 8, &None)));
            },
            None => return Err(Halt::E(Er::Env)),
        }
    }
    let ghost io0 = io@;
    io.push((q, rt));
    proof { assert(vio(io@) =~= h0.push((vq, vr))); }
    res
}

pub fn x_exit_leaf(c: &Cx, io: &mut Vec<(XCall, XRet)>, v: &XEV, Ghost(mem): Ghost<Mem>) -> (r: X<XL>)
    ensures r_l(r, mem, vio(final(io)@), exit_leaf(ev(c.env), vio(old(io)@), vev(*v))),
{
    let n = x_num_arg(v)?;
    let mut args: Vec<u64> = Vec::new();
    args.push(n % 0x1_0000_0000);
    let q = XCall { nr: 231, args, sent: Vec::new() };
    let rt = x_answer(&c.env, io, &q);
    let ghost (h0, vq, vr) = (vio(io@), vcall(q), vret(rt));
    proof { assert(vq.args =~= seq![u(low32(n as nat))]); assert(vq.sent =~= seq![]); }
    io.push((q, rt));
    proof { assert(vio(io@) =~= h0.push((vq, vr))); }
    Ok(XL::Exit)
}

} // verus!
