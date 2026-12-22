//! The executable twin of `sem_eff`, part two: memory and the environment.
//!
//! `XMem` holds the live objects and carries the spec's `Mem` as ghost state (`g`), tied to them by `mem_ok`. A dead object
//! keeps its index and nothing else. Under `strict` an object records for each byte the time of its last write, which
//! decides `unwritten` without the log.
//!
//! `XEnv` is one environment, `ev` its view: blocks and locals go past everything placed before (`pick`), at an odd multiple
//! of their alignment, so no address is aligned better than asked; the kernel answers from a script.
#![allow(unused_variables)] // some are read by proofs only
use crate::sem_eff::*;
use crate::sem_eff_xb::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::{apart, BShape, HUSZ};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the environment

pub struct XRet { pub ret: u64, pub got: Vec<u8> }

/// The addresses of the globals; the lowest address for locals and blocks; the largest block the allocator gives; the
/// kernel's first answers.
pub struct XEnv { pub globs: Vec<u64>, pub base: u64, pub lim: u64, pub script: Vec<XRet>, pub strict: bool, pub num: bool }

/// The end of the highest object.
pub open spec fn top(s: Seq<BShape>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else {
        let (t, e) = (top(s.drop_last()), s.last().addr + s.last().size);
        if t >= e { t } else { e }
    }
}

/// The first odd multiple of `al` past `b`.
pub open spec fn past(b: nat, al: nat) -> nat {
    let q = (b + al) as int / al as int;
    ((if q % 2 == 0 { q + 1 } else { q }) * al) as nat
}

pub open spec fn pick(base: u64, s: Seq<BShape>, n: nat, al: nat) -> Option<nat> {
    let b = if top(s) >= base { top(s) } else { base as nat };
    if al == 0 || past(b, al) + n > HUSZ { None } else { Some(past(b, al)) }
}

/// All past the last that `x_func` gives are one, so that every address is one a pointer can hold.
pub open spec fn fun_addr(i: InstanceId) -> nat { if i < 0x1000_0000 { 0x1_0000 + 16 * i as nat } else { 0x1_0000 } }

pub type InstanceId = usize;

/// The kernel's answer: the script's entry for this exchange; past the script, a write takes everything and any other call
/// fails (ENOSYS).
pub open spec fn answer(script: Seq<XRet>, h: Io, c: IoCall) -> IoRet {
    if h.len() < script.len() { IoRet { ret: script[h.len() as int].ret, got: script[h.len() as int].got@ } }
    else if (c.nr == 1 || c.nr == 44) && c.args.len() >= 2 { IoRet { ret: c.args[1], got: seq![] } }
    else { IoRet { ret: 0xffff_ffff_ffff_ffda, got: seq![] } }
}

/// The bytes at `p` as they are: with these a read gives the address, as without `EEnv::num`.
pub open spec fn own_nums(mem: Mem, p: PV) -> Seq<u8> {
    match target(mem, p, 0) { Some((id, off)) => crate::sem_eff_leaf::nums(mem.objs[id as int].bytes.skip(off as int)), None => seq![] }
}

pub open spec fn ev(x: XEnv) -> EEnv {
    EEnv {
        io: |h: Io, c: IoCall| answer(x.script@, h, c),
        // the twin gives up at an `mmap` (`x_sys_leaf`)
        map: |s: Seq<(nat, nat)>, n: nat| 0,
        heap: |s: Seq<BShape>, n: nat, al: nat| if n > x.lim { None } else { pick(x.base, s, n, al) },
        stack: |s: Seq<BShape>, n: nat, al: nat| pick(x.base, s, n, al),
        glob: |k: nat| if k < x.globs@.len() { x.globs@[k as int] as nat } else { 0 },
        func: |i: usize| fun_addr(i),
        cmp: |x: Seq<u8>, y: Seq<u8>| { let s = crate::sem_eff_leaf::cmp_bs(x, y, 0); if s == 0 { 0 } else if s > 0 { 1 } else { 0xffff_ffff } },
        strict: x.strict, num: if x.num { Some(|mem: Mem, p: PV| own_nums(mem, p)) } else { None },
    }
}

pub proof fn lemma_top(s: Seq<BShape>, i: int)
    requires 0 <= i < s.len(),
    ensures s[i].addr + s[i].size <= top(s),
    decreases s.len(),
{
    if i < s.len() - 1 { lemma_top(s.drop_last(), i); }
}

pub proof fn lemma_top_update(s: Seq<BShape>, i: int, b: BShape)
    requires 0 <= i < s.len(), b.addr == s[i].addr, b.size == s[i].size,
    ensures top(s.update(i, b)) == top(s),
    decreases s.len(),
{
    let u = s.update(i, b);
    if i < s.len() - 1 { lemma_top_update(s.drop_last(), i, b); assert(u.drop_last() =~= s.drop_last().update(i, b)); }
    else { assert(u.drop_last() =~= s.drop_last()); }
}

proof fn lemma_past(b: nat, al: nat)
    requires al > 0,
    ensures past(b, al) > b, past(b, al) % al == 0, past(b, al) <= b + 2 * al,
{
    let q = (b + al) as int / al as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((b + al) as int, al as int);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q, al as int);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q + 1, al as int);
    assert((q + 1) * al == q * al + al) by (nonlinear_arith);
    assert(al * q == q * al) by (nonlinear_arith);
}

/// The chosen address has room.
pub proof fn lemma_pick(mem: Mem, base: u64, n: nat, al: nat)
    ensures pick(base, mshape(mem), n, al) matches Some(a) ==> room(mem, a, n, al),
{
    if al > 0 {
        let s = mshape(mem);
        let b = if top(s) >= base { top(s) } else { base as nat };
        lemma_past(b, al);
        assert forall|q: int| 0 <= q < mem.objs.len() implies past(b, al) >= (#[trigger] mem.objs[q]).addr + mem.objs[q].size by {
            lemma_top(s, q);
            assert(s[q] == oshape(mem.objs[q]));
        };
    }
}

pub fn x_pick(t: u64, base: u64, n: u64, al: u64) -> (r: Option<u64>)
    ensures forall|s: Seq<BShape>| top(s) == t ==> match r { Some(a) => #[trigger] pick(base, s, n as nat, al as nat) == Some(a as nat), None => pick(base, s, n as nat, al as nat) is None },
{
    if al == 0 { return None; }
    let b = if t >= base { t } else { base };
    let q = (b as u128 + al as u128) / al as u128;
    proof {
        lemma_past(b as nat, al as nat);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((b + al) as int, al as int);
        assert((q + 1) * al == q * al + al) by (nonlinear_arith);
        assert(al * q == q * al) by (nonlinear_arith);
        assert(q <= b + al) by { vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator((b + al) as int, 1, al as int); };
    }
    let a = (if q % 2 == 0 { q + 1 } else { q }) * al as u128;
    if a + n as u128 > 0xffff_ffff_ffff_ffff { None } else { Some(a as u64) }
}

// ------------------------------------------------------------------ memory

pub struct XObj { pub addr: u64, pub align: u64, pub kind: OKind, pub wr: bool, pub bytes: Vec<XB>, pub last: Vec<u32> }

/// `objs[i]` is object `i` if it is live, `adr[i]` its address in any case; `n` writes happened; no object ends past `top`.
pub struct XMem { pub objs: Vec<Option<Box<XObj>>>, pub adr: Vec<u64>, pub n: u32, pub top: u64, pub strict: bool, pub g: Ghost<Mem> }

pub open spec fn vobj(o: XObj) -> Obj {
    Obj { addr: o.addr as nat, size: o.bytes@.len(), align: o.align as nat, live: true, kind: o.kind, wr: o.wr, bytes: vbs(o.bytes@) }
}

pub open spec fn wr_at(w: Wr, id: nat, j: nat) -> bool { w.id == id && w.off <= j < w.off + w.n }

/// `last[j]` is one past the time of the last write to byte `j` of object `id`, 0 if there was none.
#[verifier::opaque]
pub open spec fn last_ok(log: Seq<Wr>, id: nat, last: Seq<u32>) -> bool {
    &&& forall|k: int| 0 <= k < log.len() ==> (#[trigger] log[k]).n > 0
    &&& forall|j: nat, k: int| j < last.len() && 0 <= k < log.len() && #[trigger] wr_at(log[k], id, j) ==> k < last[j as int]
    &&& forall|j: nat| j < last.len() && #[trigger] last[j as int] > 0 ==> last[j as int] <= log.len() && wr_at(log[last[j as int] - 1], id, j)
}

pub open spec fn obj_ok(o: Option<Box<XObj>>, g: Obj, strict: bool, log: Seq<Wr>, id: int) -> bool {
    match o { Some(o) => g == vobj(*o) && (strict ==> o.last@.len() == o.bytes@.len() && last_ok(log, id as nat, o.last@)), None => !g.live }
}

pub open spec fn mem_ok(x: XMem) -> bool {
    &&& x.objs@.len() == x.g@.objs.len() <= u32::MAX && x.adr@.len() == x.objs@.len()
    &&& forall|i: int| 0 <= i < x.adr@.len() ==> #[trigger] x.adr@[i] == x.g@.objs[i].addr
    &&& forall|i: int| 0 <= i < x.objs@.len() ==> #[trigger] obj_ok(x.objs@[i], x.g@.objs[i], x.strict, x.g@.log, i)
    &&& x.n == x.g@.log.len()
    &&& x.top == top(mshape(x.g@))
    &&& forall|k: int| 0 <= k < x.g@.log.len() ==> (#[trigger] x.g@.log[k]).id < x.objs@.len()
}

/// The memory without objects.
pub fn x_empty(strict: bool) -> (r: XMem)
    ensures mem_ok(r), r.g@ == (Mem { objs: seq![], log: seq![], maps: seq![] }), r.strict == strict,
{
    XMem { objs: Vec::new(), adr: Vec::new(), n: 0, top: 0, strict, g: Ghost(Mem { objs: seq![], log: seq![], maps: seq![] }) }
}

proof fn lemma_last_new(log: Seq<Wr>, id: nat, last: Seq<u32>)
    requires forall|k: int| 0 <= k < log.len() ==> (#[trigger] log[k]).id < id && log[k].n > 0, forall|j: int| 0 <= j < last.len() ==> last[j] == 0,
    ensures last_ok(log, id, last),
{
    reveal(last_ok);
}

fn zeros32(n: usize) -> (r: Vec<u32>)
    ensures r@.len() == n, forall|j: int| 0 <= j < n ==> r@[j] == 0,
{
    let mut r: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|j: int| 0 <= j < i ==> r@[j] == 0,
        decreases n - i,
    {
        r.push(0);
        i += 1;
    }
    r
}

/// The log's writes are not empty: from any object's `last_ok`, or an empty log.
pub open spec fn log_ok(log: Seq<Wr>) -> bool { forall|k: int| 0 <= k < log.len() ==> (#[trigger] log[k]).n > 0 }

/// The object `o` (`None`: the dead `d`) added under the next index.
pub fn x_add(mem: &mut XMem, addr: u64, align: u64, kind: OKind, wr: bool, bytes: Vec<XB>) -> (r: X<u32>)
    requires mem_ok(*old(mem)), log_ok(old(mem).g@.log), addr + bytes@.len() <= u64::MAX,
    ensures mem_ok(*final(mem)), final(mem).strict == old(mem).strict, r matches Err(h) ==> h is Gave,
        r matches Ok(id) ==> id == old(mem).g@.objs.len() && final(mem).g@ == (Mem {
            objs: old(mem).g@.objs.push(Obj { addr: addr as nat, size: bytes@.len(), align: align as nat, live: true, kind, wr, bytes: vbs(bytes@) }), ..old(mem).g@ }),
{
    let id = mem.objs.len();
    if id >= 0xffff_ffff { return Err(Halt::Gave); }
    let ghost g0 = mem.g@;
    let ghost x0 = *mem;
    let end = addr + bytes.len() as u64;
    let last = if mem.strict { zeros32(bytes.len()) } else { Vec::new() };
    let o = XObj { addr, align, kind, wr, bytes, last };
    let ghost ob = vobj(o);
    let ghost last_s = o.last@;
    mem.objs.push(Some(Box::new(o)));
    mem.adr.push(addr);
    if end > mem.top { mem.top = end; }
    mem.g = Ghost(Mem { objs: g0.objs.push(ob), ..g0 });
    proof {
        lemma_last_new(g0.log, id as nat, last_s);
        assert(mshape(mem.g@) =~= mshape(g0).push(oshape(ob)));
        assert(mshape(mem.g@).drop_last() =~= mshape(g0));
        assert forall|i: int| 0 <= i < mem.objs@.len() implies #[trigger] obj_ok(mem.objs@[i], mem.g@.objs[i], mem.strict, mem.g@.log, i) by {
            if i < id { assert(obj_ok(x0.objs@[i], g0.objs[i], x0.strict, g0.log, i)); }
        };
    }
    Ok(id as u32)
}

/// A dead object of no bytes at address 0 added.
pub fn x_add_dead(mem: &mut XMem, Ghost(d): Ghost<Obj>) -> (r: X<()>)
    requires mem_ok(*old(mem)), !d.live, d.addr == 0, d.size == 0,
    ensures mem_ok(*final(mem)), final(mem).strict == old(mem).strict, r matches Err(h) ==> h is Gave,
        r is Ok ==> final(mem).g@ == (Mem { objs: old(mem).g@.objs.push(d), ..old(mem).g@ }),
{
    let id = mem.objs.len();
    if id >= 0xffff_ffff { return Err(Halt::Gave); }
    let ghost g0 = mem.g@;
    let ghost x0 = *mem;
    mem.objs.push(None);
    mem.adr.push(0);
    mem.g = Ghost(Mem { objs: g0.objs.push(d), ..g0 });
    proof {
        assert(mshape(mem.g@) =~= mshape(g0).push(oshape(d)));
        assert(mshape(mem.g@).drop_last() =~= mshape(g0));
        assert forall|i: int| 0 <= i < mem.objs@.len() implies #[trigger] obj_ok(mem.objs@[i], mem.g@.objs[i], mem.strict, mem.g@.log, i) by {
            if i < id { assert(obj_ok(x0.objs@[i], g0.objs[i], x0.strict, g0.log, i)); }
        };
    }
    Ok(())
}

/// `new_obj` at the address `pick` gives.
pub fn x_new(mem: &mut XMem, base: u64, n: usize, al: u64, kind: OKind, bytes: Vec<XB>) -> (r: X<(u32, u64)>)
    requires mem_ok(*old(mem)), log_ok(old(mem).g@.log), bytes@.len() == n,
    ensures mem_ok(*final(mem)), final(mem).strict == old(mem).strict, ({
        let s = new_obj(old(mem).g@, pick(base, mshape(old(mem).g@), n as nat, al as nat), n as nat, al as nat, kind, vbs(bytes@));
        match r {
            Ok((id, a)) => s == Ok::<(nat, Mem), Er>((id as nat, final(mem).g@)) && pick(base, mshape(old(mem).g@), n as nat, al as nat) == Some(a as nat),
            Err(h) => herr(h, s),
        }
    }),
{
    proof { lemma_pick(mem.g@, base, n as nat, al as nat); }
    match x_pick(mem.top, base, n as u64, al) {
        Some(a) => match x_add(mem, a, al, kind, true, bytes) { Ok(id) => Ok((id, a)), Err(h) => Err(h) },
        None => Err(Halt::E(Er::Env)),
    }
}

/// `kill`.
pub fn x_kill(mem: &mut XMem, id: usize)
    requires mem_ok(*old(mem)),
    ensures mem_ok(*final(mem)), final(mem).g@ == kill(old(mem).g@, id as nat), final(mem).strict == old(mem).strict, final(mem).objs@.len() == old(mem).objs@.len(),
{
    if id >= mem.objs.len() { return; }
    let ghost x0 = *mem;
    let ghost g0 = mem.g@;
    mem.objs.set(id, None);
    mem.g = Ghost(kill(g0, id as nat));
    proof {
        let d = Obj { live: false, ..g0.objs[id as int] };
        assert(mshape(mem.g@) =~= mshape(g0).update(id as int, oshape(d)));
        lemma_top_update(mshape(g0), id as int, oshape(d));
        assert forall|i: int| 0 <= i < mem.objs@.len() implies #[trigger] obj_ok(mem.objs@[i], mem.g@.objs[i], mem.strict, mem.g@.log, i) by {
            assert(obj_ok(x0.objs@[i], g0.objs[i], x0.strict, g0.log, i));
        };
    }
}

/// `target`, for a pointer to a live object.
pub fn x_target(mem: &XMem, p: &XPV, n: u64) -> (r: Option<(u32, u64)>)
    requires mem_ok(*mem),
    ensures match r {
        Some((id, off)) => target(mem.g@, vpv(*p), n as nat) == Some((id as nat, off as nat)) && id < mem.objs@.len() && mem.objs@[id as int] is Some
            && mem.g@.objs[id as int] == vobj(*mem.objs@[id as int]->Some_0) && off + n <= mem.objs@[id as int]->Some_0.bytes@.len(),
        None => target(mem.g@, vpv(*p), n as nat) is None,
    },
{
    match &p.prov {
        Some(XProv::Obj { id, .. }) => {
            if *id as usize >= mem.objs.len() { return None; }
            proof { assert(obj_ok(mem.objs@[*id as int], mem.g@.objs[*id as int], mem.strict, mem.g@.log, *id as int)); }
            match &mem.objs[*id as usize] {
                Some(o) => if o.addr <= p.addr && p.addr as u128 + n as u128 <= o.addr as u128 + o.bytes.len() as u128 { Some((*id, p.addr - o.addr)) } else { None },
                None => None,
            }
        },
        _ => None,
    }
}

proof fn lemma_unwritten(log: Seq<Wr>, t: nat, id: nat, last: Seq<u32>, off: nat, n: nat)
    requires last_ok(log, id, last), off + n <= last.len(), n > 0,
    ensures unwritten(log, t, id, off, n) == (forall|j: int| off <= j < off + n ==> #[trigger] last[j] <= t),
{
    reveal(last_ok);
    if unwritten(log, t, id, off, n) {
        assert forall|j: int| off <= j < off + n implies #[trigger] last[j] <= t by {
            if last[j] > t { let k = last[j] - 1; assert(wr_at(log[k], id, j as nat)); assert(log[k].id != id || apart(log[k].off, log[k].n, off, n)); }
        };
    }
    if forall|j: int| off <= j < off + n ==> #[trigger] last[j] <= t {
        assert forall|k: int| t <= k < log.len() implies (#[trigger] log[k]).id != id || apart(log[k].off, log[k].n, off, n) by {
            if log[k].id == id && !apart(log[k].off, log[k].n, off, n) {
                let j = if log[k].off >= off { log[k].off } else { off };
                assert(wr_at(log[k], id, j));
                assert(last[j as int] <= t);
            }
        };
    }
}

/// `unwritten`, of `n > 0` bytes of a live object.
fn x_unwritten(o: &XObj, t: u32, off: usize, n: usize, Ghost(log): Ghost<Seq<Wr>>, Ghost(id): Ghost<nat>) -> (r: bool)
    requires last_ok(log, id, o.last@), off + n <= o.last@.len(), n > 0,
    ensures r == unwritten(log, t as nat, id, off as nat, n as nat),
{
    let l = o.last.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, l == o.last@.len(), off + n <= l, n > 0, last_ok(log, id, o.last@), forall|j: int| off <= j < off + i ==> #[trigger] o.last@[j] <= t,
        decreases n - i,
    {
        if o.last[off + i] > t { proof { lemma_unwritten(log, t as nat, id, o.last@, off as nat, n as nat); assert(o.last@[off + i] > t); } return false; }
        i += 1;
    }
    proof { lemma_unwritten(log, t as nat, id, o.last@, off as nat, n as nat); }
    true
}

/// `load` by position: where the bytes are. Zero bytes are nowhere: `(0, 0)`.
pub fn x_loc(strict: bool, mem: &XMem, p: &XPV, n: u64, al: u64) -> (r: X<(u32, usize)>)
    requires mem_ok(*mem), strict ==> mem.strict,
    ensures match r {
        Ok((id, off)) => if n == 0 { load(strict, mem.g@, vpv(*p), n as nat, al as nat) == Ok::<Seq<AB>, Er>(seq![]) } else {
            &&& id < mem.objs@.len() && mem.objs@[id as int] is Some && off + n <= mem.objs@[id as int]->Some_0.bytes@.len()
            &&& mem.g@.objs[id as int] == vobj(*mem.objs@[id as int]->Some_0)
            &&& target(mem.g@, vpv(*p), n as nat) == Some((id as nat, off as nat))
            &&& load(strict, mem.g@, vpv(*p), n as nat, al as nat) == Ok::<Seq<AB>, Er>(vbs(mem.objs@[id as int]->Some_0.bytes@).subrange(off as int, off + n))
        },
        Err(h) => herr(h, load(strict, mem.g@, vpv(*p), n as nat, al as nat)),
    },
{
    if al == 0 || p.addr % al != 0 { return ub(Uk::Align); }
    if n == 0 { return Ok((0, 0)); }
    match x_target(mem, p, n) {
        Some((id, off)) => {
            let o = match &mem.objs[id as usize] { Some(o) => o, None => return Err(Halt::Gave) };
            proof { assert(obj_ok(mem.objs@[id as int], mem.g@.objs[id as int], mem.strict, mem.g@.log, id as int)); }
            let _ = o.bytes.len();
            if strict {
                let s = x_since(p);
                if s != 0 && !x_unwritten(o, s - 1, off as usize, n as usize, Ghost(mem.g@.log), Ghost(id as nat)) { return ub(Uk::Alias); }
            }
            Ok((id, off as usize))
        },
        None => ub(Uk::Pointer),
    }
}

pub fn x_load(strict: bool, mem: &XMem, p: &XPV, n: u64, al: u64) -> (r: X<Vec<XB>>)
    requires mem_ok(*mem), strict ==> mem.strict,
    ensures match r {
        Ok(bs) => load(strict, mem.g@, vpv(*p), n as nat, al as nat) == Ok::<Seq<AB>, Er>(vbs(bs@)) && bs@.len() == n,
        Err(h) => herr(h, load(strict, mem.g@, vpv(*p), n as nat, al as nat)),
    },
{
    let (id, off) = x_loc(strict, mem, p, n, al)?;
    if n == 0 { let r: Vec<XB> = Vec::new(); proof { assert(vbs(r@) =~= seq![]); } return Ok(r); }
    match &mem.objs[id as usize] { Some(o) => { let _ = o.bytes.len(); Ok(x_sub(&o.bytes, off, n as usize)) }, None => Err(Halt::Gave) }
}

proof fn lemma_last_push(log: Seq<Wr>, id: nat, last: Seq<u32>, w: Wr, last2: Seq<u32>)
    requires last_ok(log, id, last), last2.len() == last.len(), w.n > 0, w.id == id,
        forall|j: int| 0 <= j < last.len() ==> #[trigger] last2[j] == if w.off <= j < w.off + w.n { (log.len() + 1) as int } else { last[j] as int },
    ensures last_ok(log.push(w), id, last2),
{
    reveal(last_ok);
    let l2 = log.push(w);
    assert forall|j: nat, k: int| j < last2.len() && 0 <= k < l2.len() && #[trigger] wr_at(l2[k], id, j) implies k < last2[j as int] by {
        if k < log.len() { assert(l2[k] == log[k]); assert(wr_at(log[k], id, j)); }
    };
    assert forall|j: nat| j < last2.len() && #[trigger] last2[j as int] > 0 implies last2[j as int] <= l2.len() && wr_at(l2[last2[j as int] - 1], id, j) by {
        if !(w.off <= j < w.off + w.n) { assert(last[j as int] > 0); }
    };
}

proof fn lemma_last_other(log: Seq<Wr>, id: nat, last: Seq<u32>, w: Wr)
    requires last_ok(log, id, last), w.n > 0, w.id != id,
    ensures last_ok(log.push(w), id, last),
{
    reveal(last_ok);
    let l2 = log.push(w);
    assert forall|j: nat, k: int| j < last.len() && 0 <= k < l2.len() && #[trigger] wr_at(l2[k], id, j) implies k < last[j as int] by {
        if k < log.len() { assert(l2[k] == log[k]); assert(wr_at(log[k], id, j)); }
    };
    assert forall|j: nat| j < last.len() && #[trigger] last[j as int] > 0 implies last[j as int] <= l2.len() && wr_at(l2[last[j as int] - 1], id, j) by {
        assert(wr_at(log[last[j as int] - 1], id, j));
    };
}

/// `put_bytes`, of at least one byte.
pub fn x_put(mem: &mut XMem, id: usize, off: usize, bs: &Vec<XB>) -> (r: X<()>)
    requires mem_ok(*old(mem)), log_ok(old(mem).g@.log), id < old(mem).objs@.len(), old(mem).objs@[id as int] is Some, bs@.len() > 0,
        off + bs@.len() <= old(mem).objs@[id as int]->Some_0.bytes@.len(),
    ensures mem_ok(*final(mem)), log_ok(final(mem).g@.log), final(mem).strict == old(mem).strict, r matches Err(h) ==> h is Gave,
        final(mem).objs@.len() == old(mem).objs@.len(),
        r is Ok ==> final(mem).g@ == put_bytes(old(mem).g@, id as nat, off as nat, vbs(bs@)),
{
    if mem.n >= 0xffff_fff0 { return Err(Halt::Gave); }
    let ghost x0 = *mem;
    let ghost g0 = mem.g@;
    let ghost w = Wr { id: id as nat, off: off as nat, n: bs@.len() };
    proof { assert(obj_ok(x0.objs@[id as int], g0.objs[id as int], x0.strict, g0.log, id as int)); }
    let mut o = match take_at(&mut mem.objs, id) { Some(o) => o, None => { proof { assert(false); } return Err(Halt::Gave) } };
    let ghost o0 = *o;
    x_over(&mut o.bytes, off, bs);
    let t = mem.n + 1;
    if mem.strict {
        let n = bs.len();
        let l = o.last.len();
        let mut i: usize = 0;
        while i < n
            invariant i <= n, l == o.last@.len(), l == o0.last@.len(), off + n <= l, o.bytes@.len() == o0.bytes@.len(), o.addr == o0.addr, o.align == o0.align,
                o.kind == o0.kind, o.wr == o0.wr, vbs(o.bytes@) == over(vbs(o0.bytes@), off as nat, vbs(bs@)),
                forall|j: int| 0 <= j < l ==> #[trigger] o.last@[j] == if off <= j < off + i { t } else { o0.last@[j] },
            decreases n - i,
        {
            o.last.set(off + i, t);
            i += 1;
        }
        proof { lemma_last_push(g0.log, id as nat, o0.last@, w, o.last@); }
    }
    let ghost ob = vobj(*o);
    mem.objs.set(id, Some(o));
    mem.n = t;
    mem.g = Ghost(put_bytes(g0, id as nat, off as nat, vbs(bs@)));
    proof {
        assert(mshape(mem.g@) =~= mshape(g0));
        assert forall|i: int| 0 <= i < mem.objs@.len() implies #[trigger] obj_ok(mem.objs@[i], mem.g@.objs[i], mem.strict, mem.g@.log, i) by {
            if i != id {
                assert(obj_ok(x0.objs@[i], g0.objs[i], x0.strict, g0.log, i));
                if x0.strict && x0.objs@[i] is Some { lemma_last_other(g0.log, i as nat, x0.objs@[i]->Some_0.last@, w); }
            }
        };
    }
    Ok(())
}

/// Object `id` taken out of its slot.
fn take_at(v: &mut Vec<Option<Box<XObj>>>, id: usize) -> (r: Option<Box<XObj>>)
    requires id < old(v)@.len(),
    ensures r == old(v)@[id as int], final(v)@ == old(v)@.update(id as int, None),
{
    let mut o: Option<Box<XObj>> = None;
    core::mem::swap(&mut v[id], &mut o);
    o
}

pub fn x_store(strict: bool, mem: &mut XMem, p: &XPV, bs: &Vec<XB>, al: u64) -> (r: X<()>)
    requires mem_ok(*old(mem)), log_ok(old(mem).g@.log), strict ==> old(mem).strict,
    ensures mem_ok(*final(mem)), log_ok(final(mem).g@.log), final(mem).strict == old(mem).strict, final(mem).objs@.len() == old(mem).objs@.len(), match r {
        Ok(_) => store(strict, old(mem).g@, vpv(*p), vbs(bs@), al as nat) == Ok::<Mem, Er>(final(mem).g@),
        Err(h) => herr(h, store(strict, old(mem).g@, vpv(*p), vbs(bs@), al as nat)),
    },
{
    if al == 0 || p.addr % al != 0 { return ub(Uk::Align); }
    if bs.len() == 0 { return Ok(()); }
    match x_target(mem, p, bs.len() as u64) {
        Some((id, off)) => {
            let wr = match &mem.objs[id as usize] { Some(o) => { let _ = o.bytes.len(); o.wr }, None => return Err(Halt::Gave) };
            if !wr { return ub(Uk::ReadOnly); }
            if strict && x_since(p) != 0 { return ub(Uk::Alias); }
            x_put(mem, id as usize, off as usize, bs)
        },
        None => ub(Uk::Pointer),
    }
}

pub fn x_shift(mem: &XMem, p: &XPV, d: i128) -> (r: X<XPV>)
    requires mem_ok(*mem),
    ensures match r { Ok(q) => shift(mem.g@, vpv(*p), d as int) == Ok::<PV, Er>(vpv(q)), Err(h) => herr(h, shift(mem.g@, vpv(*p), d as int)) },
{
    if d == 0 { return Ok(cp_pv(p)); }
    match x_target(mem, p, 0) {
        Some((id, off)) => {
            let n = match &mem.objs[id as usize] { Some(o) => o.bytes.len(), None => return Err(Halt::Gave) };
            if d < -(off as i128) || d > n as i128 - off as i128 { return ub(Uk::Arith); }
            let a = p.addr as i128 + d;
            if a > 0xffff_ffff_ffff_ffff { return Err(Halt::Gave); }
            Ok(XPV { addr: a as u64, prov: cp_op(&p.prov) })
        },
        None => ub(Uk::Pointer),
    }
}

} // verus!
