//! Exec mirrors of the entry-list machines: `VlL`, `Vls`, `AlS`, `PkS`.
use super::leaf::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::ch_ext::*;
use crate::codes::H3_ALPN;
#[allow(unused_imports)]
use crate::pl::*;
use vstd::prelude::*;

verus! {

/// The three entry grammars: 0 alpn names, 1 psk identities, 2 psk binders.
pub open spec fn vp_of(kind: u8) -> VP {
    if kind == 0 { al_p() } else if kind == 1 { ids_p() } else { bn_p() }
}

pub fn vp_fl(kind: u8) -> (r: u32)
    requires kind < 3,
    ensures r as nat == vp_of(kind).fl,
{ if kind == 0 { 1 } else if kind == 1 { 1 } else { 32 } }

pub fn vp_ce(kind: u8) -> (r: u32)
    requires kind < 3,
    ensures r as nat == vp_of(kind).ce,
{ if kind == 0 { 255 } else if kind == 1 { 0xffff } else { 255 } }

pub fn vp_tr(kind: u8) -> (r: u32)
    requires kind < 3,
    ensures r as nat == vp_of(kind).tr,
{ if kind == 1 { 4 } else { 0 } }

pub fn vp_w(kind: u8) -> (r: u32)
    requires kind < 3,
    ensures r as nat == len_width(vp_of(kind).ce), 1 <= r <= 2,
{ if kind == 1 { 2 } else { 1 } }

/// The target entry's byte `i`, if any.
pub fn vp_tg(kind: u8, i: u32) -> (r: Option<u8>)
    requires kind < 3,
    ensures r == (if i < vp_of(kind).tg.len() { Some(vp_of(kind).tg[i as int]) } else { None::<u8> }),
{
    if kind == 0 && i < 2 { Some(H3_ALPN[i as usize]) } else { None }
}

pub fn vp_tg_len(kind: u8) -> (r: u32)
    requires kind < 3,
    ensures r as nat == vp_of(kind).tg.len(),
{ if kind == 0 { 2 } else { 0 } }

pub struct XVl {
    pub kind: u8,
    pub v: XVc,
    pub nm: Ghost<Seq<u8>>,
    pub list: Ghost<Seq<Seq<u8>>>,
    pub hit: bool,
    pub d: Ghost<nat>,
    pub bad: bool,
    pub nmc: XCm,
}

impl View for XVl {
    type V = VlL;
    open spec fn view(&self) -> VlL {
        VlL { v: self.v@, nm: self.nm@, list: self.list@, hit: self.hit, d: self.d@, bad: self.bad }
    }
}

impl XVl {
    pub closed spec fn wf(&self) -> bool {
        &&& self.kind < 3
        &&& self.v.wf()
        &&& self.nmc.wf()
        &&& self.nmc@ == cm_fold(vp_of(self.kind).tg, self.nm@)
    }

    pub fn new(kind: u8) -> (r: XVl)
        requires kind < 3,
        ensures r.wf(), r@ == vl_init(), r.kind == kind,
    {
        let r = XVl { kind, v: XVc::new(), nm: Ghost(Seq::empty()), list: Ghost(Seq::empty()), hit: false, d: Ghost(0), bad: false, nmc: XCm::new() };
        r
    }

    pub fn ok(&self) -> (r: bool)
        requires self.wf(),
        ensures r == vl_ok(self@),
    { !self.bad && self.v.kis(0) }

    pub fn step(&mut self, b: u8)
        requires old(self).wf(),
        ensures final(self).wf(), final(self)@ == vl_step(vp_of(old(self).kind), old(self)@, b), final(self).kind == old(self).kind,
    {
        if self.bad { return; }
        let kind = self.kind;
        let ghost p = vp_of(kind);
        let w = vp_w(kind);
        let body = self.v.body(w);
        let ghost nm2 = if body { self.nm@.push(b) } else { self.nm@ };
        let mut nmc2 = self.nmc.dup();
        if body {
            let n0 = self.nmc.cnt();
            let ra = if n0 < vp_tg_len(kind) { vp_tg(kind, n0) } else { None };
            let ne = ne8(ra, b);
            nmc2.add(Ghost(p.tg), Ghost(b), ne);
            proof { lemma_cm_push(p.tg, self.nm@, b); }
        }
        let mut v2 = self.v.dup();
        v2.step(b, w);
        let fl = vp_fl(kind);
        let ce = vp_ce(kind);
        let tr = vp_tr(kind);
        proof { v2.lemma_n(); }
        if v2.kis(w) && !(fl <= v2.n && v2.n <= ce) {
            self.bad = true;
        } else if v2.kge(w) && v2.kge(w + v2.n + tr) && !v2.kge(w + v2.n + tr + 1) {
            let tlen = vp_tg_len(kind);
            let ne = nmc2.ne::<u8>(Ghost(p.tg), tlen);
            proof { lemma_cm_ne(p.tg, nm2); }
            self.hit = self.hit || !ne;
            self.list = Ghost(self.list@.push(nm2));
            self.d = Ghost(self.d@ + v2.k.val());
            self.v = XVc::new();
            self.nm = Ghost(Seq::empty());
            self.nmc = XCm::new();
            self.bad = false;
        } else {
            self.v = v2;
            self.nmc = nmc2;
            self.nm = Ghost(nm2);
        }
    }
}


/// `Vls`: an `<ofl..2^16-1>` vector holding an entry list.
pub struct XVls {
    pub v: XVc,
    pub l: XVl,
}

impl View for XVls {
    type V = Vls;
    open spec fn view(&self) -> Vls { Vls { v: self.v@, l: self.l@ } }
}

impl XVls {
    pub closed spec fn wf(&self) -> bool { self.v.wf() && self.l.wf() }

    pub open spec fn kind(&self) -> u8 { self.l.kind }

    pub fn new(kind: u8) -> (r: XVls)
        requires kind < 3,
        ensures r.wf(), r@ == vls_init(), r.kind() == kind,
    { XVls { v: XVc::new(), l: XVl::new(kind) } }

    pub fn step(&mut self, b: u8)
        requires old(self).wf(),
        ensures final(self).wf(), final(self)@ == vls_step(vp_of(old(self).kind()), old(self)@, b), final(self).kind() == old(self).kind(),
    {
        if self.v.body(2) { self.l.step(b); }
        self.v.step(b, 2);
    }

    pub fn result_some(&self, ofl: u32) -> (r: bool)
        requires self.wf(),
        ensures r == (vls_result(ofl as nat, self@) is Some),
    {
        self.v.done(2) && ofl <= self.v.n && self.v.n <= 0xffff && self.l.ok()
    }
}

/// `AlS`: the alpn body; `raw` is every body byte (ghost, for CH1's kept copy).
pub struct XAl {
    pub l: XVls,
    pub rf: Ghost<Seq<u8>>,
    pub cm: XCm,
    pub raw: Ghost<Seq<u8>>,
}

impl View for XAl {
    type V = AlS;
    open spec fn view(&self) -> AlS { AlS { l: self.l@, rf: self.rf@, cm: self.cm@ } }
}

impl XAl {
    pub closed spec fn wf(&self) -> bool { self.l.wf() && self.l.kind() == 0 && self.cm.wf() && self.rf@.len() < u32::MAX
        && self@ == al_run(al_init(self.rf@), self.raw@) }

    pub fn new(Ghost(rf): Ghost<Seq<u8>>) -> (r: XAl)
        requires rf.len() < u32::MAX,
        ensures r.wf(), r@ == al_init(rf), r.raw@ == Seq::<u8>::empty(),
    { XAl { l: XVls::new(0), rf: Ghost(rf), cm: XCm::new(), raw: Ghost(Seq::empty()) } }

    pub fn cm_n(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.cm.n < u32::MAX as nat { self@.cm.n } else { u32::MAX as nat },
    { self.cm.cnt() }

    pub fn step(&mut self, b: u8, ra: Option<u8>)
        requires
            old(self).wf(),
            ra == (if old(self)@.cm.n < old(self).rf@.len() { Some(old(self).rf@[old(self)@.cm.n as int]) } else { None::<u8> }),
        ensures final(self).wf(), final(self)@ == al_step(old(self)@, b), final(self).raw@ == old(self).raw@.push(b),
    {
        self.l.step(b);
        let ne = ne8(ra, b);
        self.cm.add(Ghost(self.rf@), Ghost(b), ne);
        proof { assert(self.raw@.push(b).drop_last() =~= self.raw@); }
        self.raw = Ghost(self.raw@.push(b));
    }

    /// The raw body bytes are what `rfc_alpn` reads, and the machine's result is its answer.
    pub proof fn lemma_raw(&self)
        requires self.wf(),
        ensures al_result(self@) == rfc_alpn(self.raw@),
    {
        theorem_al(self.rf@, self.raw@);
    }

    /// `cm_ne` of the raw-body compare against `r` (`rlen` elements).
    pub fn cm_ne(&self, Ghost(r): Ghost<Seq<u8>>, rlen: u32) -> (b: bool)
        requires self.wf(), rlen as nat == r.len(), rlen < u32::MAX,
        ensures b == cm_ne(r, self@.cm),
    { self.cm.ne::<u8>(Ghost(r), rlen) }

    pub fn hit(&self) -> (r: bool)
        ensures r == self@.l.l.hit,
    { self.l.l.hit }

    pub fn result_some(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (al_result(self@) is Some),
    { self.l.result_some(2) }
}

/// `PkS`: pre_shared_key.
pub struct XPk {
    pub v: XVc,
    pub ids: XVl,
    pub bn: XVls,
}

impl View for XPk {
    type V = PkS;
    open spec fn view(&self) -> PkS { PkS { v: self.v@, ids: self.ids@, bn: self.bn@ } }
}

impl XPk {
    pub closed spec fn wf(&self) -> bool {
        self.v.wf() && self.ids.wf() && self.ids.kind == 1 && self.bn.wf() && self.bn.kind() == 2
    }

    pub fn new() -> (r: XPk)
        ensures r.wf(), r@ == pk_init(),
    { XPk { v: XVc::new(), ids: XVl::new(1), bn: XVls::new(2) } }

    pub fn step(&mut self, b: u8)
        requires old(self).wf(),
        ensures final(self).wf(), final(self)@ == pk_step(old(self)@, b),
    {
        proof { self.v.lemma_n(); }
        let past = self.v.kge(2) && self.v.kge(2 + self.v.n);
        if self.v.body(2) { self.ids.step(b); }
        if past { self.bn.step(b); }
        self.v.step(b, 2);
    }

    pub fn ok(&self) -> (r: bool)
        requires self.wf(),
        ensures r == pk_ok(self@),
    {
        proof { self.v.lemma_n(); }
        self.v.kge(2) && self.v.kge(2 + self.v.n) && 7 <= self.v.n && self.v.n <= 0xffff && self.ids.ok()
            && self.bn.result_some(33)
    }
}

} // verus!
