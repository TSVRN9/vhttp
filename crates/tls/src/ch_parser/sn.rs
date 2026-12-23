//! Exec mirror of the server_name body (`SnL`, `SnS`).
use super::leaf::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
use vstd::prelude::*;

verus! {

pub struct XSnl {
    pub e: XEc,
    pub nm: Ghost<Seq<u8>>,
    pub has_host: bool,
    pub host: Ghost<Option<Seq<u8>>>,
    /// A second host_name was read whole.
    pub twice: bool,
    pub d: Ghost<nat>,
    pub bad: bool,
    pub rf: Ghost<Seq<u8>>,
    pub hc: XCm,
    /// The host_name bytes the kept copy has been handed (ghost).
    pub kc: Ghost<Seq<u8>>,
}

impl View for XSnl {
    type V = SnL;
    open spec fn view(&self) -> SnL {
        SnL { e: self.e@, nm: self.nm@, host: self.host@, dup: self.twice, d: self.d@, bad: self.bad, rf: self.rf@, hc: self.hc@ }
    }
}

impl XSnl {
    pub closed spec fn wf(&self) -> bool {
        &&& self.e.wf()
        &&& self.hc.wf()
        &&& self.e@.hv.k == 0 ==> self.e@.lv == vc_init() && self.nm@ == Seq::<u8>::empty()
        &&& self.has_host == (self.host@ is Some)
        &&& self.rf@.len() < u32::MAX
        &&& self.kc@ == (if self.e@.hv.k >= 1 && self.e@.hv.n == 0 && self.host@ is None { self.nm@ } else { host_or(self.host@) })
    }

    pub fn new(Ghost(rf): Ghost<Seq<u8>>) -> (r: XSnl)
        requires rf.len() < u32::MAX,
        ensures r.wf(), r@ == snl_init(rf),
    {
        XSnl { e: XEc::new(), nm: Ghost(Seq::empty()), has_host: false, host: Ghost(None), twice: false, d: Ghost(0), bad: false, rf: Ghost(rf), hc: XCm::new(), kc: Ghost(Seq::empty()) }
    }

    pub fn ok(&self) -> (r: bool)
        requires self.wf(),
        ensures r == snl_ok(self@),
    { !self.bad && self.e.hv.kis(0) }

    /// The compare's next index (saturated), for the caller's reference read.
    pub fn hc_n(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.hc.n < u32::MAX as nat { self@.hc.n } else { u32::MAX as nat },
    { self.hc.cnt() }

    /// `snl_step`; the result says `b` is a content byte of the first host_name (CH1's kept copy takes it).
    pub fn step(&mut self, b: u8, ra: Option<u8>) -> (emit: bool)
        requires
            old(self).wf(),
            ra == (if old(self)@.hc.n < old(self).rf@.len() { Some(old(self).rf@[old(self)@.hc.n as int]) } else { None::<u8> }),
        ensures
            final(self).wf(),
            final(self)@ == snl_step(old(self)@, b),
            emit == (!old(self).bad && ec_body(old(self)@.e, 1) && old(self)@.e.hv.n == 0 && old(self)@.host is None
                && !final(self).bad),
            emit ==> final(self).kc@ == old(self).kc@.push(b),
            !emit ==> final(self).kc@ == old(self).kc@,
    {
        if self.bad { return false; }
        let body = self.e.body(1);
        let host_name = self.e.hv.n == 0 && !self.has_host;
        let mut e2 = self.e.dup();
        e2.step(b, 1);
        let ghost nm2 = if body { self.nm@.push(b) } else { self.nm@ };
        let mut hc2 = self.hc.dup();
        if body && host_name {
            let ne = ne8(ra, b);
            hc2.add(Ghost(self.rf@), Ghost(b), ne);
        }
        let emit = body && host_name;
        let ghost kc2 = if emit { self.kc@.push(b) } else { self.kc@ };
        if e2.hv.kge(1) && e2.hv.n == 0 && e2.lv.kis(2) && e2.lv.n < 1 {
            self.bad = true;
        } else if e2.done(1) {
            proof {
                assert(self.e@.hv.k >= 1);
                assert(self.e@.hv.n == e2@.hv.n);
                assert(body == ec_body(self.e@, 1));
                if e2.hv.n == 0 {
                    assert(e2@.lv.n >= 1);
                    assert(body && (host_name || self.has_host));
                } else {
                    assert(!emit);
                }
            }
            if e2.hv.n == 0 {
                if self.has_host {
                    self.twice = true;
                } else {
                    self.has_host = true;
                    self.host = Ghost(Some(nm2));
                }
            }
            self.d = Ghost(self.d@ + e2.hv.k.val());
            self.e = XEc::new();
            self.nm = Ghost(Seq::empty());
            self.bad = false;
            self.hc = hc2;
            self.kc = Ghost(kc2);
        } else {
            self.e = e2;
            self.nm = Ghost(nm2);
            self.hc = hc2;
            self.kc = Ghost(kc2);
        }
        proof {
            assert(self.e.wf() && self.hc.wf());
            assert(self.e@.hv.k == 0 ==> self.e@.lv == vc_init());
            assert(self.has_host == (self.host@ is Some));
            assert(self.kc@ == (if self.e@.hv.k >= 1 && self.e@.hv.n == 0 && self.host@ is None { self.nm@ } else { host_or(self.host@) }));
        }
        emit && !self.bad
    }
}

pub struct XSn {
    pub v: XVc,
    pub l: XSnl,
}

impl View for XSn {
    type V = SnS;
    open spec fn view(&self) -> SnS { SnS { v: self.v@, l: self.l@ } }
}

impl XSn {
    pub closed spec fn wf(&self) -> bool { self.v.wf() && self.l.wf() }

    pub fn new(Ghost(rf): Ghost<Seq<u8>>) -> (r: XSn)
        requires rf.len() < u32::MAX,
        ensures r.wf(), r@ == sn_init(rf), r.l.kc@ == Seq::<u8>::empty(),
    { XSn { v: XVc::new(), l: XSnl::new(Ghost(rf)) } }

    pub fn has_host(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (self@.l.host is Some),
    { self.l.has_host }

    pub fn hc_n(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.l.hc.n < u32::MAX as nat { self@.l.hc.n } else { u32::MAX as nat },
    { self.l.hc_n() }

    pub fn step(&mut self, b: u8, ra: Option<u8>) -> (emit: bool)
        requires
            old(self).wf(),
            ra == (if old(self)@.l.hc.n < old(self).l.rf@.len() { Some(old(self).l.rf@[old(self)@.l.hc.n as int]) } else { None::<u8> }),
        ensures
            final(self).wf(),
            final(self)@ == sn_step(old(self)@, b),
            emit ==> final(self).l.kc@ == old(self).l.kc@.push(b),
            !emit ==> final(self).l.kc@ == old(self).l.kc@,
    {
        let body = self.v.body(2);
        let mut emit = false;
        if body { emit = self.l.step(b, ra); }
        self.v.step(b, 2);
        emit
    }

    /// 0: `sn_result` is None; 1: `Some(None)`; 2: `Some(Some(_))`.
    pub fn res(&self) -> (r: u8)
        requires self.wf(),
        ensures
            (r == 0) == (sn_result(self@) is None),
            (r == 2) == (sn_result(self@) matches Some(h) && h is Some),
    {
        if self.v.done(2) && self.v.n >= 1 && self.l.ok() {
            if self.l.has_host { 2 } else { 1 }
        } else { 0 }
    }

    pub fn twice(&self) -> (r: bool)
        requires self.wf(),
        ensures r == sn_twice(self@),
    { self.res() != 0 && self.l.twice }
}

} // verus!
