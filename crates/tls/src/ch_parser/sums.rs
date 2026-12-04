//! Exec mirrors of the u16-list machines: the summaries, a u16 body (`L16S`), psk modes and transport parameters.
use super::leaf::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
use crate::config::SchemeTable;
#[allow(unused_imports)]
use crate::pl::*;
use vstd::prelude::*;

verus! {

pub struct XLSum {
    pub hit: bool,
    pub mask: u64,
    pub cm: XCm,
}

impl View for XLSum {
    type V = LSum;
    open spec fn view(&self) -> LSum { LSum { hit: self.hit, mask: self.mask, cm: self.cm@ } }
}

impl XLSum {
    pub closed spec fn wf(&self) -> bool { self.cm.wf() }

    /// The compare's next index (saturated), for the caller's reference read.
    pub fn cm_n(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.cm.n < u32::MAX as nat { self@.cm.n } else { u32::MAX as nat },
    { self.cm.cnt() }

    pub fn cm_ne<T>(&self, Ghost(r): Ghost<Seq<T>>, rlen: u32) -> (b: bool)
        requires self.wf(), rlen as nat == r.len(), rlen < u32::MAX,
        ensures b == cm_ne(r, self@.cm),
    { self.cm.ne::<T>(Ghost(r), rlen) }

    pub fn new() -> (r: XLSum)
        ensures r.wf(), r@ == lsum_init(),
    { XLSum { hit: false, mask: 0, cm: XCm::new() } }

    /// `lsum_add`, the caller supplying the table's mask and the compare's verdict.
    pub fn add(&mut self, Ghost(p): Ghost<LP>, x: u16, tgt: u16, mask: u64, ne: bool)
        requires
            old(self).wf(),
            tgt == p.tgt,
            mask == mask_add(p.d, old(self).mask, x),
            ne == (old(self)@.cm.n >= p.r.len() || p.r[old(self)@.cm.n as int] != x),
        ensures final(self).wf(), final(self)@ == lsum_add(p, old(self)@, x),
    {
        self.hit = self.hit || x == tgt;
        self.mask = mask;
        self.cm.add(Ghost(p.r), Ghost(x), ne);
    }
}

/// `L16S`: `u16 x<2..ce>` with the summaries; `cont` is the content bytes so far (ghost, for CH1's kept copy).
pub struct XL16 {
    pub p: Ghost<LP>,
    pub tgt: u16,
    pub use_tab: bool,
    pub v: XVc,
    pub u: XU16,
    pub sm: XLSum,
    pub cont: Ghost<Seq<u8>>,
}

impl View for XL16 {
    type V = L16S;
    open spec fn view(&self) -> L16S { L16S { p: self.p@, v: self.v@, u: self.u@, sm: self.sm@ } }
}

impl XL16 {
    pub closed spec fn wf(&self) -> bool {
        &&& self.v.wf()
        &&& self.sm.wf()
        &&& self.tgt == self.p@.tgt
        &&& !self.use_tab ==> self.p@.d == Seq::<u16>::empty()
        &&& self.p@.r.len() < u32::MAX
        &&& self.u@ == u16_run(u16_init(), self.cont@)
    }

    pub fn new(Ghost(p): Ghost<LP>, tgt: u16, use_tab: bool) -> (r: XL16)
        requires tgt == p.tgt, !use_tab ==> p.d == Seq::<u16>::empty(), p.r.len() < u32::MAX,
        ensures r.wf(), r@ == l16_init(p), r.cont@ == Seq::<u8>::empty(), r.use_tab == use_tab, r.p@ == p,
    {
        XL16 { p: Ghost(p), tgt, use_tab, v: XVc::new(), u: XU16::new(), sm: XLSum::new(), cont: Ghost(Seq::empty()) }
    }

    pub proof fn lemma_list(&self)
        requires self.wf(),
        ensures self@.u == u16_run(u16_init(), self.cont@),
    {}

    /// `l16_result(2, ce, _)` is `Some`, for a body whose length prefix is `w` bytes.
    pub fn ok(&self, w: u32, ce: u32) -> (r: bool)
        requires self.wf(), 1 <= w <= 2, w as nat == len_width(ce as nat),
        ensures r == (l16_result(2, ce as nat, self@) is Some),
    { self.v.done(w) && 2 <= self.v.n && self.v.n <= ce && !self.u.odd }

    /// The compare's next index (saturated), for the caller's reference read.
    pub fn cm_n(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.sm.cm.n < u32::MAX as nat { self@.sm.cm.n } else { u32::MAX as nat },
    { self.sm.cm.cnt() }

    pub fn in_body(&self, w: u32) -> (r: bool)
        requires self.wf(), 1 <= w <= 2,
        ensures r == vc_body(self@.v, w as nat),
    { self.v.body(w) }

    /// `l16_step`. `ra` is the reference list's element at the compare's index.
    pub fn step(&mut self, b: u8, w: u32, tab: &SchemeTable, ra: Option<u16>)
        requires
            old(self).wf(),
            1 <= w <= 2,
            tab.wf(),
            old(self).use_tab ==> old(self).p@.d == tab.d(),
            ra == (if old(self)@.sm.cm.n < old(self).p@.r.len() { Some(old(self).p@.r[old(self)@.sm.cm.n as int]) } else { None::<u16> }),
        ensures
            final(self).wf(),
            final(self)@ == l16_step(w as nat, old(self)@, b),
            final(self).use_tab == old(self).use_tab,
            final(self).cont@ == (if vc_body(old(self)@.v, w as nat) { old(self).cont@.push(b) } else { old(self).cont@ }),
    {
        if self.v.body(w) {
            if self.u.odd {
                let x = self.u.elem(b);
                let ghost p = self.p@;
                let mask = if self.use_tab { tab.mask_add(self.sm.mask, x) } else { self.sm.mask };
                proof { assert(mask == mask_add(p.d, self.sm.mask, x)); }
                let ne = ne16(ra, x);
                self.sm.add(Ghost(p), x, self.tgt, mask, ne);
            }
            self.u.step(b);
            proof { assert(self.cont@.push(b).drop_last() =~= self.cont@); }
            self.cont = Ghost(self.cont@.push(b));
        }
        self.v.step(b, w);
    }
}

/// `PmS`: psk_key_exchange_modes.
pub struct XPm {
    pub v: XVc,
    pub raw: Ghost<Seq<u8>>,
}

impl View for XPm {
    type V = PmS;
    open spec fn view(&self) -> PmS { PmS { v: self.v@, raw: self.raw@ } }
}

impl XPm {
    pub closed spec fn wf(&self) -> bool { self.v.wf() }

    pub fn new() -> (r: XPm)
        ensures r.wf(), r@ == pm_init(),
    { XPm { v: XVc::new(), raw: Ghost(Seq::empty()) } }

    pub fn step(&mut self, b: u8)
        requires old(self).wf(),
        ensures final(self).wf(), final(self)@ == pm_step(old(self)@, b),
    {
        if self.v.body(1) { self.raw = Ghost(self.raw@.push(b)); }
        self.v.step(b, 1);
    }

    pub fn result_some(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (pm_result(self@) is Some),
    {
        self.v.done(1) && self.v.n >= 1 && self.v.n <= 255
    }
}

/// `TpB`: quic_transport_parameters; `raw` and `rf` are ghost.
pub struct XTp {
    pub raw: Ghost<Seq<u8>>,
    pub rf: Ghost<Seq<u8>>,
    pub cm: XCm,
}

impl View for XTp {
    type V = TpB;
    open spec fn view(&self) -> TpB { TpB { raw: self.raw@, rf: self.rf@, cm: self.cm@ } }
}

impl XTp {
    pub closed spec fn wf(&self) -> bool { self.cm.wf() && self.rf@.len() < u32::MAX }

    pub fn new(Ghost(rf): Ghost<Seq<u8>>) -> (r: XTp)
        requires rf.len() < u32::MAX,
        ensures r.wf(), r@ == tp_init(rf),
    { XTp { raw: Ghost(Seq::empty()), rf: Ghost(rf), cm: XCm::new() } }

    pub fn cm_ne(&self, Ghost(r): Ghost<Seq<u8>>, rlen: u32) -> (b: bool)
        requires self.wf(), rlen as nat == r.len(), rlen < u32::MAX,
        ensures b == cm_ne(r, self@.cm),
    { self.cm.ne::<u8>(Ghost(r), rlen) }

    pub fn cm_n(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.cm.n < u32::MAX as nat { self@.cm.n } else { u32::MAX as nat },
    { self.cm.cnt() }

    pub fn step(&mut self, b: u8, ra: Option<u8>)
        requires
            old(self).wf(),
            ra == (if old(self)@.cm.n < old(self).rf@.len() { Some(old(self).rf@[old(self)@.cm.n as int]) } else { None::<u8> }),
        ensures final(self).wf(), final(self)@ == tp_step(old(self)@, b),
    {
        let ne = ne8(ra, b);
        self.cm.add(Ghost(self.rf@), Ghost(b), ne);
        self.raw = Ghost(self.raw@.push(b));
    }
}


/// `l16_ne`: a body's compare against CH1's list (`r_some`: CH1 has one, `l` its elements, `rlen` their count).
pub fn l16_cmp(x: &Option<XL16>, r_some: bool, Ghost(l): Ghost<Seq<u16>>, rlen: u32) -> (b: bool)
    requires
        match x { Some(y) => y.wf(), None => true },
        rlen as nat == l.len(), rlen < u32::MAX,
    ensures
        b == l16_ne(if r_some { Some(l) } else { None::<Seq<u16>> }, match x { Some(y) => Some(y@), None => None::<L16S> }),
{
    match x {
        Some(y) => if r_some { y.sm.cm.ne::<u16>(Ghost(l), rlen) } else { true },
        None => r_some,
    }
}

} // verus!
