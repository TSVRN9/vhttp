//! Exec mirrors of the spec machine's leaf layers (Vc, Ec, Cm, U16): bounded fields are real, payloads ghost.
#[allow(unused_imports)]
use crate::ch_machine::*;
use vstd::prelude::*;

verus! {

/// A counter that saturates at `u32::MAX`; `val` is the true (spec) count.
pub struct Ctr {
    r: u32,
    g: Ghost<nat>,
}

impl Ctr {
    pub closed spec fn val(&self) -> nat { self.g@ }

    pub closed spec fn wf(&self) -> bool {
        self.r as nat == if self.g@ < u32::MAX as nat { self.g@ } else { u32::MAX as nat }
    }

    pub fn new() -> (r: Ctr)
        ensures r.wf(), r.val() == 0,
    {
        Ctr { r: 0, g: Ghost(0) }
    }

    pub fn dup(&self) -> (r: Ctr)
        ensures r.wf() == self.wf(), r.val() == self.val(),
    { Ctr { r: self.r, g: Ghost(self.g@) } }

    pub fn inc(&mut self)
        requires old(self).wf(),
        ensures final(self).wf(), final(self).val() == old(self).val() + 1,
    {
        if self.r != u32::MAX { self.r = self.r + 1; }
        self.g = Ghost(self.g@ + 1);
    }

    /// `val >= x`
    pub fn ge(&self, x: u32) -> (r: bool)
        requires self.wf(),
        ensures r == (self.val() >= x as nat),
    { self.r >= x }

    pub fn get(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self.val() < u32::MAX as nat { self.val() } else { u32::MAX as nat },
    { self.r }

    /// `val == x`, for `x` below the saturation point.
    pub fn is(&self, x: u32) -> (r: bool)
        requires self.wf(), x < u32::MAX,
        ensures r == (self.val() == x as nat),
    { self.r == x }
}

/// `Vc`: bytes seen and the length read so far (`n < 2^24`).
pub struct XVc {
    pub k: Ctr,
    pub n: u32,
}

impl View for XVc {
    type V = Vc;
    open spec fn view(&self) -> Vc { Vc { k: self.k.val(), n: self.n as nat } }
}

impl XVc {
    pub closed spec fn wf(&self) -> bool {
        &&& self.k.wf()
        &&& self.n < 0x100_0000
        &&& self.k.val() == 0 ==> self.n == 0
        &&& self.k.val() == 1 ==> self.n < 0x100
        &&& self.k.val() == 2 ==> self.n < 0x1_0000
    }

    pub fn new() -> (r: XVc)
        ensures r.wf(), r@ == vc_init(),
    { XVc { k: Ctr::new(), n: 0 } }

    /// `vc_step(v, b, w)` for a width `1 <= w <= 3`.
    pub fn step(&mut self, b: u8, w: u32)
        requires old(self).wf(), 1 <= w <= 3,
        ensures final(self).wf(), final(self)@ == vc_step(old(self)@, b, w as nat),
    {
        if self.k.ge(w) {
            // length already read: n unchanged
        } else {
            self.n = self.n * 256 + b as u32;
        }
        self.k.inc();
    }

    pub fn dup(&self) -> (r: XVc)
        requires self.wf(),
        ensures r.wf(), r@ == self@, r.n == self.n,
    { XVc { k: self.k.dup(), n: self.n } }

    pub proof fn lemma_n(&self)
        requires self.wf(),
        ensures
            self.n < 0x100_0000,
            self@.k == 0 ==> self.n == 0,
            self@.k == 1 ==> self.n < 0x100,
            self@.k == 2 ==> self.n < 0x1_0000,
    {}

    pub fn kge(&self, x: u32) -> (r: bool)
        requires self.wf(),
        ensures r == (self@.k >= x as nat),
    { self.k.ge(x) }

    /// The saturated byte count.
    pub fn kget(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self@.k < u32::MAX as nat { self@.k } else { u32::MAX as nat },
    { self.k.get() }

    pub fn kis(&self, x: u32) -> (r: bool)
        requires self.wf(), x < u32::MAX,
        ensures r == (self@.k == x as nat),
    { self.k.is(x) }

    /// `vc_body`
    pub fn body(&self, w: u32) -> (r: bool)
        requires self.wf(), 1 <= w <= 3,
        ensures r == vc_body(self@, w as nat),
    { self.k.ge(w) && !self.k.ge(w + self.n) }

    /// `vc_done`
    pub fn done(&self, w: u32) -> (r: bool)
        requires self.wf(), 1 <= w <= 3,
        ensures r == vc_done(self@, w as nat),
    { self.k.ge(w) && self.k.ge(w + self.n) && !self.k.ge(w + self.n + 1) }
}


/// `Ec`: an `h`-byte header cursor and the content-length cursor.
pub struct XEc {
    pub hv: XVc,
    pub lv: XVc,
}

impl View for XEc {
    type V = Ec;
    open spec fn view(&self) -> Ec { Ec { hv: self.hv@, lv: self.lv@ } }
}

impl XEc {
    pub open spec fn wf(&self) -> bool { self.hv.wf() && self.lv.wf() }

    pub fn dup(&self) -> (r: XEc)
        requires self.wf(),
        ensures r.wf(), r@ == self@,
    { XEc { hv: self.hv.dup(), lv: self.lv.dup() } }

    pub fn new() -> (r: XEc)
        ensures r.wf(), r@ == ec_init(),
    { XEc { hv: XVc::new(), lv: XVc::new() } }

    /// The type and the length are both read (`h == 2`): four header bytes.
    pub fn head4(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (self@.hv.k >= 4),
    { self.hv.k.ge(4) }

    pub fn step(&mut self, b: u8, h: u32)
        requires old(self).wf(), 1 <= h <= 2,
        ensures final(self).wf(), final(self)@ == ec_step(old(self)@, b, h as nat),
    {
        let hdr = self.hv.k.ge(h);
        self.hv.step(b, h);
        if hdr { self.lv.step(b, 2); }
    }

    pub fn body(&self, h: u32) -> (r: bool)
        requires self.wf(), 1 <= h <= 2,
        ensures r == ec_body(self@, h as nat),
    { self.hv.k.ge(h) && self.lv.body(2) }

    pub fn done(&self, h: u32) -> (r: bool)
        requires self.wf(), 1 <= h <= 2,
        ensures r == ec_done(self@, h as nat),
    { self.hv.k.ge(h) && self.lv.done(2) }
}

/// `Cm`: elements seen against a reference sequence, and a mismatch so far.
pub struct XCm {
    pub n: Ctr,
    pub mm: bool,
}

impl View for XCm {
    type V = Cm;
    open spec fn view(&self) -> Cm { Cm { n: self.n.val(), mm: self.mm } }
}

impl XCm {
    pub closed spec fn wf(&self) -> bool { self.n.wf() }

    pub fn dup(&self) -> (r: XCm)
        requires self.wf(),
        ensures r.wf(), r@ == self@,
    { XCm { n: self.n.dup(), mm: self.mm } }

    pub fn new() -> (r: XCm)
        ensures r.wf(), r@ == cm_init(),
    { XCm { n: Ctr::new(), mm: false } }

    /// `ne` says the element differs from the reference's (or the reference is exhausted).
    pub fn add<T>(&mut self, Ghost(r): Ghost<Seq<T>>, Ghost(x): Ghost<T>, ne: bool)
        requires
            old(self).wf(),
            ne == (old(self)@.n >= r.len() || r[old(self)@.n as int] != x),
        ensures final(self).wf(), final(self)@ == cm_add(r, old(self)@, x),
    {
        self.n.inc();
        self.mm = self.mm || ne;
    }

    /// The saturated element count (equal to the true one below `u32::MAX`).
    pub fn cnt(&self) -> (r: u32)
        requires self.wf(),
        ensures r as nat == if self.n.val() < u32::MAX as nat { self.n.val() } else { u32::MAX as nat },
    { self.n.get() }

    /// `cm_ne(r, c)` for a reference of `rlen` elements.
    pub fn ne<T>(&self, Ghost(r): Ghost<Seq<T>>, rlen: u32) -> (b: bool)
        requires self.wf(), rlen as nat == r.len(), rlen < u32::MAX,
        ensures b == cm_ne(r, self@),
    { self.mm || !self.n.is(rlen) }
}

pub fn ne8(ra: Option<u8>, x: u8) -> (r: bool)
    ensures r == (ra is None || ra->Some_0 != x),
{
    match ra { Some(y) => y != x, None => true }
}

pub fn ne16(ra: Option<u16>, x: u16) -> (r: bool)
    ensures r == (ra is None || ra->Some_0 != x),
{
    match ra { Some(y) => y != x, None => true }
}

/// `U16`: the high byte pending, the list ghost.
pub struct XU16 {
    pub odd: bool,
    pub hi: u8,
    pub list: Ghost<Seq<u16>>,
}

impl View for XU16 {
    type V = U16;
    open spec fn view(&self) -> U16 { U16 { odd: self.odd, hi: self.hi, list: self.list@ } }
}

impl XU16 {
    pub open spec fn wf(&self) -> bool { true }

    pub fn new() -> (r: XU16)
        ensures r@ == u16_init(),
    { XU16 { odd: false, hi: 0, list: Ghost(Seq::empty()) } }

    /// The element a pending high byte and `b` make.
    pub fn elem(&self, b: u8) -> (x: u16)
        requires self.odd,
        ensures x == (self.hi as nat * 256 + b as nat) as u16,
    { (self.hi as u16) * 256 + b as u16 }

    pub fn step(&mut self, b: u8)
        ensures final(self)@ == u16_step(old(self)@, b),
    {
        if !self.odd {
            self.odd = true;
            self.hi = b;
        } else {
            let x = (self.hi as u16) * 256 + b as u16;
            self.odd = false;
            self.list = Ghost(self.list@.push(x));
            let _ = x;
        }
    }
}

} // verus!
