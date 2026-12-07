//! Exec mirror of the key_share body (`KsL`, `KsS`): counts, the first secp256r1 index, and that share's bytes.
use super::leaf::*;
#[allow(unused_imports)]
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
use crate::codes::SECP256R1;
use vstd::prelude::*;

verus! {

/// The key_exchange bytes seen in the entry being read.
pub open spec fn kx_len_of(e: Ec) -> nat {
    if e.hv.k >= 2 && e.lv.k >= 2 { mn((e.lv.k - 2) as nat, e.lv.n) } else { 0 }
}

/// Bytes the entry list has been fed, and the `d + header bytes` sum.
pub open spec fn ksl_dsum(s: KsL) -> nat { s.d + s.e.hv.k }

proof fn lemma_kx_len(e: Ec, b: u8)
    requires e.hv.k < 2 ==> e.lv == vc_init(),
    ensures kx_len_of(ec_step(e, b, 2)) == kx_len_of(e) + (if ec_body(e, 2) { 1nat } else { 0nat }),
{
    let e2 = ec_step(e, b, 2);
    if e.hv.k >= 2 {
        assert(e2.hv.k == e.hv.k + 1);
        assert(e2.lv == vc_step(e.lv, b, 2));
        if e.lv.k >= 2 {
            assert(e2.lv.k == e.lv.k + 1 && e2.lv.n == e.lv.n);
        } else if e.lv.k == 1 {
            assert(e2.lv.k == 2);
        } else {
            assert(e2.lv.k == 1);
        }
    } else {
        assert(e2.lv == e.lv);
        assert(e.lv == vc_init());
    }
}

pub struct XKsl {
    pub e: XEc,
    pub kx: Ghost<Seq<u8>>,
    pub list: Ghost<Seq<SpecKeyShare>>,
    pub cnt: u32,
    pub sec: Option<u32>,
    pub d: Ghost<nat>,
    pub bad: bool,
    pub share: [u8; 65],
    pub sec_len: u32,
}

pub open spec fn opt_nat(o: Option<u32>) -> Option<nat> {
    match o { Some(i) => Some(i as nat), None => None }
}

impl View for XKsl {
    type V = KsL;
    open spec fn view(&self) -> KsL {
        KsL { e: self.e@, kx: self.kx@, list: self.list@, cnt: self.cnt as nat, sec: opt_nat(self.sec), d: self.d@, bad: self.bad }
    }
}

impl XKsl {
    pub closed spec fn wf(&self) -> bool {
        &&& self.e.wf()
        &&& self.e@.hv.k < 2 ==> self.e@.lv == vc_init()
        &&& self.cnt as nat == self.list@.len()
        &&& self.cnt as nat <= self.d@
        &&& self.kx@.len() == kx_len_of(self.e@)
        // the secp256r1 share: finished (A) or being read (B)
        &&& self.sec matches Some(i) ==> {
            &&& (i as nat) < self.list@.len()
            &&& self.list@[i as int].group == SECP256R1
            &&& self.list@[i as int].key_exchange.len() == self.sec_len as nat
            &&& forall|j: int| 0 <= j < 65 && j < self.sec_len ==> self.share@[j] == #[trigger] self.list@[i as int].key_exchange[j]
        }
        &&& (self.sec is None && self.e@.hv.k >= 2 && (self.e@.hv.n as u16) == SECP256R1) ==>
            (forall|j: int| 0 <= j < 65 && j < self.kx@.len() ==> self.share@[j] == #[trigger] self.kx@[j])
    }

    pub fn new() -> (r: XKsl)
        ensures r.wf(), r@ == ksl_init(),
    {
        XKsl { e: XEc::new(), kx: Ghost(Seq::empty()), list: Ghost(Seq::empty()), cnt: 0, sec: None, d: Ghost(0), bad: false, share: [0u8; 65], sec_len: 0 }
    }

    pub fn ok(&self) -> (r: bool)
        requires self.wf(),
        ensures r == ksl_ok(self@),
    { !self.bad && self.e.hv.kis(0) }

    pub fn step(&mut self, b: u8)
        requires old(self).wf(), old(self).d@ + old(self).e.hv.k.val() < 0x1_0000,
        ensures
            final(self).wf(),
            final(self)@ == ksl_step(old(self)@, b),
            ksl_dsum(final(self)@) <= ksl_dsum(old(self)@) + 1,
    {
        if self.bad { return; }
        let body = self.e.body(2);
        let mut e2 = self.e.dup();
        e2.step(b, 2);
        let ghost kx2 = if body { self.kx@.push(b) } else { self.kx@ };
        proof { lemma_kx_len(self.e@, b); assert(body == ec_body(self.e@, 2)); assert(kx2.len() == kx_len_of(e2@)); }
        if e2.hv.kge(2) && e2.lv.kis(2) && e2.lv.n < 1 {
            self.bad = true;
            return;
        }
        if body && self.sec.is_none() && (self.e.hv.n as u16) == SECP256R1 {
            let kl = self.e.lv.kget() - 2;
            if kl < 65 { self.share[kl as usize] = b; }
        }
        if e2.done(2) {
            let group = e2.hv.n as u16;
            if self.sec.is_none() && group == SECP256R1 {
                self.sec = Some(self.cnt);
                self.sec_len = e2.lv.n;
            }
            self.list = Ghost(self.list@.push(SpecKeyShare { group, key_exchange: kx2 }));
            self.cnt = self.cnt + 1;
            self.d = Ghost(self.d@ + e2.hv.k.val());
            self.e = XEc::new();
            self.kx = Ghost(Seq::empty());
            self.bad = false;
        } else {
            self.e = e2;
            self.kx = Ghost(kx2);
        }
    }
}


/// Bytes the entry list has been fed.
pub open spec fn ks_fed(v: Vc) -> nat { if v.k >= 2 { mn((v.k - 2) as nat, v.n) } else { 0 } }

/// The key_share body: the client_shares cursor and the list.
pub struct XKs {
    pub v: XVc,
    pub l: XKsl,
}

impl View for XKs {
    type V = KsS;
    open spec fn view(&self) -> KsS { KsS { v: self.v@, l: self.l@ } }
}

impl XKs {
    pub closed spec fn wf(&self) -> bool {
        &&& self.v.wf()
        &&& self.l.wf()
        &&& self.v@.n < 0x1_0000
        &&& ksl_dsum(self.l@) <= ks_fed(self.v@)
    }

    pub fn new() -> (r: XKs)
        ensures r.wf(), r@ == ks_init(),
    { XKs { v: XVc::new(), l: XKsl::new() } }

    pub fn step(&mut self, b: u8)
        requires old(self).wf(),
        ensures final(self).wf(), final(self)@ == ks_step(old(self)@, b),
    {
        proof { self.v.lemma_n(); }
        let body = self.v.body(2);
        let ghost v0 = self.v@;
        let ghost l0 = self.l@;
        if body { self.l.step(b); }
        self.v.step(b, 2);
        proof {
            let v1 = vc_step(v0, b, 2);
            assert(self.v@ == v1);
            assert(v1.n < 0x1_0000);
            if body {
                assert(ksl_dsum(self.l@) <= ksl_dsum(l0) + 1);
                assert(ks_fed(v1) == ks_fed(v0) + 1);
            } else {
                assert(self.l@ == l0);
                assert(ks_fed(v1) >= ks_fed(v0));
            }
        }
    }

    pub fn result_some(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (ks_result(self@) is Some),
    { self.v.done(2) && self.l.ok() }

    /// The first secp256r1 share's bytes, and whether it is a full 65-byte point.
    pub fn share_out(&self) -> (r: ([u8; 65], bool))
        requires self.wf(),
        ensures
            self@.l.sec matches Some(i) ==> i < self@.l.list.len() && (r.1 ==> r.0@ == self@.l.list[i as int].key_exchange)
                && (!r.1 ==> self@.l.list[i as int].key_exchange.len() != 65),
    {
        let r = (self.l.share, self.l.sec_len == 65);
        proof {
            if let Some(i) = self.l.sec {
                let ke = self.l.list@[i as int].key_exchange;
                if r.1 {
                    assert(ke.len() == 65);
                    assert(r.0@ =~= ke);
                }
            }
        }
        r
    }

    pub fn cnt(&self) -> (r: u32)
        ensures r as nat == self@.l.cnt,
    { self.l.cnt }

    pub fn sec(&self) -> (r: Option<u32>)
        ensures opt_nat(r) == self@.l.sec,
    { self.l.sec }
}

} // verus!
