//! `ChKept`: CH1's retained fields in one append-only byte region (design §6.6: made once at its final capacity,
//! never grown). Each field is a `(off, len)` slice of the region; the view is derived from the bytes.
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::pl::*;
use crate::codes::*;
use byteq::capvec::CapVec;
use vstd::prelude::*;

verus! {

pub const F_RND: u8 = 0;
pub const F_SID: u8 = 1;
pub const F_CS: u8 = 2;
pub const F_SV: u8 = 3;
pub const F_SG: u8 = 4;
pub const F_SA: u8 = 5;
pub const F_SC: u8 = 6;
pub const F_AL: u8 = 7;
pub const F_SN: u8 = 8;
pub const F_TP: u8 = 9;
/// The byte field a u16 body's reference list lives in.
pub open spec fn l16_fld(t: u16) -> u8 {
    if t == EXT_SUPPORTED_VERSIONS { F_SV } else if t == EXT_SUPPORTED_GROUPS { F_SG }
    else if t == EXT_SIGNATURE_ALGORITHMS { F_SA } else { F_SC }
}

pub const KEPT_CAP: usize = 0x1_0000;

#[derive(Clone, Copy)]
pub struct Fld {
    pub on: bool,
    pub off: u32,
    pub len: u32,
}

/// The u16 list a byte string spells.
pub open spec fn u16s(b: Seq<u8>) -> Seq<u16> {
    Seq::new(b.len() / 2, |i: int| be(b.skip(2 * i), 2) as u16)
}

/// CH1's alpn reference bytes (`al_ref` of a view).
pub open spec fn kv_al(k: ChKeptView) -> Seq<u8> {
    match k.alpn { Some(l) => alpn_bytes(l), None => Seq::empty() }
}

/// A complete u16 byte string parses to exactly `u16s` of it.
pub proof fn lemma_u16s_run(c: Seq<u8>)
    ensures !u16_run(u16_init(), c).odd ==> u16_run(u16_init(), c).list == u16s(c),
{
    lemma_u16_inv(c);
    let r = u16_run(u16_init(), c);
    if !r.odd {
        assert(r.list =~= u16s(c));
    }
}

pub struct ChKept {
    buf: CapVec<u8>,
    f: [Fld; 10],
}

impl ChKept {
    /// Bytes of field `i` (empty when the field is absent).
    pub closed spec fn bytes(&self, i: int) -> Seq<u8> {
        if self.f@[i].on {
            self.buf@.subrange(self.f@[i].off as int, self.f@[i].off as int + self.f@[i].len as int)
        } else {
            Seq::empty()
        }
    }

    pub closed spec fn bytes_pub(&self, i: int) -> Seq<u8> { self.bytes(i) }

    pub closed spec fn on(&self, i: int) -> bool { self.f@[i].on }

    pub closed spec fn region(&self) -> Seq<u8> { self.buf@ }

    pub closed spec fn blen(&self) -> nat { self.buf@.len() }

    pub closed spec fn cap(&self) -> nat { self.buf.cap() }

    pub closed spec fn wf(&self) -> bool {
        &&& self.buf.wf()
        &&& self.buf.cap() <= KEPT_CAP
        &&& self.buf@.len() <= self.buf.cap()
        &&& forall|i: int| 0 <= i < 10 ==> (#[trigger] self.f@[i]).on ==> self.f@[i].off as int + self.f@[i].len as int <= self.buf@.len()
        &&& self.f@[F_AL as int].on ==> rfc_alpn(self.bytes(F_AL as int)) is Some
    }

    pub closed spec fn view(&self) -> ChKeptView {
        ChKeptView {
            random: self.bytes(F_RND as int),
            legacy_session_id: self.bytes(F_SID as int),
            cipher_suites: u16s(self.bytes(F_CS as int)),
            versions: u16s(self.bytes(F_SV as int)),
            groups: if self.on(F_SG as int) { Some(u16s(self.bytes(F_SG as int))) } else { None },
            sig_algs: u16s(self.bytes(F_SA as int)),
            sig_algs_cert: if self.on(F_SC as int) { Some(u16s(self.bytes(F_SC as int))) } else { None },
            alpn: if self.on(F_AL as int) { rfc_alpn(self.bytes(F_AL as int)) } else { None },
            server_name: if self.on(F_SN as int) { Some(self.bytes(F_SN as int)) } else { None },
            transport_params: self.bytes(F_TP as int),
        }
    }

    pub fn new(cap: usize) -> (r: ChKept)
        requires cap <= KEPT_CAP,
        ensures r.wf(), r.blen() == 0, r.cap() == cap, forall|i: int| 0 <= i < 10 ==> !r.on(i),
    {
        let r = ChKept { buf: CapVec::new(cap), f: [Fld { on: false, off: 0, len: 0 }; 10] };
        assert(r.buf@.len() == 0);
        r
    }

    pub fn len(&self) -> (r: usize)
        requires self.wf(),
        ensures r == self.blen(),
    { self.buf.len() }

    pub fn push(&mut self, b: u8)
        requires old(self).wf(), old(self).blen() < old(self).cap(),
        ensures
            final(self).wf(),
            final(self).blen() == old(self).blen() + 1,
            final(self).cap() == old(self).cap(),
            final(self).region() == old(self).region().push(b),
            forall|i: int| 0 <= i < 10 ==> final(self).bytes(i) == old(self).bytes(i) && final(self).on(i) == old(self).on(i),
    {
        self.buf.push(b);
        proof {
            self.buf.lemma_wf();
            assert forall|i: int| 0 <= i < 10 implies self.bytes(i) == old(self).bytes(i) by {
                if self.f@[i].on {
                    assert(self.buf@.subrange(self.f@[i].off as int, self.f@[i].off as int + self.f@[i].len as int)
                        =~= old(self).buf@.subrange(self.f@[i].off as int, self.f@[i].off as int + self.f@[i].len as int));
                }
            }
        }
    }

    /// Field `fi` becomes the region's bytes from `start` to the end.
    pub fn commit(&mut self, fi: u8, start: usize)
        requires
            old(self).wf(),
            fi < 10,
            start <= old(self).blen(),
            fi == F_AL ==> rfc_alpn(old(self).region().subrange(start as int, old(self).blen() as int)) is Some,
        ensures
            final(self).wf(),
            final(self).blen() == old(self).blen(),
            final(self).cap() == old(self).cap(),
            final(self).region() == old(self).region(),
            final(self).on(fi as int),
            final(self).bytes(fi as int) == old(self).region().subrange(start as int, old(self).blen() as int),
            forall|i: int| 0 <= i < 10 && i != fi ==> final(self).bytes(i) == old(self).bytes(i) && final(self).on(i) == old(self).on(i),
    {
        proof { self.buf.lemma_wf(); }
        let n = self.buf.len();
        self.f[fi as usize] = Fld { on: true, off: start as u32, len: (n - start) as u32 };
        proof {
            assert forall|i: int| 0 <= i < 10 && i != fi implies self.bytes(i) == old(self).bytes(i) by {}
            assert(self.bytes(fi as int) =~= old(self).region().subrange(start as int, old(self).blen() as int));
            assert forall|i: int| 0 <= i < 10 implies (#[trigger] self.f@[i]).on ==> self.f@[i].off as int + self.f@[i].len as int <= self.buf@.len() by {
                if i != fi { assert(self.f@[i] == old(self).f@[i]); }
            }
        }
    }

    pub fn on_fld(&self, fi: u8) -> (r: bool)
        requires fi < 10,
        ensures r == self.on(fi as int),
    { self.f[fi as usize].on }

    /// Field byte count.
    pub fn len8(&self, fi: u8) -> (r: u32)
        requires self.wf(), fi < 10,
        ensures r as nat == self.bytes(fi as int).len(),
    {
        let f = self.f[fi as usize];
        if f.on { f.len } else { 0 }
    }

    pub fn get8(&self, fi: u8, i: u32) -> (r: Option<u8>)
        requires self.wf(), fi < 10,
        ensures r == (if i < self.bytes(fi as int).len() { Some(self.bytes(fi as int)[i as int]) } else { None::<u8> }),
    {
        proof { self.buf.lemma_wf(); }
        let f = self.f[fi as usize];
        if f.on && i < f.len {
            Some(*self.buf.index((f.off + i) as usize))
        } else {
            None
        }
    }

    pub fn get16(&self, fi: u8, i: u32) -> (r: Option<u16>)
        requires self.wf(), fi < 10,
        ensures r == (if i < u16s(self.bytes(fi as int)).len() { Some(u16s(self.bytes(fi as int))[i as int]) } else { None::<u16> }),
    {
        proof { self.buf.lemma_wf(); }
        let f = self.f[fi as usize];
        if f.on && i < f.len / 2 {
            let o = (f.off + 2 * i) as usize;
            let hi = *self.buf.index(o);
            let lo = *self.buf.index(o + 1);
            proof {
                let b = self.bytes(fi as int);
                assert(b.skip(2 * i as int)[0] == self.buf@[o as int]);
                assert(b.skip(2 * i as int)[1] == self.buf@[o as int + 1]);
            }
            Some((hi as u16) * 256 + lo as u16)
        } else {
            None
        }
    }

    pub closed spec fn tp_view(&self) -> Seq<u8> { self.bytes(F_TP as int) }

    pub fn tp(&self) -> (r: &[u8])
        requires self.wf(),
        ensures r@ == self.view().transport_params, r@.len() <= 0x1_0000,
    {
        proof { self.buf.lemma_wf(); }
        let f = self.f[F_TP as usize];
        let s = self.buf.as_slice();
        if f.on {
            vstd::slice::slice_subrange(s, f.off as usize, (f.off + f.len) as usize)
        } else {
            vstd::slice::slice_subrange(s, 0, 0)
        }
    }

    pub proof fn lemma_blen(&self)
        ensures self.region().len() == self.blen(),
    {}

    pub proof fn lemma_lens(&self)
        requires self.wf(),
        ensures
            forall|i: int| 0 <= i < 10 ==> (#[trigger] self.bytes(i)).len() <= 0x1_0000,
            forall|i: int| 0 <= i < 10 ==> (#[trigger] self.bytes_pub(i)).len() <= 0x1_0000,
    {
        self.buf.lemma_wf();
        assert forall|i: int| 0 <= i < 10 implies (#[trigger] self.bytes(i)).len() <= 0x1_0000 by {
            if self.f@[i].on {
                assert(self.bytes(i).len() == self.f@[i].len as int);
            }
        }
    }

    pub proof fn lemma_ref(&self, cfg: CfgTable, t: u16)
        requires self.wf(), is_l16(t),
        ensures l16_ref(ChEnv { cfg, k: Some(self.view()) }, t) == u16s(self.bytes(l16_fld(t) as int)),
    {
        self.lemma_view();
        if !self.on(F_SG as int) { }
        if t == EXT_SUPPORTED_VERSIONS {
            assert(F_SV == 3);
        } else if t == EXT_SUPPORTED_GROUPS {
            assert(F_SG == 4);
        } else if t == EXT_SIGNATURE_ALGORITHMS {
            assert(F_SA == 5);
        } else {
            assert(F_SC == 6);
        }
    }

    /// The view's fields as bytes: what the compares read.
    pub proof fn lemma_view(&self)
        requires self.wf(),
        ensures
            self.view().random == self.bytes(F_RND as int),
            self.view().legacy_session_id == self.bytes(F_SID as int),
            self.view().cipher_suites == u16s(self.bytes(F_CS as int)),
            self.view().versions == u16s(self.bytes(F_SV as int)),
            opt_or(self.view().groups) == u16s(self.bytes(F_SG as int)),
            self.view().sig_algs == u16s(self.bytes(F_SA as int)),
            opt_or(self.view().sig_algs_cert) == u16s(self.bytes(F_SC as int)),
            kv_al(self.view()) == self.bytes(F_AL as int),
            host_or(self.view().server_name) == self.bytes(F_SN as int),
            self.view().transport_params == self.bytes(F_TP as int),
            (self.view().groups is Some) == self.on(F_SG as int),
            (self.view().sig_algs_cert is Some) == self.on(F_SC as int),
            (self.view().alpn is Some) == self.on(F_AL as int),
            self.on(F_AL as int) ==> self.view().alpn == rfc_alpn(self.bytes(F_AL as int)),
            (self.view().server_name is Some) == self.on(F_SN as int),
    {
        if self.on(F_AL as int) {
            lemma_alpn_canonical(self.bytes(F_AL as int));
        }
        if !self.on(F_SG as int) { assert(self.bytes(F_SG as int) =~= Seq::<u8>::empty()); assert(u16s(Seq::<u8>::empty()) =~= Seq::<u16>::empty()); }
        if !self.on(F_SC as int) { assert(self.bytes(F_SC as int) =~= Seq::<u8>::empty()); assert(u16s(Seq::<u8>::empty()) =~= Seq::<u16>::empty()); }
    }
}

} // verus!
