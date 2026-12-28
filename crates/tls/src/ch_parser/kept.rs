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
use byteq::budget::Room;
use byteq::capvec::CapVec;
use vstd::prelude::*;

verus! {

pub const F_RND: u8 = 0;
pub const F_SID: u8 = 1;
pub const F_CS: u8 = 2;
/// CH1's repeated-extension bytes (`ChKeptView::exts`).
pub const F_X: u8 = 3;
pub const F_TP: u8 = 4;
/// The field count.
pub const NF: usize = 5;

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
    f: [Fld; NF],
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

    /// Where field `i` ends in the region.
    pub closed spec fn fend(&self, i: int) -> nat { (self.f@[i].off + self.f@[i].len) as nat }

    pub closed spec fn region(&self) -> Seq<u8> { self.buf@ }

    pub closed spec fn blen(&self) -> nat { self.buf@.len() }

    pub closed spec fn cap(&self) -> nat { self.buf.cap() }

    pub closed spec fn wf(&self) -> bool {
        &&& self.buf.wf()
        &&& self.buf.cap() <= KEPT_CAP
        &&& self.buf@.len() <= self.buf.cap()
        &&& forall|i: int| 0 <= i < NF ==> (#[trigger] self.f@[i]).on ==> self.f@[i].off as int + self.f@[i].len as int <= self.buf@.len()
    }

    pub closed spec fn view(&self) -> ChKeptView {
        ChKeptView {
            random: self.bytes(F_RND as int),
            legacy_session_id: self.bytes(F_SID as int),
            cipher_suites: u16s(self.bytes(F_CS as int)),
            transport_params: self.bytes(F_TP as int),
            exts: self.bytes(F_X as int),
        }
    }

    pub fn new(cap: usize, Tracked(rm): Tracked<&mut Room>) -> (r: ChKept)
        requires cap <= KEPT_CAP, cap <= old(rm).bytes(),
        ensures r.wf(), r.blen() == 0, r.cap() == cap, forall|i: int| 0 <= i < NF ==> !r.on(i),
            final(rm).bytes() == old(rm).bytes() - cap,
    {
        proof {
            byteq::capvec::lemma_slot_bytes();
            assert(cap * byteq::capvec::slot_bytes::<u8>() == cap);
        }
        let r = ChKept { buf: CapVec::new_in(cap, Tracked(rm)), f: [Fld { on: false, off: 0, len: 0 }; NF] };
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
            forall|i: int| 0 <= i < NF ==> final(self).bytes(i) == old(self).bytes(i) && final(self).on(i) == old(self).on(i)
                && final(self).fend(i) == old(self).fend(i),
    {
        self.buf.push(b);
        proof {
            self.buf.lemma_wf();
            assert forall|i: int| 0 <= i < NF implies self.bytes(i) == old(self).bytes(i) by {
                if self.f@[i].on {
                    assert(self.buf@.subrange(self.f@[i].off as int, self.f@[i].off as int + self.f@[i].len as int)
                        =~= old(self).buf@.subrange(self.f@[i].off as int, self.f@[i].off as int + self.f@[i].len as int));
                }
            }
        }
    }

    /// The last byte leaves the region (no field holds it).
    pub fn pop(&mut self)
        requires
            old(self).wf(), old(self).blen() > 0,
            forall|i: int| 0 <= i < NF && old(self).on(i) ==> old(self).fend(i) < old(self).blen(),
        ensures
            final(self).wf(),
            final(self).blen() + 1 == old(self).blen(),
            final(self).cap() == old(self).cap(),
            final(self).region() == old(self).region().drop_last(),
            forall|i: int| 0 <= i < NF ==> final(self).bytes(i) == old(self).bytes(i) && final(self).on(i) == old(self).on(i)
                && final(self).fend(i) == old(self).fend(i),
    {
        let _ = self.buf.pop();
        proof {
            assert forall|i: int| 0 <= i < NF && (#[trigger] self.f@[i]).on implies
                self.f@[i].off as int + self.f@[i].len as int <= self.buf@.len() by {
                assert(old(self).on(i) && old(self).fend(i) < old(self).blen());
            }
            assert forall|i: int| 0 <= i < NF implies self.bytes(i) == old(self).bytes(i) by {
                if self.f@[i].on {
                    assert(old(self).on(i) && old(self).fend(i) < old(self).blen());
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
            fi < NF as u8,
            start <= old(self).blen(),
        ensures
            final(self).wf(),
            final(self).blen() == old(self).blen(),
            final(self).cap() == old(self).cap(),
            final(self).region() == old(self).region(),
            final(self).on(fi as int),
            final(self).bytes(fi as int) == old(self).region().subrange(start as int, old(self).blen() as int),
            final(self).fend(fi as int) == old(self).blen(),
            forall|i: int| 0 <= i < NF && i != fi ==> final(self).bytes(i) == old(self).bytes(i) && final(self).on(i) == old(self).on(i)
                && final(self).fend(i) == old(self).fend(i),
    {
        proof { self.buf.lemma_wf(); }
        let n = self.buf.len();
        self.f[fi as usize] = Fld { on: true, off: start as u32, len: (n - start) as u32 };
        proof {
            assert forall|i: int| 0 <= i < NF && i != fi implies self.bytes(i) == old(self).bytes(i) by {}
            assert(self.bytes(fi as int) =~= old(self).region().subrange(start as int, old(self).blen() as int));
            assert forall|i: int| 0 <= i < NF implies (#[trigger] self.f@[i]).on ==> self.f@[i].off as int + self.f@[i].len as int <= self.buf@.len() by {
                if i != fi { assert(self.f@[i] == old(self).f@[i]); }
            }
        }
    }

    pub fn on_fld(&self, fi: u8) -> (r: bool)
        requires fi < NF as u8,
        ensures r == self.on(fi as int),
    { self.f[fi as usize].on }

    /// Field byte count.
    pub fn len8(&self, fi: u8) -> (r: u32)
        requires self.wf(), fi < NF as u8,
        ensures r as nat == self.bytes(fi as int).len(),
    {
        let f = self.f[fi as usize];
        if f.on { f.len } else { 0 }
    }

    pub fn get8(&self, fi: u8, i: u32) -> (r: Option<u8>)
        requires self.wf(), fi < NF as u8,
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
        requires self.wf(), fi < NF as u8,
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

    /// The region's bytes from `o`.
    pub fn from(&self, o: usize) -> (r: &[u8])
        requires self.wf(), o <= self.blen(),
        ensures r@ == self.region().skip(o as int),
    {
        proof { self.buf.lemma_wf(); }
        let s = self.buf.as_slice();
        let r = vstd::slice::slice_subrange(s, o, s.len());
        assert(r@ =~= self.region().skip(o as int));
        r
    }

    pub fn tp(&self) -> (r: &[u8])
        requires self.wf(),
        ensures r@ == self.view().transport_params, r@ == self.bytes(F_TP as int), r@.len() <= 0x1_0000,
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
        ensures self.region().len() == self.blen(), self.wf() ==> self.blen() <= KEPT_CAP,
    {}

    /// A field present lies within the region; an absent one is empty.
    pub proof fn lemma_fend(&self)
        requires self.wf(),
        ensures
            forall|i: int| 0 <= i < NF && self.on(i) ==> self.fend(i) <= self.blen(),
            forall|i: int| 0 <= i < NF && !self.on(i) ==> self.bytes(i) == Seq::<u8>::empty(),
    {}

    pub proof fn lemma_lens(&self)
        requires self.wf(),
        ensures
            forall|i: int| 0 <= i < NF ==> (#[trigger] self.bytes(i)).len() <= 0x1_0000,
            forall|i: int| 0 <= i < NF ==> (#[trigger] self.bytes_pub(i)).len() <= 0x1_0000,
    {
        self.buf.lemma_wf();
        assert forall|i: int| 0 <= i < NF implies (#[trigger] self.bytes(i)).len() <= 0x1_0000 by {
            if self.f@[i].on {
                assert(self.bytes(i).len() == self.f@[i].len as int);
            }
        }
    }

    /// The view's fields as bytes: what the compares read.
    pub proof fn lemma_view(&self)
        requires self.wf(),
        ensures
            self.view().random == self.bytes(F_RND as int),
            self.view().legacy_session_id == self.bytes(F_SID as int),
            self.view().cipher_suites == u16s(self.bytes(F_CS as int)),
            self.view().transport_params == self.bytes(F_TP as int),
            self.view().exts == self.bytes(F_X as int),
    {
    }
}

} // verus!
