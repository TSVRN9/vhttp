//! `RwS`'s exec mirror: the bytes of the extensions CH2 must repeat. CH1's (keeping) parse pushes them into its
//! kept region and commits `F_X` (and `F_TP`, the first transport parameters' data, a slice of them); CH2's parse
//! compares them against CH1's, one byte at a time.
use super::env::*;
use super::kept::*;
use super::leaf::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::ch_raw::*;
use crate::codes::*;
#[allow(unused_imports)]
use crate::server::*;
#[allow(unused_imports)]
use crate::tp_held::*;
use vstd::prelude::*;

verus! {

pub fn ch2_may_change_x(t: u16) -> (r: bool)
    ensures r == ch2_may_change(t),
{
    t == EXT_KEY_SHARE || t == EXT_EARLY_DATA || t == EXT_COOKIE || t == EXT_PRE_SHARED_KEY || t == EXT_PADDING
}

/// `cm_add` against CH1's repeated-extension bytes.
fn cm_add_x(cm: &mut XCm, x: u8, env: &Env)
    requires old(cm).wf(), env.wf(),
    ensures final(cm).wf(), final(cm)@ == cm_add(rf_x(env.g@.k), old(cm)@, x),
{
    let c = cm.cnt();
    let ra = env.ra_x(c, Ghost(cm@.n));
    let ne = ne8(ra, x);
    cm.add(Ghost(rf_x(env.g@.k)), Ghost(x), ne);
}

pub struct XRw {
    pub e: XEc,
    pub keep: bool,
    pub d: Ghost<nat>,
    pub acc: Ghost<Seq<u8>>,
    pub cur: Ghost<Seq<u8>>,
    pub tp: Ghost<Option<Seq<u8>>>,
    pub tp_seen: bool,
    pub cm: XCm,
    /// A keeping parse: where the repeated bytes start in the region, and where the current entry starts.
    pub xstart: usize,
    pub estart: usize,
}

impl View for XRw {
    type V = RwS;
    open spec fn view(&self) -> RwS {
        RwS { e: self.e@, d: self.d@, keep: self.keep, acc: self.acc@, cur: self.cur@, tp: self.tp@ }
    }
}

impl XRw {
    pub closed spec fn wf(&self) -> bool {
        &&& self.e.wf() && self.cm.wf()
        &&& self.tp_seen == self.tp@ is Some
        &&& self.cur@.len() == self.e@.hv.k
        &&& self.e@.hv.k == 0 ==> self.e@.hv.n == 0
        &&& self.e@.hv.k < 2 ==> self.e@.lv == vc_init()
        &&& self.e@.hv.k >= 2 ==> self.e@.lv.k + 2 == self.e@.hv.k
        &&& self.e@.hv.k == 1 ==> self.cur@ == seq![self.e@.hv.n as u8]
        &&& self.e@.hv.k >= 2 ==> self.keep == !ch2_may_change(self.e@.hv.n as u16)
        &&& self.e@.hv.k >= 2 && self.keep ==> self.cur@.len() <= self.acc@.len()
            && self.acc@.skip(self.acc@.len() - self.cur@.len()) == self.cur@
    }

    /// The compare against CH1's bytes `rf` covers every repeated byte so far.
    pub open spec fn cmp_ok(&self, rf: Seq<u8>) -> bool { self.cm@ == cm_fold(rf, self.acc@) }

    /// CH1's region holds the repeated bytes from `xstart` (and a first type byte not yet decided).
    pub closed spec fn wf_k(&self, k: &ChKept) -> bool {
        &&& self.xstart <= k.blen()
        &&& k.region().skip(self.xstart as int) == self.acc@ + (if self.e@.hv.k == 1 { self.cur@ } else { Seq::<u8>::empty() })
        &&& (self.e@.hv.k == 1 || (self.e@.hv.k >= 2 && self.keep)) ==> self.estart as nat + self.cur@.len() == k.blen()
        &&& k.bytes(F_X as int) == self.acc@
        &&& k.on(F_TP as int) == self.tp@ is Some
        &&& self.tp@ is Some ==> k.bytes(F_TP as int) == self.tp@->Some_0
        &&& forall|i: int| 0 <= i < NF && k.on(i) ==> k.fend(i) <= self.xstart + self.acc@.len()
    }

    pub fn new() -> (r: XRw)
        ensures r.wf(), r@ == rw_init(), forall|rf: Seq<u8>| r.cmp_ok(rf),
    {
        let r = XRw {
            e: XEc::new(), keep: false, d: Ghost(0), acc: Ghost(Seq::empty()), cur: Ghost(Seq::empty()), tp: Ghost(None),
            tp_seen: false, cm: XCm::new(), xstart: 0, estart: 0,
        };
        proof { assert(r@ =~= rw_init()); }
        r
    }

    /// A keeping parse's extension block starts at the region's end (no extension field yet).
    pub fn start_k(&mut self, kept: &ChKept)
        requires
            old(self).wf(), old(self)@ == rw_init(), kept.wf(),
            !kept.on(F_X as int), !kept.on(F_TP as int),
        ensures
            final(self).wf(), final(self)@ == old(self)@, final(self).cm == old(self).cm, final(self).wf_k(kept),
    {
        self.xstart = kept.len();
        proof {
            kept.lemma_blen();
            kept.lemma_fend();
            assert(kept.region().skip(self.xstart as int) =~= Seq::<u8>::empty());
            assert(self.acc@ + Seq::<u8>::empty() =~= Seq::<u8>::empty());
            assert(kept.bytes(F_X as int) == Seq::<u8>::empty());
        }
    }

    /// A keeping parse's transport parameters so far (`rw_held`), a slice of its region.
    pub fn held<'k>(&self, kept: &'k ChKept) -> (r: Option<(&'k [u8], usize)>)
        requires self.wf(), kept.wf(), self.wf_k(kept),
        ensures
            r is Some == rw_held(self@) is Some,
            r matches Some((t, n)) ==> rw_held(self@) == Some((t@, n as nat)),
    {
        proof { kept.lemma_blen(); }
        if self.tp_seen {
            let t = kept.tp();
            Some((t, t.len()))
        } else if self.e.head4() && self.e.hv.n as u16 == EXT_QUIC_TRANSPORT_PARAMETERS {
            let t = kept.from(self.estart + 4);
            proof {
                let a = self.acc@;
                let r = kept.region();
                assert(a + Seq::<u8>::empty() =~= a);
                assert(a.skip(a.len() - self.cur@.len()) =~= r.skip(self.estart as int));
                assert(a.len() + self.xstart == r.len());
                assert(r.skip(self.xstart as int) == a);
                assert(self.cur@ == a.skip(a.len() - self.cur@.len()));
                assert(t@ =~= self.cur@.skip(4));
            }
            Some((t, self.e.lv.n as usize))
        } else {
            None
        }
    }

    /// The first type byte.
    fn step_h0(&mut self, b: u8, env: &Env, kept: &mut ChKept, keeps: bool)
        requires
            old(self).wf(), old(self).e@.hv.k == 0, env.wf(), old(self).cmp_ok(rf_x(env.g@.k)), old(kept).wf(),
            keeps ==> old(self).wf_k(old(kept)) && old(kept).blen() < old(kept).cap(),
        ensures
            final(self).wf(), final(self)@ == rw_step(old(self)@, b), final(self).cmp_ok(rf_x(env.g@.k)),
            final(self).xstart == old(self).xstart,
            keeps ==> final(self).wf_k(final(kept)) && final(kept).blen() == old(kept).blen() + 1,
            final(kept).wf(), final(kept).cap() == old(kept).cap(),
            forall|i: int| 0 <= i < NF ==> final(kept).bytes(i) == old(kept).bytes(i) && final(kept).on(i) == old(kept).on(i),
            !keeps ==> *final(kept) == *old(kept),
    {
        let ghost s0 = *self;
        let mut e2 = self.e.dup();
        e2.step(b, 2);
        if keeps {
            self.estart = kept.len();
            kept.push(b);
        }
        self.e = e2;
        self.cur = Ghost(self.cur@.push(b));
        proof {
            assert(s0.cur@ =~= Seq::<u8>::empty());
            assert(self.cur@ =~= seq![b]);
            assert(self@ =~= rw_step(s0@, b));
            if keeps {
                kept.lemma_blen();
                old(kept).lemma_blen();
                assert(kept.region().skip(self.xstart as int) =~= old(kept).region().skip(self.xstart as int).push(b));
                assert(s0.acc@ + Seq::<u8>::empty() =~= s0.acc@);
                assert(self.acc@ + self.cur@ =~= s0.acc@.push(b));
            }
        }
    }

    /// The second type byte: the entry is decided; a repeated one takes both type bytes, another gives back the first.
    fn step_h1(&mut self, b: u8, env: &Env, kept: &mut ChKept, keeps: bool)
        requires
            old(self).wf(), old(self).e@.hv.k == 1, env.wf(), old(self).cmp_ok(rf_x(env.g@.k)), old(kept).wf(),
            keeps ==> old(self).wf_k(old(kept)) && old(kept).blen() < old(kept).cap(),
        ensures
            final(self).wf(), final(self)@ == rw_step(old(self)@, b), final(self).cmp_ok(rf_x(env.g@.k)),
            final(self).xstart == old(self).xstart,
            keeps ==> final(self).wf_k(final(kept)) && final(kept).blen() <= old(kept).blen() + 1,
            final(kept).wf(), final(kept).cap() == old(kept).cap(),
            forall|i: int| 0 <= i < 3 ==> final(kept).bytes(i) == old(kept).bytes(i) && final(kept).on(i) == old(kept).on(i),
            !keeps ==> *final(kept) == *old(kept),
    {
        let ghost s0 = *self;
        let ghost rf = rf_x(env.g@.k);
        proof { self.e.hv.lemma_n(); }
        let b0 = self.e.hv.n as u8;
        let mut e2 = self.e.dup();
        e2.step(b, 2);
        let keep = !ch2_may_change_x(e2.hv.n as u16);
        if keep {
            cm_add_x(&mut self.cm, b0, env);
            cm_add_x(&mut self.cm, b, env);
            if keeps {
                kept.push(b);
                proof { kept.lemma_blen(); }
                kept.commit(F_X, self.xstart);
            }
            self.acc = Ghost(self.acc@.push(b0).push(b));
        } else {
            if keeps {
                proof {
                    kept.lemma_blen();
                    kept.lemma_fend();
                    assert(kept.region().skip(self.xstart as int).len() == self.acc@.len() + 1);
                }
                kept.pop();
            }
        }
        self.keep = keep;
        self.e = e2;
        self.cur = Ghost(self.cur@.push(b));
        proof {
            assert(b0 == s0.e@.hv.n as u8);
            assert(self@ =~= rw_step(s0@, b));
            if keep {
                lemma_cm_push(rf, s0.acc@, b0);
                lemma_cm_push(rf, s0.acc@.push(b0), b);
                assert(self.cur@ =~= seq![b0, b]);
                assert(self.acc@.skip(self.acc@.len() - 2) =~= self.cur@);
            }
            if keeps {
                kept.lemma_blen();
                old(kept).lemma_blen();
                let r0 = old(kept).region().skip(s0.xstart as int);
                assert(r0 == s0.acc@ + seq![b0]);
                if keep {
                    assert(kept.region().skip(self.xstart as int) =~= r0.push(b));
                    assert(self.acc@ + Seq::<u8>::empty() =~= s0.acc@.push(b0).push(b));
                } else {
                    assert(kept.region().skip(self.xstart as int) =~= r0.drop_last());
                    assert(s0.acc@ + Seq::<u8>::empty() =~= r0.drop_last());
                }
            }
        }
    }

    /// A length or data byte; at the entry's end a keeping parse commits the bytes (and the first transport
    /// parameters' data).
    fn step_body(&mut self, b: u8, env: &Env, kept: &mut ChKept, keeps: bool)
        requires
            old(self).wf(), old(self).e@.hv.k >= 2, env.wf(), old(self).cmp_ok(rf_x(env.g@.k)), old(kept).wf(),
            keeps ==> old(self).wf_k(old(kept)) && old(kept).blen() < old(kept).cap(),
        ensures
            final(self).wf(), final(self)@ == rw_step(old(self)@, b), final(self).cmp_ok(rf_x(env.g@.k)),
            final(self).xstart == old(self).xstart,
            keeps ==> final(self).wf_k(final(kept)) && final(kept).blen() <= old(kept).blen() + 1,
            final(kept).wf(), final(kept).cap() == old(kept).cap(),
            forall|i: int| 0 <= i < 3 ==> final(kept).bytes(i) == old(kept).bytes(i) && final(kept).on(i) == old(kept).on(i),
            !keeps ==> *final(kept) == *old(kept),
    {
        let ghost s0 = *self;
        let ghost rf = rf_x(env.g@.k);
        let ghost k0 = *kept;
        let mut e2 = self.e.dup();
        e2.step(b, 2);
        if self.keep {
            cm_add_x(&mut self.cm, b, env);
            if keeps {
                kept.push(b);
                proof { kept.lemma_blen(); }
                kept.commit(F_X, self.xstart);
            }
            self.acc = Ghost(self.acc@.push(b));
        }
        let ghost cur2 = self.cur@.push(b);
        let ghost k1 = *kept;
        proof {
            if s0.keep { lemma_cm_push(rf, s0.acc@, b); }
            assert(e2@.hv.k == s0.e@.hv.k + 1);
            assert(e2@.lv.k + 2 == e2@.hv.k);
            assert(e2@.hv.n == s0.e@.hv.n);
            if s0.keep {
                assert(self.acc@.skip(self.acc@.len() - cur2.len()) =~= cur2);
            }
            if keeps {
                kept.lemma_blen();
                k0.lemma_blen();
                if s0.keep {
                    assert(kept.region().skip(self.xstart as int) =~= k0.region().skip(s0.xstart as int).push(b));
                    assert(s0.acc@ + Seq::<u8>::empty() =~= s0.acc@);
                    assert(self.acc@ + Seq::<u8>::empty() =~= self.acc@);
                }
            }
        }
        if e2.done(2) {
            let ty = e2.hv.n as u16;
            if ty == EXT_QUIC_TRANSPORT_PARAMETERS && !self.tp_seen {
                proof {
                    assert(self.keep);
                    assert(cur2.len() >= 4);
                }
                if keeps {
                    proof {
                        kept.lemma_blen();
                        k0.lemma_blen();
                        assert(self.estart + cur2.len() == kept.blen());
                    }
                    kept.commit(F_TP, self.estart + 4);
                }
                self.tp = Ghost(Some(cur2.skip(4)));
                self.tp_seen = true;
            }
            self.d = Ghost(self.d@ + e2@.hv.k);
            self.cur = Ghost(Seq::empty());
            self.e = XEc::new();
            proof {
                assert(self@ =~= rw_step(s0@, b));
                if keeps {
                    kept.lemma_blen();
                    k1.lemma_blen();
                    if s0.keep {
                        assert(k1.region().subrange(self.xstart as int, k1.blen() as int) =~= k1.region().skip(self.xstart as int));
                        let a = self.acc@;
                        assert(k1.region().subrange(self.estart as int, k1.blen() as int)
                            =~= a.skip(a.len() - cur2.len()));
                        assert(k1.region().subrange(self.estart + 4, k1.blen() as int) =~= cur2.skip(4));
                    }
                    assert(self.acc@ + Seq::<u8>::empty() =~= self.acc@);
                }
            }
        } else {
            self.e = e2;
            self.cur = Ghost(cur2);
            proof {
                assert(self@ =~= rw_step(s0@, b));
            }
        }
    }

    /// `rw_step`.
    pub fn step(&mut self, b: u8, env: &Env, kept: &mut ChKept, keeps: bool)
        requires
            old(self).wf(), env.wf(), old(self).cmp_ok(rf_x(env.g@.k)), old(kept).wf(),
            keeps ==> old(self).wf_k(old(kept)) && old(kept).blen() < old(kept).cap(),
        ensures
            final(self).wf(), final(self)@ == rw_step(old(self)@, b), final(self).cmp_ok(rf_x(env.g@.k)),
            final(self).xstart == old(self).xstart,
            keeps ==> final(self).wf_k(final(kept)) && final(kept).blen() <= old(kept).blen() + 1,
            final(kept).wf(), final(kept).cap() == old(kept).cap(),
            forall|i: int| 0 <= i < 3 ==> final(kept).bytes(i) == old(kept).bytes(i) && final(kept).on(i) == old(kept).on(i),
            !keeps ==> *final(kept) == *old(kept),
    {
        if self.e.hv.kis(0) {
            self.step_h0(b, env, kept, keeps);
        } else if self.e.hv.kis(1) {
            self.step_h1(b, env, kept, keeps);
        } else {
            self.step_body(b, env, kept, keeps);
        }
    }

    /// `acc != rf` at the end, for CH1's bytes `rf` of `rlen` bytes.
    pub fn ne(&self, Ghost(rf): Ghost<Seq<u8>>, rlen: u32) -> (r: bool)
        requires self.wf(), self.cmp_ok(rf), rlen as nat == rf.len(), rlen < u32::MAX,
        ensures r == (self.acc@ != rf),
    {
        proof { lemma_cm_ne(rf, self.acc@); }
        self.cm.ne::<u8>(Ghost(rf), rlen)
    }

    /// A keeping parse's kept fields are the repeated bytes and the transport parameters.
    pub proof fn lemma_kept(&self, k: &ChKept)
        requires self.wf_k(k),
        ensures
            k.bytes(F_X as int) == self.acc@,
            k.on(F_TP as int) == self.tp@ is Some,
            self.tp@ is Some ==> k.bytes(F_TP as int) == self.tp@->Some_0,
    {}
}

} // verus!
