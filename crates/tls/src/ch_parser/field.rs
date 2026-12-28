//! Exec mirror of the field layer (`ChS`): legacy_version and random, session id, cipher suites, compression, and the
//! extension block, byte by byte. Bounded fields are real; payloads (pre, raw, sid, comp, cs list) are ghost.
use super::env::*;
use super::ext::*;
use super::kept::*;
use super::leaf::*;
use super::out::*;
use super::raw::*;
use super::sums::*;
#[allow(unused_imports)]
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::ch_raw::*;
use crate::client_hello::SpecClientHello;
use crate::codes::*;
#[allow(unused_imports)]
use crate::pl::*;
use byteq::budget::Room;
use vstd::prelude::*;

verus! {

/// What the kept region holds before the extension block of `s` (random, session id, cipher suites so far).
pub open spec fn tail2(pre: Seq<u8>) -> Seq<u8> {
    if pre.len() >= 2 { pre.skip(2) } else { Seq::empty() }
}

pub struct XChS {
    pub ch1: Ghost<Option<ChKeptView>>,
    pub keeps: bool,
    pub ph: u8,
    pub pre_n: u32,
    pub pre: Ghost<Seq<u8>>,
    pub pre0: u8,
    pub ver: u16,
    pub v: XVc,
    pub rn: u32,
    pub first: u8,
    pub raw: Ghost<Seq<u8>>,
    pub cs: XU16,
    pub cscont: Ghost<Seq<u8>>,
    pub sid: Ghost<Seq<u8>>,
    pub sid_n: u32,
    pub comp: Ghost<Seq<u8>>,
    pub comp_ok: bool,
    pub xv: XVc,
    pub xl: XExt,
    pub xw: XRw,
    pub bad: bool,
    pub csm: XLSum,
    pub rnd: XCm,
    pub sidc: XCm,
}

impl View for XChS {
    type V = ChS;
    open spec fn view(&self) -> ChS {
        ChS {
            ch1: self.ch1@, ph: self.ph as nat, pre: self.pre@, v: self.v@, raw: self.raw@, cs: self.cs@,
            sid: self.sid@, comp: self.comp@, xb: XbS { v: self.xv@, l: self.xl@, w: self.xw@ }, bad: self.bad, csm: self.csm@,
        }
    }
}

impl XChS {
    /// The scalar fields agree with their ghost payloads.
    pub closed spec fn wf_a(&self) -> bool {
        &&& self.ph <= 4
        &&& self.pre_n as nat == self.pre@.len() && self.pre_n <= 34
        &&& self.ph == 0 ==> self.pre_n < 34 && !self.bad
        &&& self.ph >= 1 ==> self.pre_n == 34
        &&& self.bad ==> self.ph < 4
        &&& self.pre_n >= 1 ==> self.pre0 == self.pre@[0]
        &&& self.pre_n >= 2 ==> self.ver as nat == be(self.pre@, 2)
        &&& self.rn as nat == self.raw@.len() && self.rn <= 255
        &&& self.rn >= 1 ==> self.first == self.raw@[0]
        &&& self.ph >= 2 ==> self.sid_n as nat == self.sid@.len() && self.sid_n <= 32
        &&& self.ph < 2 ==> self.sid@ == Seq::<u8>::empty()
        &&& self.ph < 4 ==> self.comp@ == Seq::<u8>::empty()
        &&& self.ph >= 4 ==> self.comp_ok == (self.comp@ == seq![0u8])
        &&& self.ph == 2 ==> self.rn == 0
        &&& (self.ph == 1 || self.ph == 3) ==> self.rn as nat == (if self.v@.k >= 1 { mn((self.v@.k - 1) as nat, self.v@.n) } else { 0 })
    }

    /// The cursors and summaries are well-formed and agree with the spec's.
    pub closed spec fn wf_b(&self) -> bool {
        &&& self.v.wf() && self.xv.wf() && self.csm.wf() && self.rnd.wf() && self.sidc.wf() && self.xl.wf()
        &&& self.xl.kk == self.ch1
        &&& self.xw.wf() && self.xw.cmp_ok(rf_x(self.ch1@))
        &&& (self.ph == 1 || self.ph == 3) ==> self.v@.n < 0x100
        &&& self.ph == 2 ==> self.v@.n < 0x1_0000
        &&& (1 <= self.ph <= 3 && self.v@.k >= ph_w(self.ph as nat)) ==> ph_len_ok(self.ph as nat, self.v@.n)
        &&& self.ph < 2 ==> self.cs@ == u16_init() && self.cscont@ == Seq::<u8>::empty()
        &&& self.ph >= 2 ==> self.cs@ == u16_run(u16_init(), self.cscont@)
        &&& self.ph == 2 ==> self.cscont@.len() == (if self.v@.k >= 2 { mn((self.v@.k - 2) as nat, self.v@.n) } else { 0 })
        &&& self.ph >= 3 ==> self.cscont@.len() % 2 == 0
        &&& self.csm@ == lsum_fold(cs_lp(self.ch1@), self.cs@.list)
        &&& self.rnd@ == cm_fold(rf_rnd(self.ch1@), tail2(self.pre@))
        &&& self.sidc@ == cm_fold(rf_sid(self.ch1@), if self.ph == 1 { self.raw@ } else if self.ph >= 2 { self.sid@ } else { Seq::empty() })
        &&& self.ph < 4 ==> self.xv@ == vc_init() && self.xl@ == extl_init() && self.xw@ == rw_init()
        &&& self.xv@.k <= 2 ==> self.xl@ == extl_init() && self.xw@ == rw_init()
        &&& self.ph < 4 ==> forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] self.xl.slot_v(tag)) is None
        &&& self.ph == 0 ==> self.v@ == vc_init() && self.raw@ == Seq::<u8>::empty()
    }

    pub open spec fn wf(&self) -> bool { self.wf_a() && self.wf_b() }

    /// The heap bytes `XChS` owns, a term per field (CMEM-R1): the extension machine's bitmap; every other field owns no
    /// heap (the `needs_drop` assert at the end of this file).
    pub closed spec fn heap_bytes(&self) -> nat {
        let XChS {
            ch1: _, keeps: _, ph: _, pre_n: _, pre: _, pre0: _, ver: _, v: _, rn: _, first: _, raw: _, cs: _, cscont: _,
            sid: _, sid_n: _, comp: _, comp_ok: _, xv: _, xl, xw: _, bad: _, csm: _, rnd: _, sidc: _,
        } = *self;
        xl.heap_bytes()
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() == crate::ch_parser::BITMAP_BYTES,
    {
        self.lemma_xl();
        self.xl.lemma_heap();
    }

    /// CH1's kept copy holds what this parse has handed it (a keeping parser).
    pub closed spec fn wf_c(&self, k: &ChKept) -> bool {
        self.keeps ==> {
            &&& k.cap() == KEPT_CAP
            &&& self.ph < 4 ==> forall|i: int| 3 <= i < NF ==> !k.on(i)
            &&& self.ph >= 4 ==> self.xw.wf_k(k)
            &&& !self.bad ==> {
                &&& self.ph == 0 ==> k.region() == tail2(self.pre@)
                &&& self.ph >= 1 ==> k.on(F_RND as int) && k.bytes(F_RND as int) == tail2(self.pre@)
                &&& self.ph == 1 ==> k.region() == tail2(self.pre@) + self.raw@
                &&& self.ph >= 2 ==> k.on(F_SID as int) && k.bytes(F_SID as int) == self.sid@
                &&& self.ph == 2 ==> k.region() == tail2(self.pre@) + self.sid@ + self.cscont@
                &&& self.ph >= 3 ==> k.on(F_CS as int) && k.bytes(F_CS as int) == self.cscont@
            }
        }
    }

    /// A keeping parse's transport parameters so far.
    pub fn held<'k>(&self, kept: &'k ChKept) -> (r: Option<(&'k [u8], usize)>)
        requires self.wf(), kept.wf(), self.wf_c(kept), self.keeps,
        ensures
            r is Some == crate::tp_held::rw_held(self@.xb.w) is Some,
            r matches Some((t, n)) ==> crate::tp_held::rw_held(self@.xb.w) == Some((t@, n as nat)),
    {
        if self.ph < 4 {
            None
        } else {
            self.xw.held(kept)
        }
    }

    pub proof fn lemma_xl(&self)
        requires self.wf(),
        ensures
            self.xl.wf(), self.xl.kk == self.ch1,
            self.ph < 4 ==> self.xl@ == extl_init() && forall|t: u8| 1 <= t <= 12 ==> (#[trigger] self.xl.slot_v(t)) is None,
    {}

    /// A fresh parse links to an empty region.
    pub proof fn lemma_c_init(&self, k: &ChKept)
        requires
            self.wf(), self.ph == 0, self.pre@ == Seq::<u8>::empty(), k.wf(), k.blen() == 0,
            forall|i: int| 0 <= i < NF ==> !k.on(i), self.keeps ==> k.cap() == KEPT_CAP,
        ensures self.wf_c(k),
    {
        k.lemma_blen();
        assert(k.region() =~= Seq::<u8>::empty());
        assert(tail2(self.pre@) =~= Seq::<u8>::empty());
    }

    /// A fresh non-keeping parse is armed to compare against `k`.
    pub fn arm(&mut self, Ghost(k): Ghost<ChKeptView>)
        requires old(self).wf(), old(self).ph == 0, old(self).pre@ == Seq::<u8>::empty(), !old(self).keeps,
        ensures
            final(self).wf(), final(self)@ == ch_init(Some(k)), !final(self).keeps, final(self).ph == 0,
            forall|d: Seq<u16>| final(self).xl.tab_ok(d),
            forall|kp: &ChKept| final(self).wf_c(kp),
    {
        proof { self.lemma_xl(); }
        self.xl.set_kk(Ghost(Some(k)));
        self.ch1 = Ghost(Some(k));
        proof {
            assert(tail2(self.pre@) =~= Seq::<u8>::empty());
            assert(self.wf_a());
            assert(self.wf_b());
            assert(self@ =~= ch_init(Some(k)));
        }
    }

    pub fn new(keeps: bool, Tracked(rm): Tracked<&mut Room>) -> (r: XChS)
        requires
            old(rm).bytes() >= 8192,
        ensures
            final(rm).bytes() == old(rm).bytes() - 8192,
            r.wf(), r@ == ch_init(None), r.keeps == keeps, r.ph == 0, forall|d: Seq<u16>| r.xl.tab_ok(d),
    {
        let r = XChS {
            ch1: Ghost(None), keeps, ph: 0, pre_n: 0, pre: Ghost(Seq::empty()), pre0: 0, ver: 0, v: XVc::new(), rn: 0, first: 0,
            raw: Ghost(Seq::empty()), cs: XU16::new(), cscont: Ghost(Seq::empty()), sid: Ghost(Seq::empty()), sid_n: 0,
            comp: Ghost(Seq::empty()), comp_ok: false, xv: XVc::new(), xl: XExt::new(Tracked(rm)), xw: XRw::new(), bad: false, csm: XLSum::new(),
            rnd: XCm::new(), sidc: XCm::new(),
        };
        r
    }
}


impl XChS {
    /// Phase 0: legacy_version and random.
    fn step_pre(&mut self, b: u8, env: &Env, kept: &mut ChKept)
        requires
            old(self).wf(), old(self).wf_c(old(kept)), old(kept).wf(), env.wf(), env.g@.k == old(self).ch1@,
            old(self).ph == 0,
            old(self).keeps ==> old(kept).blen() < old(kept).cap(),
        ensures
            final(self).wf(), final(self).wf_c(final(kept)), final(kept).wf(), final(kept).cap() == old(kept).cap(),
            final(kept).blen() <= old(kept).blen() + 1,
            final(self)@ == ch_step(env.g@.cfg, old(self)@, b),
            final(self).keeps == old(self).keeps, final(self).xl == old(self).xl,
    {
        let n = self.pre_n;
        let ghost s0 = *self;
        if n == 0 {
            self.pre0 = b;
        } else if n == 1 {
            self.ver = (self.pre0 as u16) * 256 + b as u16;
        } else {
            let c = self.rnd.cnt();
            let ra = env.ra_rnd(c, Ghost(self.rnd@.n));
            let ne = ne8(ra, b);
            self.rnd.add(Ghost(rf_rnd(env.g@.k)), Ghost(b), ne);
            if self.keeps { kept.push(b); }
        }
        self.pre = Ghost(self.pre@.push(b));
        self.pre_n = n + 1;
        if n + 1 == 34 {
            self.ph = 1;
            if self.keeps {
                proof { kept.lemma_blen(); }
                kept.commit(F_RND, 0);
            }
        }
        proof {
            let p = s0.pre@;
            assert(self.pre@ == p.push(b));
            if n >= 2 {
                assert(tail2(p.push(b)) =~= tail2(p).push(b));
                lemma_cm_push(rf_rnd(env.g@.k), tail2(p), b);
            } else {
                assert(tail2(p.push(b)) =~= Seq::<u8>::empty());
            }
            assert(self@ =~= ch_step(env.g@.cfg, s0@, b));
            if self.keeps {
                assert(kept.cap() == KEPT_CAP);
                assert(self.ph < 4 ==> forall|i: int| 3 <= i < NF ==> !kept.on(i));
                assert(!self.bad ==> self.ph == 0 ==> kept.region() == tail2(self.pre@));
                assert(!self.bad ==> self.ph >= 1 ==> kept.on(F_RND as int) && kept.bytes(F_RND as int) == tail2(self.pre@));
                assert(!self.bad ==> self.ph == 1 ==> kept.region() == tail2(self.pre@) + self.raw@);
            }
        }
    }
}


/// The state after a vector byte that did not end the vector (`v2` the stepped cursor).
pub open spec fn vec_mid(s: ChS, b: u8) -> ChS {
    let w = ph_w(s.ph);
    let v2 = vc_step(s.v, b, w);
    let raw2 = if vc_body(s.v, w) && s.ph != 2 { s.raw.push(b) } else { s.raw };
    let cs2 = if vc_body(s.v, w) && s.ph == 2 { u16_step(s.cs, b) } else { s.cs };
    let csm2 = if vc_body(s.v, w) && s.ph == 2 && s.cs.odd {
        lsum_add(cs_lp(s.ch1), s.csm, (s.cs.hi as nat * 256 + b as nat) as u16)
    } else {
        s.csm
    };
    ChS { v: v2, raw: raw2, cs: cs2, csm: csm2, ..s }
}

/// The state when the vector just completed (`s` is `vec_mid`'s).
pub open spec fn vec_end_s(s: ChS) -> ChS {
    ChS {
        ph: s.ph + 1, v: vc_init(), raw: seq![], cs: if s.ph == 1 { u16_init() } else { s.cs },
        sid: if s.ph == 1 { s.raw } else { s.sid },
        comp: if s.ph == 3 { s.raw } else { s.comp },
        ..s
    }
}

impl XChS {
    #[verifier::spinoff_prover]
    /// A vector byte: the cursor and the summaries take it; CH1's kept copy takes the bytes it keeps.
    fn vec_body(&mut self, b: u8, env: &Env, kept: &mut ChKept, v2: XVc)
        requires
            old(self).wf(), old(self).wf_c(old(kept)), old(kept).wf(), env.wf(), env.g@.k == old(self).ch1@,
            1 <= old(self).ph <= 3, !old(self).bad,
            old(self).keeps ==> old(kept).blen() < old(kept).cap(),
            v2.wf(), v2@ == vc_step(old(self).v@, b, ph_w(old(self).ph as nat)),
            v2@.k == ph_w(old(self).ph as nat) ==> ph_len_ok(old(self).ph as nat, v2@.n),
        ensures
            final(self).wf(), final(self).wf_c(final(kept)), final(kept).wf(), final(kept).cap() == old(kept).cap(),
            final(kept).blen() <= old(kept).blen() + 1,
            final(self)@ == vec_mid(old(self)@, b),
            final(self).keeps == old(self).keeps, final(self).xl == old(self).xl,
    {
        let ph = self.ph;
        let w: u32 = if ph == 2 { 2 } else { 1 };
        let ghost s0 = *self;
        let body = self.v.body(w);
        if body {
            if ph != 2 {
                if self.rn == 0 { self.first = b; }
                self.rn = self.rn + 1;
                self.raw = Ghost(self.raw@.push(b));
                if ph == 1 {
                    let c = self.sidc.cnt();
                    let ra = env.ra_sid(c, Ghost(self.sidc@.n));
                    let ne = ne8(ra, b);
                    self.sidc.add(Ghost(rf_sid(env.g@.k)), Ghost(b), ne);
                }
                if self.keeps { kept.push(b); }
            } else {
                if self.cs.odd {
                    let x = self.cs.elem(b);
                    let c = self.csm.cm_n();
                    let ra = env.ra_cs(c, Ghost(self.csm@.cm.n));
                    let ne = ne16(ra, x);
                    let ghost p = cs_lp(env.g@.k);
                    proof { assert(mask_add(p.d, self.csm.mask, x) == self.csm.mask); }
                    let m = self.csm.mask;
                    self.csm.add(Ghost(p), x, TLS_AES_128_GCM_SHA256, m, ne);
                }
                self.cs.step(b);
                self.cscont = Ghost(self.cscont@.push(b));
                if self.keeps { kept.push(b); }
            }
        }
        self.v = v2;
        proof {
            let s = s0@;
            assert(s0 == *old(self));
            s0.v.lemma_n();
            v2.lemma_n();
            if ph == 1 && body { lemma_cm_push(rf_sid(env.g@.k), s0.raw@, b); }
            if ph == 2 && body {
                assert(s0.cscont@.push(b).drop_last() =~= s0.cscont@);
                if s0.cs@.odd { lemma_lsum_push(cs_lp(s0.ch1@), s0.cs@.list, (s0.cs@.hi as nat * 256 + b as nat) as u16); }
            }
            assert(self.wf_a());
            assert(self.v.wf() && self.xv.wf() && self.csm.wf() && self.rnd.wf() && self.sidc.wf() && self.xl.wf());
            assert(self.xl.kk == self.ch1);
            assert((self.ph == 1 || self.ph == 3) ==> self.v@.n < 0x100);
            assert(self.ph == 2 ==> self.v@.n < 0x1_0000);
            assert(self.ph < 2 ==> self.cs@ == u16_init() && self.cscont@ == Seq::<u8>::empty());
            assert(self.ph >= 2 ==> self.cs@ == u16_run(u16_init(), self.cscont@));
            assert(self.ph == 2 ==> self.cscont@.len() == (if self.v@.k >= 2 { mn((self.v@.k - 2) as nat, self.v@.n) } else { 0 }));
            assert(self.ph >= 3 ==> self.cscont@.len() % 2 == 0);
            assert(self.csm@ == lsum_fold(cs_lp(self.ch1@), self.cs@.list));
            assert(self.rnd@ == cm_fold(rf_rnd(self.ch1@), tail2(self.pre@)));
            assert(self.sidc@ == cm_fold(rf_sid(self.ch1@), if self.ph == 1 { self.raw@ } else if self.ph >= 2 { self.sid@ } else { Seq::empty() }));
            assert(self.ph < 4 ==> self.xv@ == vc_init() && self.xl@ == extl_init());
            assert(self.xv@.k <= 2 ==> self.xl@ == extl_init());
            assert(self.ph < 4 ==> forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] self.xl.slot_v(tag)) is None);
            assert(self.ph == 0 ==> self.v@ == vc_init() && self.raw@ == Seq::<u8>::empty());
            assert((1 <= self.ph <= 3 && self.v@.k >= ph_w(self.ph as nat)) ==> ph_len_ok(self.ph as nat, self.v@.n));
            assert(self@ =~= vec_mid(s, b));
        }
    }
}


impl XChS {
    /// The vector is complete: the next field starts.
    fn vec_end(&mut self, kept: &mut ChKept)
        requires
            old(self).wf(), old(self).wf_c(old(kept)), old(kept).wf(),
            1 <= old(self).ph <= 3, !old(self).bad,
            vc_done(old(self).v@, ph_w(old(self).ph as nat)),
        ensures
            final(self).wf(), final(self).wf_c(final(kept)), final(kept).wf(), final(kept).cap() == old(kept).cap(),
            final(kept).blen() == old(kept).blen(),
            final(self)@ == vec_end_s(old(self)@),
            final(self).keeps == old(self).keeps, final(self).xl == old(self).xl,
    {
        let ph = self.ph;
        let ghost s0 = *self;
        let ghost k0 = *kept;
        proof { kept.lemma_blen(); }
        if ph == 1 {
            self.sid = Ghost(self.raw@);
            self.sid_n = self.rn;
            if self.keeps { kept.commit(F_SID, 32); }
            self.cs = XU16::new();
            self.cscont = Ghost(Seq::empty());
        } else if ph == 2 {
            if self.keeps { kept.commit(F_CS, 32 + self.sid_n as usize); }
        } else {
            self.comp = Ghost(self.raw@);
            self.comp_ok = self.rn == 1 && self.first == 0;
            if self.keeps {
                proof { assert(F_X == 3 && F_TP == 4); }
                self.xw.start_k(kept);
            }
        }
        self.raw = Ghost(Seq::empty());
        self.rn = 0;
        self.v = XVc::new();
        self.ph = ph + 1;
        proof {
            let s = s0@;
            assert(s0 == *old(self));
            assert(self@ =~= vec_end_s(s));
            if self.keeps && !s.bad {
                k0.lemma_blen();
                assert(tail2(s.pre).len() == 32);
                if ph == 1 { assert(k0.region().subrange(32, k0.blen() as int) =~= s.raw); }
                if ph == 2 {
                    assert(s0.sid_n as nat == s0.sid@.len());
                    assert(k0.region().subrange(32 + s0.sid_n as int, k0.blen() as int) =~= s0.cscont@);
                }
            }
            if ph == 3 {
                assert(self.comp@ == s0.raw@);
                if s0.rn == 1 && s0.first == 0 { assert(s0.raw@ =~= seq![0u8]); }
                if s0.raw@ == seq![0u8] { assert(s0.raw@[0] == 0u8); }

            }
            assert(self.wf_a());
            assert(self.wf_b());
            if self.keeps {
                assert(kept.cap() == KEPT_CAP);
                assert(self.ph < 4 ==> forall|i: int| 3 <= i < NF ==> !kept.on(i));
                assert(self.ph >= 4 ==> self.xw.wf_k(kept));
                assert(!self.bad ==> self.ph == 1 ==> kept.region() == tail2(self.pre@) + self.raw@);
                assert(!self.bad ==> self.ph >= 2 ==> kept.on(F_SID as int) && kept.bytes(F_SID as int) == self.sid@);
                assert(!self.bad ==> self.ph == 2 ==> kept.region() == tail2(self.pre@) + self.sid@ + self.cscont@);
                assert(!self.bad ==> self.ph >= 3 ==> kept.on(F_CS as int) && kept.bytes(F_CS as int) == self.cscont@);
                assert(!self.bad ==> self.ph >= 1 ==> kept.on(F_RND as int) && kept.bytes(F_RND as int) == tail2(self.pre@));
            }
        }
    }

    /// A vector byte (phases 1 to 3), not bad.
    fn step_vec(&mut self, b: u8, env: &Env, kept: &mut ChKept)
        requires
            old(self).wf(), old(self).wf_c(old(kept)), old(kept).wf(), env.wf(), env.g@.k == old(self).ch1@,
            1 <= old(self).ph <= 3, !old(self).bad,
            old(self).keeps ==> old(kept).blen() < old(kept).cap(),
        ensures
            final(self).wf(), final(self).wf_c(final(kept)), final(kept).wf(), final(kept).cap() == old(kept).cap(),
            final(kept).blen() <= old(kept).blen() + 1,
            final(self)@ == ch_step(env.g@.cfg, old(self)@, b),
            final(self).keeps == old(self).keeps, final(self).xl == old(self).xl,
    {
        let ph = self.ph;
        let w: u32 = if ph == 2 { 2 } else { 1 };
        let ghost s0 = *self;
        let mut v2 = self.v.dup();
        v2.step(b, w);
        let at_len = v2.kis(w);
        let n2 = v2.n;
        let ok = if ph == 1 { n2 <= 32 } else if ph == 2 { 2 <= n2 && n2 <= 0xfffe && n2 % 2 == 0 } else { 1 <= n2 && n2 <= 255 };
        if at_len && !ok {
            self.bad = true;
            proof {
                assert(self@ =~= ch_step(env.g@.cfg, s0@, b));
                assert(self.wf_a());
                assert(self.wf_b());
            }
        } else {
            let done = v2.done(w);
            self.vec_body(b, env, kept, v2);
            if done {
                self.vec_end(kept);
            }
            proof { assert(self@ =~= ch_step(env.g@.cfg, s0@, b)); }
        }
    }
}


impl XChS {
    /// The extension block (phase 4).
    fn step_ext(&mut self, b: u8, env: &Env, kept: &mut ChKept)
        requires
            old(self).wf(), old(self).wf_c(old(kept)), old(kept).wf(), env.wf(), env.g@.k == old(self).ch1@,
            old(self).ph == 4, !old(self).bad,
            old(self).keeps ==> old(kept).blen() < old(kept).cap(),
            old(self).xl.tab_ok(env.tab.d()),
        ensures
            final(self).wf(), final(self).wf_c(final(kept)), final(kept).wf(), final(kept).cap() == old(kept).cap(),
            final(kept).blen() <= old(kept).blen() + 1,
            final(self)@ == ch_step(env.g@.cfg, old(self)@, b),
            final(self).keeps == old(self).keeps, final(self).ch1 == old(self).ch1,
            final(self).xl.tab_ok(env.tab.d()),
    {
        let ghost s0 = *self;
        let body = self.xv.body(2);
        if body {
            self.xl.step(b, env);
            self.xw.step(b, env, kept, self.keeps);
        }
        self.xv.step(b, 2);
        proof {
            assert(s0 == *old(self));
            assert(env.g@ == ch_env(env.g@.cfg, s0@));
            assert(self@ =~= ch_step(env.g@.cfg, s0@, b));
            assert(self.wf_a());
            assert(self.wf_b());
            if self.keeps {
                assert(kept.cap() == KEPT_CAP);
                assert(!self.bad ==> self.ph >= 1 ==> kept.on(F_RND as int) && kept.bytes(F_RND as int) == tail2(self.pre@));
                assert(!self.bad ==> self.ph >= 2 ==> kept.on(F_SID as int) && kept.bytes(F_SID as int) == self.sid@);
                assert(!self.bad ==> self.ph >= 3 ==> kept.on(F_CS as int) && kept.bytes(F_CS as int) == self.cscont@);
            }
        }
    }

    /// One body byte.
    pub fn step(&mut self, b: u8, env: &Env, kept: &mut ChKept)
        requires
            old(self).wf(), old(self).wf_c(old(kept)), old(kept).wf(), env.wf(), env.g@.k == old(self).ch1@,
            old(self).keeps ==> old(kept).blen() < old(kept).cap(),
            old(self).xl.tab_ok(env.tab.d()),
        ensures
            final(self).wf(), final(self).wf_c(final(kept)), final(kept).wf(), final(kept).cap() == old(kept).cap(),
            final(kept).blen() <= old(kept).blen() + 1,
            final(self)@ == ch_step(env.g@.cfg, old(self)@, b),
            final(self).keeps == old(self).keeps, final(self).ch1 == old(self).ch1,
            final(self).xl.tab_ok(env.tab.d()),
    {
        if self.bad {
        } else if self.ph == 0 {
            self.step_pre(b, env, kept);
        } else if self.ph < 4 {
            self.step_vec(b, env, kept);
        } else {
            self.step_ext(b, env, kept);
        }
    }
}


//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# If a
//# TLS 1.3 ClientHello is received with any other value in this
//# field, the server MUST abort the handshake with an
//# "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Peers which receive a message which is syntactically correct but
//# semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
//# MUST terminate the connection with an "illegal_parameter" alert.
/// `e` is the alert `ch_pick`, `rfc_client_hello`'s steps 2-10 (each cited in client_hello.rs), gives the ClientHello
/// inputs `i`. A stricter refusal than its fails `pick`'s proof.
pub open spec fn pick_allowed_err(i: ChIn, e: u64) -> bool {
    ch_pick(i) == Err::<SpecClientHello, u64>(e)  // rfc-quantity: e: the alert pick returns, compared with the alert RFC 8446 §4.1.2, §4.2 and §6.2 prescribe for the ClientHello
}

/// `pick_allowed_err` is not vacuous: a ClientHello breaking the extension-block rules gets only illegal_parameter.
proof fn lemma_pick_allowed_err_rejects(i: ChIn)
    requires
        i.ext_bad,
    ensures
        !pick_allowed_err(i, ALERT_DECODE_ERROR),
{
}

/// `ch_pick`'s verdict over the codes.
pub fn pick(x: &ExtIn, ver: u16, comp_ok: bool, sid_n: u32, Ghost(i): Ghost<ChIn>) -> (r: Option<u64>)
    requires
        x.of(i), ver == i.ver, comp_ok == (i.comp == seq![0u8]), sid_n as nat == i.sid.len(),
    ensures
        r == (match ch_pick(i) { Err(e) => Some(e), Ok(_) => None }),
        r matches Some(e) ==> pick_allowed_err(i, e),
{
    if x.ext_bad { Some(ALERT_ILLEGAL_PARAMETER) }
    else if x.sn == 2 || x.sg == 2 || x.sa == 2 || x.al == 2 || x.pk == 2 || x.ed == 2 || x.sv == 2 || x.ck == 2
        || x.pm == 2 || x.sc == 2 || x.ks == 2 { Some(ALERT_DECODE_ERROR) }
    else if x.sn2 { Some(ALERT_ILLEGAL_PARAMETER) }
    else if ver != LEGACY_VERSION { Some(ALERT_PROTOCOL_VERSION) }
    else if x.sv == 0 || !x.sv13 { Some(ALERT_PROTOCOL_VERSION) }
    else if !comp_ok { Some(ALERT_ILLEGAL_PARAMETER) }
    else if sid_n != 0 { Some(PROTOCOL_VIOLATION) }
    else if x.ck != 0 { Some(ALERT_ILLEGAL_PARAMETER) }
    else if x.sa == 0 || (x.pk == 0 && x.sg == 0) || ((x.sg != 0) != (x.ks != 0)) || (x.pk != 0 && x.pm == 0) || !x.tp {
        Some(ALERT_MISSING_EXTENSION)
    } else { None }
}

impl XChS {
    /// The outcome at the body's end; `ch1` is CH1's kept copy when this parse compares against one.
    pub fn finish(&self, ch1: Option<&ChKept>) -> (r: ChOut)
        requires
            self.wf(),
            match ch1 { Some(c) => c.wf() && self.ch1@ == Some(c.view()), None => self.ch1@ is None },
        ensures r.ok(self@),
    {
        let fields_ok = !self.bad && self.ph == 4 && (self.xv.kis(0) || (self.xv.done(2) && self.xl.ends()));
        if !fields_ok {
            proof { assert(!ch_fields_ok(self@)); }
            return ChOut {
                alert: Some(ALERT_DECODE_ERROR), aes: false, h3: false, p256: false, sa_mask: 0, sc_some: false, sc_mask: 0,
                ks_cnt: 0, ks_sec: None, cmp: false, share: [0u8; 65], share_ok: false,
            };
        }
        proof {
            assert(ch_fields_ok(self@));
            assert(self.xv@.k == 0 ==> self.xl@ == extl_init());
            assert(self.xl.at_end());
        }
        let x = self.xl.summary();
        let ghost i = ch_in_mach(self@);
        let alert = pick(&x, self.ver, self.comp_ok, self.sid_n, Ghost(i));
        if alert.is_some() {
            return ChOut {
                alert, aes: false, h3: false, p256: false, sa_mask: 0, sc_some: false, sc_mask: 0,
                ks_cnt: 0, ks_sec: None, cmp: false, share: [0u8; 65], share_ok: false,
            };
        }
        let o = self.xl.outs();
        let cmp = match ch1 {
            None => false,
            Some(c) => self.cmp_flag(c),
        };
        proof {
            assert(ch_result(self@) == ch_pick(i));
        }
        ChOut {
            alert: None, aes: self.csm.hit, h3: o.h3, p256: o.p256, sa_mask: o.sa_mask, sc_some: o.sc_some, sc_mask: o.sc_mask,
            ks_cnt: o.ks_cnt as usize, ks_sec: match o.ks_sec { Some(i) => Some(i as usize), None => None }, cmp,
            share: o.share, share_ok: o.share_ok,
        }
    }

    /// `cmp_flag` against CH1's kept copy.
    fn cmp_flag(&self, c: &ChKept) -> (r: bool)
        requires
            self.wf(), self.ph == 4, !self.bad, self.xl.at_end(), c.wf(), self.ch1@ == Some(c.view()),
        ensures r == cmp_flag(self@),
    {
        proof { c.lemma_view(); c.lemma_lens(); lemma_cm_ne(c.view().random, tail2(self.pre@)); lemma_cm_ne(c.view().legacy_session_id, self.sid@); }
        let ghost k = c.view();
        let rnd = self.rnd.ne::<u8>(Ghost(k.random), c.len8(F_RND));
        let sid = self.sidc.ne::<u8>(Ghost(k.legacy_session_id), c.len8(F_SID));
        let cs = self.csm.cm_ne::<u16>(Ghost(k.cipher_suites), c.len8(F_CS) / 2);
        let x = self.xw.ne(Ghost(k.exts), c.len8(F_X));
        proof { assert(self.pre@.subrange(2, 34) =~= tail2(self.pre@)); }
        rnd || sid || cs || x
    }
}


impl XChS {
    /// An accepted ClientHello's kept copy is `ch_kept`.
    pub proof fn lemma_kept(&self, k: &ChKept)
        requires self.wf(), self.wf_c(k), k.wf(), self.keeps, ch_result(self@) is Ok,
        ensures k.view() == ch_kept(self@),
    {
        let s = self@;
        assert(ch_fields_ok(s));
        assert(self.ph == 4 && !self.bad);
        assert(self.xv@.k == 0 ==> self.xl@ == extl_init());
        assert(self.xl.at_end());
        assert(self.xw.wf_k(k));
        self.xw.lemma_kept(k);
        k.lemma_view();
        k.lemma_fend();
        lemma_u16_inv(self.cscont@);
        lemma_u16s_run(self.cscont@);
        assert(self.cs@.list == u16s(self.cscont@));
        assert(self.pre@.subrange(2, 34) =~= tail2(self.pre@));
        let i = ch_in_mach(s);
        assert(ch_result(s) == ch_pick(i));
        let c = ch_pick(i)->Ok_0;
        let v = k.view();
        assert(v.random == c.random);
        assert(v.legacy_session_id == c.legacy_session_id);
        assert(v.cipher_suites == c.cipher_suites);
        assert(k.view() =~= ch_kept(s));
    }
}

} // verus!

// The fields `XChS::heap_bytes` counts as owning no heap: none has drop glue, so none holds an allocation.
const _: () = assert!(!core::mem::needs_drop::<XVc>() && !core::mem::needs_drop::<XU16>()
    && !core::mem::needs_drop::<XRw>() && !core::mem::needs_drop::<XLSum>() && !core::mem::needs_drop::<XCm>()
    && !core::mem::needs_drop::<Ghost<Seq<u8>>>() && !core::mem::needs_drop::<Ghost<Option<ChKeptView>>>());
