//! Exec mirror of the extension-list machine (`ExtL`) and the extension block (`XbS`).
use super::env::*;
use super::ks::*;
use super::leaf::*;
use super::lists::*;
use super::sn::*;
use super::sums::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::ch_ext::*;
use crate::codes::*;
use byteq::budget::Room;
use vstd::prelude::*;

verus! {

pub const T_KS: u8 = 1;
pub const T_SN: u8 = 2;
pub const T_SG: u8 = 3;
pub const T_SA: u8 = 4;
pub const T_SV: u8 = 5;
pub const T_SC: u8 = 6;
pub const T_AL: u8 = 7;
pub const T_PK: u8 = 8;
pub const T_ED: u8 = 9;
pub const T_CK: u8 = 10;
pub const T_PM: u8 = 11;
pub const T_TP: u8 = 12;

/// The recognized extension type of a tag (tag 0: none).
pub open spec fn tag_ty(tag: u8) -> u16 {
    if tag == T_KS { EXT_KEY_SHARE } else if tag == T_SN { EXT_SERVER_NAME }
    else if tag == T_SG { EXT_SUPPORTED_GROUPS } else if tag == T_SA { EXT_SIGNATURE_ALGORITHMS }
    else if tag == T_SV { EXT_SUPPORTED_VERSIONS } else if tag == T_SC { EXT_SIGNATURE_ALGORITHMS_CERT }
    else if tag == T_AL { EXT_ALPN } else if tag == T_PK { EXT_PRE_SHARED_KEY }
    else if tag == T_ED { EXT_EARLY_DATA } else if tag == T_CK { EXT_COOKIE }
    else if tag == T_PM { EXT_PSK_KEY_EXCHANGE_MODES } else { EXT_QUIC_TRANSPORT_PARAMETERS }
}

/// The tag of an extension type (0: not recognized).
pub open spec fn ty_tag(ty: u16) -> u8 {
    if ty == EXT_KEY_SHARE { T_KS } else if ty == EXT_SERVER_NAME { T_SN }
    else if ty == EXT_SUPPORTED_GROUPS { T_SG } else if ty == EXT_SIGNATURE_ALGORITHMS { T_SA }
    else if ty == EXT_SUPPORTED_VERSIONS { T_SV } else if ty == EXT_SIGNATURE_ALGORITHMS_CERT { T_SC }
    else if ty == EXT_ALPN { T_AL } else if ty == EXT_PRE_SHARED_KEY { T_PK }
    else if ty == EXT_EARLY_DATA { T_ED } else if ty == EXT_COOKIE { T_CK }
    else if ty == EXT_PSK_KEY_EXCHANGE_MODES { T_PM } else if ty == EXT_QUIC_TRANSPORT_PARAMETERS { T_TP }
    else { 0 }
}

pub fn tag_of(ty: u16) -> (r: u8)
    ensures r == ty_tag(ty), r <= 12,
{
    if ty == EXT_KEY_SHARE { T_KS } else if ty == EXT_SERVER_NAME { T_SN }
    else if ty == EXT_SUPPORTED_GROUPS { T_SG } else if ty == EXT_SIGNATURE_ALGORITHMS { T_SA }
    else if ty == EXT_SUPPORTED_VERSIONS { T_SV } else if ty == EXT_SIGNATURE_ALGORITHMS_CERT { T_SC }
    else if ty == EXT_ALPN { T_AL } else if ty == EXT_PRE_SHARED_KEY { T_PK }
    else if ty == EXT_EARLY_DATA { T_ED } else if ty == EXT_COOKIE { T_CK }
    else if ty == EXT_PSK_KEY_EXCHANGE_MODES { T_PM } else if ty == EXT_QUIC_TRANSPORT_PARAMETERS { T_TP }
    else { 0 }
}

pub proof fn lemma_tag_inv()
    ensures
        forall|tag: u8| 1 <= tag <= 12 ==> ty_tag(#[trigger] tag_ty(tag)) == tag,
        forall|ty: u16| ty_tag(ty) != 0 ==> tag_ty(#[trigger] ty_tag(ty)) == ty,
{
}

pub open spec fn env_of(d: Seq<u16>, kk: Option<ChKeptView>) -> ChEnv {
    ChEnv { cfg: CfgTable { d, chain_masks: Seq::empty(), key_bits: Seq::empty() }, k: kk }
}

pub struct XExt {
    pub e: XEc,
    pub ct: u8,
    pub ks: Option<XKs>,
    pub sn: Option<XSn>,
    pub sg: Option<XL16>,
    pub sa: Option<XL16>,
    pub sv: Option<XL16>,
    pub sc: Option<XL16>,
    pub al: Option<XAl>,
    pub pk: Option<XPk>,
    pub ed: Option<bool>,
    pub ck: Option<XVc>,
    pub pm: Option<XPm>,
    pub tp: Option<XTp>,
    pub seen: Vec<u64>,
    pub seen_g: Ghost<Set<u16>>,
    pub bodies: Ghost<Map<u16, BodyS>>,
    pub flag: bool,
    pub d: Ghost<nat>,
    /// CH1's view this parse compares against, and the table's `d` the scheme bodies were made with.
    pub kk: Ghost<Option<ChKeptView>>,
}

impl XExt {
    /// The slot of `tag` as its spec body.
    pub open spec fn slot_v(&self, tag: u8) -> Option<BodyS> {
        if tag == T_KS { match &self.ks { Some(x) => Some(BodyS::Ks(x@)), None => None } }
        else if tag == T_SN { match &self.sn { Some(x) => Some(BodyS::Sn(x@)), None => None } }
        else if tag == T_SG { match &self.sg { Some(x) => Some(BodyS::L16(EXT_SUPPORTED_GROUPS, x@)), None => None } }
        else if tag == T_SA { match &self.sa { Some(x) => Some(BodyS::L16(EXT_SIGNATURE_ALGORITHMS, x@)), None => None } }
        else if tag == T_SV { match &self.sv { Some(x) => Some(BodyS::L16(EXT_SUPPORTED_VERSIONS, x@)), None => None } }
        else if tag == T_SC { match &self.sc { Some(x) => Some(BodyS::L16(EXT_SIGNATURE_ALGORITHMS_CERT, x@)), None => None } }
        else if tag == T_AL { match &self.al { Some(x) => Some(BodyS::Al(x@)), None => None } }
        else if tag == T_PK { match &self.pk { Some(x) => Some(BodyS::Pk(x@)), None => None } }
        else if tag == T_ED { match &self.ed { Some(x) => Some(BodyS::Ed(*x)), None => None } }
        else if tag == T_CK { match &self.ck { Some(x) => Some(BodyS::Ck(x@)), None => None } }
        else if tag == T_PM { match &self.pm { Some(x) => Some(BodyS::Pm(x@)), None => None } }
        else if tag == T_TP { match &self.tp { Some(x) => Some(BodyS::Tp(x@)), None => None } }
        else { None }
    }

    /// The slot's exec struct is well-formed and was made for this parse's table and CH1.
    pub closed spec fn slot_wf(&self, tag: u8) -> bool {
        let env = env_of(Seq::empty(), self.kk@);
        if tag == T_KS { match &self.ks { Some(x) => x.wf(), None => true } }
        else if tag == T_SN { match &self.sn { Some(x) => x.wf() && x.l.rf@ == sn_ref(env), None => true } }
        else if tag == T_SG { match &self.sg { Some(x) => x.wf() && x.p@ == l16_lp(env, EXT_SUPPORTED_GROUPS) && x.use_tab == false, None => true } }
        else if tag == T_SA { match &self.sa { Some(x) => x.wf() && x.p@ == l16_lp(env_of(x.p@.d, self.kk@), EXT_SIGNATURE_ALGORITHMS) && x.use_tab == true, None => true } }
        else if tag == T_SV { match &self.sv { Some(x) => x.wf() && x.p@ == l16_lp(env, EXT_SUPPORTED_VERSIONS) && x.use_tab == false, None => true } }
        else if tag == T_SC { match &self.sc { Some(x) => x.wf() && x.p@ == l16_lp(env_of(x.p@.d, self.kk@), EXT_SIGNATURE_ALGORITHMS_CERT) && x.use_tab == true, None => true } }
        else if tag == T_AL { match &self.al { Some(x) => x.wf() && x.rf@ == al_ref(env), None => true } }
        else if tag == T_PK { match &self.pk { Some(x) => x.wf(), None => true } }
        else if tag == T_ED { true }
        else if tag == T_CK { match &self.ck { Some(x) => x.wf(), None => true } }
        else if tag == T_PM { match &self.pm { Some(x) => x.wf(), None => true } }
        else if tag == T_TP { match &self.tp { Some(x) => x.wf() && x.rf@ == tp_ref(env), None => true } }
        else { true }
    }

    /// The bitmap holds exactly the types seen.
    pub closed spec fn bm_wf(&self) -> bool {
        &&& self.seen@.len() == 1024
        &&& forall|t: u16| #[trigger] self.seen_g@.contains(t) == bit(self.seen@[t as int / 64], (t as nat) % 64)
    }

    pub closed spec fn wf_a(&self) -> bool {
        &&& self.e.wf()
        &&& self.e@.hv.k < 2 ==> self.e@.lv == vc_init()
        &&& self.bm_wf()
        &&& self.ct <= 12
        &&& self.ct != 0 ==> self.e@.hv.k >= 2 && ty_tag(self.e@.hv.n as u16) == self.ct
        &&& self.e@.hv.k >= 2 ==> self.seen_g@.contains(self.e@.hv.n as u16)
        &&& self.e@.hv.k < 2 ==> self.ct == 0
    }

    pub closed spec fn wf_s(&self) -> bool {
        forall|tag: u8| 1 <= tag <= 12 ==> #[trigger] self.slot_wf(tag)
    }

    /// A slot is made when its type is first seen.
    pub closed spec fn wf_l(&self) -> bool {
        forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] self.slot_v(tag) is Some) == self.seen_g@.contains(tag_ty(tag))
    }

    /// A type's body is in `bodies` once its first entry is complete.
    pub closed spec fn wf_b(&self) -> bool {
        &&& forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] self.bodies@.contains_key(tag_ty(tag))) == (self.slot_v(tag) is Some && self.ct != tag)
        &&& forall|tag: u8| 1 <= tag <= 12 && self.bodies@.contains_key(tag_ty(tag)) ==> #[trigger] self.bodies@[tag_ty(tag)] == self.slot_v(tag)->Some_0
    }

    pub open spec fn wf(&self) -> bool { self.wf_a() && self.wf_s() && self.wf_l() && self.wf_b() }

    /// The heap bytes `XExt` owns, a term per field (CMEM-R1: a new field must be given its term here). `seen` is made
    /// by `vec![0u64; 1024]` and only ever `set`, so its length is its allocation's (premise (vi)); every other field
    /// owns no heap (the `needs_drop` asserts at the end of this file).
    pub closed spec fn heap_bytes(&self) -> nat {
        let XExt {
            e: _, ct: _, ks: _, sn: _, sg: _, sa: _, sv: _, sc: _, al: _, pk: _, ed: _, ck: _, pm: _, tp: _, seen,
            seen_g: _, bodies: _, flag: _, d: _, kk: _,
        } = *self;
        seen@.len() * 8
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() == crate::ch_parser::BITMAP_BYTES,
    {
    }

    /// The bytes CH1's kept copy takes from the body of `tag` (those the body keeps).
    pub open spec fn content(&self, tag: u8) -> Seq<u8> {
        if tag == T_SG { match &self.sg { Some(x) => x.cont@, None => Seq::empty() } }
        else if tag == T_SA { match &self.sa { Some(x) => x.cont@, None => Seq::empty() } }
        else if tag == T_SV { match &self.sv { Some(x) => x.cont@, None => Seq::empty() } }
        else if tag == T_SC { match &self.sc { Some(x) => x.cont@, None => Seq::empty() } }
        else if tag == T_AL { match &self.al { Some(x) => x.raw@, None => Seq::empty() } }
        else if tag == T_TP { match &self.tp { Some(x) => x.raw@, None => Seq::empty() } }
        else if tag == T_SN { match &self.sn { Some(x) => x.l.kc@, None => Seq::empty() } }
        else { Seq::empty() }
    }

    /// The body being read (`Skip` between entries and for a repeated type).
    pub open spec fn cur_view(&self) -> BodyS {
        if self.ct == 0 { BodyS::Skip } else { self.slot_v(self.ct)->Some_0 }
    }
}

impl View for XExt {
    type V = ExtL;
    open spec fn view(&self) -> ExtL {
        ExtL { e: self.e@, cur: self.cur_view(), seen: self.seen_g@, bodies: self.bodies@, flag: self.flag, d: self.d@ }
    }
}

impl XExt {
    pub fn new(Tracked(rm): Tracked<&mut Room>) -> (r: XExt)
        requires
            old(rm).bytes() >= 8192,
        ensures
            final(rm).bytes() == old(rm).bytes() - 8192,
            r.wf(),
            r@ == extl_init(),
            r.kk@ is None,
            forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] r.slot_v(tag)) is None,
            forall|d: Seq<u16>| r.tab_ok(d),
    {
        let seen = byteq::room::zeros64_in(1024, Tracked(rm));
        let r = XExt {
            e: XEc::new(), ct: 0, ks: None, sn: None, sg: None, sa: None, sv: None, sc: None, al: None, pk: None,
            ed: None, ck: None, pm: None, tp: None, seen, seen_g: Ghost(Set::empty()), bodies: Ghost(Map::empty()),
            flag: false, d: Ghost(0), kk: Ghost(None),
        };
        proof {
            assert forall|t: u16| #[trigger] r.seen_g@.contains(t) == bit(r.seen@[t as int / 64], (t as nat) % 64) by {
                assert(r.seen@[t as int / 64] == 0u64);
                lemma_bit_zero(((t as nat) % 64) as u64);
            }
            assert(r@.seen =~= Set::<u16>::empty());
            assert(r@.bodies =~= Map::<u16, BodyS>::empty());
            assert forall|d: Seq<u16>| r.tab_ok(d) by {}
        }
        r
    }

    /// A fresh list is armed to compare against `k` (no slot is made yet).
    pub fn set_kk(&mut self, Ghost(k): Ghost<Option<ChKeptView>>)
        requires
            old(self).wf(), old(self)@ == extl_init(), forall|t: u8| 1 <= t <= 12 ==> (#[trigger] old(self).slot_v(t)) is None,
        ensures
            final(self).wf(), final(self)@ == old(self)@, final(self).kk@ == k,
            forall|t: u8| 1 <= t <= 12 ==> (#[trigger] final(self).slot_v(t)) is None,
            forall|d: Seq<u16>| final(self).tab_ok(d),
    {
        self.kk = Ghost(k);
        proof {
            assert forall|t: u8| 1 <= t <= 12 implies #[trigger] self.slot_wf(t) by { assert(old(self).slot_v(t) is None); }
            assert(old(self).wf_a() && old(self).wf_l() && old(self).wf_b());
            assert forall|t: u8| #[trigger] self.slot_v(t) == old(self).slot_v(t) by {}
            assert(self.wf_a());
            assert(self.wf_l());
            assert(self.wf_b());
            assert forall|d: Seq<u16>| self.tab_ok(d) by {}
        }
    }

    pub fn seen_has(&self, ty: u16) -> (r: bool)
        requires self.bm_wf(),
        ensures r == self.seen_g@.contains(ty),
    {
        let w = self.seen[(ty / 64) as usize];
        (w >> ((ty % 64) as u64)) & 1 == 1
    }

    pub fn seen_set(&mut self, ty: u16)
        requires old(self).bm_wf(),
        ensures
            final(self).bm_wf(), final(self).seen_g@ == old(self).seen_g@.insert(ty),
            final(self).e == old(self).e, final(self).ct == old(self).ct, final(self).bodies == old(self).bodies,
            final(self).flag == old(self).flag, final(self).d == old(self).d, final(self).kk == old(self).kk,
            forall|t: u8| 1 <= t <= 12 ==> final(self).slot_v(t) == old(self).slot_v(t) && final(self).slot_wf(t) == old(self).slot_wf(t)
                && final(self).content(t) == old(self).content(t),
    {
        let i = (ty / 64) as usize;
        let j = (ty % 64) as u64;
        let w = self.seen[i];
        self.seen.set(i, w | (1u64 << j));
        self.seen_g = Ghost(self.seen_g@.insert(ty));
        proof {
            let old_seen = old(self).seen@;
            assert forall|t: u16| #[trigger] self.seen_g@.contains(t) == bit(self.seen@[t as int / 64], (t as nat) % 64) by {
                if t as int / 64 == i as int {
                    lemma_bit_or(w, j, ((t as nat) % 64) as u64);
                    assert(old(self).seen_g@.contains(t) == bit(w, (t as nat) % 64));
                    if t == ty {
                        assert((t as nat) % 64 == j as nat);
                    } else {
                        assert((t as nat) % 64 != j as nat);
                    }
                }
            }
        }
    }
}

impl XExt {
    /// Cannot be a table `d` the scheme bodies were not made with.
    pub open spec fn tab_ok_same(&self, o: &XExt) -> bool { forall|d: Seq<u16>| o.tab_ok(d) ==> self.tab_ok(d) }

    pub closed spec fn tab_ok(&self, d: Seq<u16>) -> bool {
        (match self.slot_v(T_SA) { Some(BodyS::L16(_, u)) => u.p.d == d, _ => true })
            && (match self.slot_v(T_SC) { Some(BodyS::L16(_, u)) => u.p.d == d, _ => true })
    }

    pub closed spec fn frame(&self, o: &XExt) -> bool {
        &&& self.frame_n(o) && self.ct == o.ct
    }

    /// Everything but the cursor's tag and the slots.
    pub closed spec fn frame_n(&self, o: &XExt) -> bool {
        &&& self.e == o.e && self.seen_g == o.seen_g && self.bodies == o.bodies
        &&& self.flag == o.flag && self.d == o.d && self.kk == o.kk && self.seen == o.seen
    }

    /// `body_step` on the entry being read; `emit` says `b` goes to CH1's kept copy.
    pub fn step_cur(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).tab_ok(env.tab.d()),
            old(self).ct != 0,
        ensures
            final(self).wf(),
            final(self).cur_view() == body_step(old(self).cur_view(), b),
            final(self).frame(old(self)),
            final(self).tab_ok(env.tab.d()),
            final(self).content(old(self).ct) == (if emit { old(self).content(old(self).ct).push(b) } else { old(self).content(old(self).ct) }),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
    {
        proof { env.lemma_lens(); env.lemma_tab(); }
        let ct = self.ct;
        proof { assert(1 <= ct <= 12); assert(self.slot_wf(ct)); }
        proof {
            lemma_tag_inv();
            assert(tag_ty(ct) == self.e@.hv.n as u16);
            assert(self.slot_v(ct) is Some);
        }
        let mut emit = false;
        if ct == T_KS { self.step_ks(b); }
        else if ct == T_SN { emit = self.step_sn(b, env); }
        else if ct == T_SG { emit = self.step_sg(b, env); }
        else if ct == T_SA { emit = self.step_sa(b, env); }
        else if ct == T_SV { emit = self.step_sv(b, env); }
        else if ct == T_SC { emit = self.step_sc(b, env); }
        else if ct == T_AL { emit = self.step_al(b, env); }
        else if ct == T_PK { self.step_pk(b); }
        else if ct == T_ED { self.step_ed(); }
        else if ct == T_CK { self.step_ck(b); }
        else if ct == T_PM { self.step_pm(b); }
        else { emit = self.step_tp(b, env); }
        proof {
            assert(self.slot_v(ct) is Some);
            if ct == T_SA || ct == T_SC {
                assert(self.cur_view() == body_step(old(self).cur_view(), b));
            }
            assert forall|t: u8| 1 <= t <= 12 && t != ct implies self.slot_v(t) == old(self).slot_v(t) by {}
            assert(self.content(ct) == (if emit { old(self).content(ct).push(b) } else { old(self).content(ct) }));
        }
        emit
    }

    fn step_ks(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_KS, old(self).slot_v(T_KS) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_KS)); }
        if let Some(x) = &mut self.ks { x.step(b); }
        proof { self.wf_after(old(self), T_KS); }
    }

    fn step_sn(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SN, old(self).slot_v(T_SN) is Some,
        ensures
            final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_SN) == (if emit { old(self).content(T_SN).push(b) } else { old(self).content(T_SN) }),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_SN)); }
        let mut emit = false;
        if let Some(x) = &mut self.sn {
            let n = x.hc_n();
            let ra = env.ra_sn(n, Ghost(x@.l.hc.n));
            emit = x.step(b, ra);
        }
        proof { self.wf_after(old(self), T_SN); }
        emit
    }

    fn step_sg(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SG, old(self).slot_v(T_SG) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_SG) == (if emit { old(self).content(T_SG).push(b) } else { old(self).content(T_SG) }),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_SG)); env.lemma_tab(); }
        let mut emit = false;
        if let Some(x) = &mut self.sg {
            emit = x.in_body(2);
            let n = x.cm_n();
            let ra = env.ra16(EXT_SUPPORTED_GROUPS, n, Ghost(x@.sm.cm.n));
            x.step(b, 2, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SG); }
        emit
    }

    fn step_sa(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SA, old(self).slot_v(T_SA) is Some,
            old(self).tab_ok(env.tab.d()),
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_SA) == (if emit { old(self).content(T_SA).push(b) } else { old(self).content(T_SA) }),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_SA)); env.lemma_tab(); }
        let mut emit = false;
        if let Some(x) = &mut self.sa {
            emit = x.in_body(2);
            let n = x.cm_n();
            let ra = env.ra16(EXT_SIGNATURE_ALGORITHMS, n, Ghost(x@.sm.cm.n));
            x.step(b, 2, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SA); }
        emit
    }

    fn step_sv(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SV, old(self).slot_v(T_SV) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_SV) == (if emit { old(self).content(T_SV).push(b) } else { old(self).content(T_SV) }),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_SV)); env.lemma_tab(); }
        let mut emit = false;
        if let Some(x) = &mut self.sv {
            emit = x.in_body(1);
            let n = x.cm_n();
            let ra = env.ra16(EXT_SUPPORTED_VERSIONS, n, Ghost(x@.sm.cm.n));
            x.step(b, 1, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SV); }
        emit
    }

    fn step_sc(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SC, old(self).slot_v(T_SC) is Some,
            old(self).tab_ok(env.tab.d()),
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_SC) == (if emit { old(self).content(T_SC).push(b) } else { old(self).content(T_SC) }),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_SC)); env.lemma_tab(); }
        let mut emit = false;
        if let Some(x) = &mut self.sc {
            emit = x.in_body(2);
            let n = x.cm_n();
            let ra = env.ra16(EXT_SIGNATURE_ALGORITHMS_CERT, n, Ghost(x@.sm.cm.n));
            x.step(b, 2, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SC); }
        emit
    }

    fn step_al(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_AL, old(self).slot_v(T_AL) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_AL) == old(self).content(T_AL).push(b), emit,
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_AL)); }
        if let Some(x) = &mut self.al {
            let n = x.cm_n();
            let ra = env.ra_al(n, Ghost(x@.cm.n));
            x.step(b, ra);
        }
        proof { self.wf_after(old(self), T_AL); }
        true
    }

    fn step_pk(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_PK, old(self).slot_v(T_PK) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_PK)); }
        if let Some(x) = &mut self.pk { x.step(b); }
        proof { self.wf_after(old(self), T_PK); }
    }

    fn step_ed(&mut self)
        requires old(self).wf(), old(self).ct == T_ED, old(self).slot_v(T_ED) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), 0), final(self).frame(old(self)),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        self.ed = Some(true);
        proof { self.wf_after(old(self), T_ED); }
    }

    fn step_ck(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_CK, old(self).slot_v(T_CK) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_CK)); }
        if let Some(x) = &mut self.ck { x.step(b, 2); }
        proof { self.wf_after(old(self), T_CK); }
    }

    fn step_pm(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_PM, old(self).slot_v(T_PM) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_PM)); }
        if let Some(x) = &mut self.pm { x.step(b); }
        proof { self.wf_after(old(self), T_PM); }
    }

    fn step_tp(&mut self, b: u8, env: &Env) -> (emit: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_TP, old(self).slot_v(T_TP) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
            final(self).content(T_TP) == old(self).content(T_TP).push(b), emit,
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).slot_v(t) == old(self).slot_v(t),
            forall|t: u8| 1 <= t <= 12 && t != old(self).ct ==> final(self).content(t) == old(self).content(t),
    {
        proof { assert(old(self).slot_wf(T_TP)); }
        if let Some(x) = &mut self.tp {
            let n = x.cm_n();
            let ra = env.ra_tp(n, Ghost(x@.cm.n));
            x.step(b, ra);
        }
        proof { self.wf_after(old(self), T_TP); }
        true
    }

    /// Only slot `tag` changed (and still is well-formed): `wf` holds again.
    proof fn wf_after(&self, o: &XExt, tag: u8)
        requires
            o.wf(), o.ct == tag, 1 <= tag <= 12,
            self.frame(o),
            self.slot_wf(tag),
            forall|t: u8| 1 <= t <= 12 && t != tag ==> self.slot_v(t) == o.slot_v(t) && self.slot_wf(t) == o.slot_wf(t),
            self.slot_v(tag) is Some,
        ensures self.wf(),
    {
        assert forall|t: u8| 1 <= t <= 12 implies #[trigger] self.slot_wf(t) by {
            if t != tag { assert(o.slot_wf(t)); }
        }
    }

    /// `body_init` into the slot of `tag` (which is empty).
    fn make_slot(&mut self, tag: u8, env: &Env)
        requires
            env.wf(), env.g@.k == old(self).kk@, 1 <= tag <= 12, old(self).slot_v(tag) is None,
        ensures
            final(self).frame(old(self)),
            final(self).slot_v(tag) == Some(body_init(env.g@, tag_ty(tag))),
            final(self).slot_wf(tag),
            old(self).tab_ok(env.tab.d()) ==> final(self).tab_ok(env.tab.d()),
            final(self).content(tag) == Seq::<u8>::empty(),
            forall|t: u8| 1 <= t <= 12 && t != tag ==> final(self).slot_v(t) == old(self).slot_v(t) && final(self).slot_wf(t) == old(self).slot_wf(t),
            forall|t: u8| 1 <= t <= 12 && t != tag ==> final(self).content(t) == old(self).content(t),
    {
        proof { env.lemma_lens(); env.lemma_tab(); }
        if tag == T_KS { self.ks = Some(XKs::new()); }
        else if tag == T_SN { self.sn = Some(XSn::new(Ghost(sn_ref(env.g@)))); }
        else if tag == T_SG { self.sg = Some(XL16::new(Ghost(l16_lp(env.g@, EXT_SUPPORTED_GROUPS)), SECP256R1, false)); }
        else if tag == T_SA { self.sa = Some(XL16::new(Ghost(l16_lp(env.g@, EXT_SIGNATURE_ALGORITHMS)), SECP256R1, true)); }
        else if tag == T_SV { self.sv = Some(XL16::new(Ghost(l16_lp(env.g@, EXT_SUPPORTED_VERSIONS)), TLS13, false)); }
        else if tag == T_SC { self.sc = Some(XL16::new(Ghost(l16_lp(env.g@, EXT_SIGNATURE_ALGORITHMS_CERT)), SECP256R1, true)); }
        else if tag == T_AL { self.al = Some(XAl::new(Ghost(al_ref(env.g@)))); }
        else if tag == T_PK { self.pk = Some(XPk::new()); }
        else if tag == T_ED { self.ed = Some(false); }
        else if tag == T_CK { self.ck = Some(XVc::new()); }
        else if tag == T_PM { self.pm = Some(XPm::new()); }
        else { self.tp = Some(XTp::new(Ghost(tp_ref(env.g@)))); }
    }

    /// `extl_step`.
    pub fn step(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).tab_ok(env.tab.d()),
        ensures
            final(self).wf(),
            final(self)@ == extl_step(env.g@, old(self)@, b),
            final(self).kk == old(self).kk,
            final(self).tab_ok(env.tab.d()),
    {
        if self.e.hv.kis(1) {
            self.type_byte(b, env);
        } else {
            self.entry_byte(b, env);
        }
    }

    /// A byte inside an entry or at its start (not the second type byte).
    fn entry_byte(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).tab_ok(env.tab.d()),
            old(self).e@.hv.k != 1,
        ensures
            final(self).wf(),
            final(self)@ == extl_step(env.g@, old(self)@, b),
            final(self).kk == old(self).kk,
            final(self).tab_ok(env.tab.d()),
    {
        let body = self.e.body(2);
        let mut e2 = self.e.dup();
        e2.step(b, 2);
        let ghost s1 = *self;
        self.body_byte(b, env, body);
        let ghost m = *self;
        if e2.done(2) {
            self.done_entry(e2);
        } else {
            self.e = e2;
            proof {
                lemma_cont_wf(&s1, &m, self, b);
            }
        }
    }

    /// The body machine takes `b` (when inside a body).
    fn body_byte(&mut self, b: u8, env: &Env, body: bool)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).tab_ok(env.tab.d()),
            body == ec_body(old(self).e@, 2),
        ensures
            final(self).wf(), final(self).frame(old(self)),
            final(self).tab_ok(env.tab.d()),
            final(self).cur_view() == (if body { body_step(old(self).cur_view(), b) } else { old(self).cur_view() }),
            forall|t: u8| 1 <= t <= 12 ==> final(self).slot_wf(t) == old(self).slot_wf(t),
    {
        let ghost s1 = *self;
        if body && self.ct != 0 {
            self.step_cur(b, env);
        }
        proof {
            if body && s1.ct == 0 { assert(body_step(BodyS::Skip, b) == BodyS::Skip); }
            assert(!(body && s1.ct != 0) ==> *self == s1);
        }
    }

    /// The entry is complete (`e2` is the cursor after its last byte).
    fn done_entry(&mut self, e2: XEc)
        requires
            old(self).wf(), old(self).e@.hv.k >= 2, e2.wf(), ec_done(e2@, 2),
            e2@.hv.n as u16 == old(self).e@.hv.n as u16,
        ensures
            final(self).wf(),
            final(self).tab_ok_same(old(self)),
            final(self).seen_g == old(self).seen_g, final(self).kk == old(self).kk, final(self).flag == old(self).flag,
            final(self).e@ == ec_init(), final(self).ct == 0,
            final(self).bodies@ == (if old(self).bodies@.contains_key(e2@.hv.n as u16) { old(self).bodies@ } else { old(self).bodies@.insert(e2@.hv.n as u16, old(self).cur_view()) }),
            final(self).d@ == old(self).d@ + e2@.hv.k,
            forall|t: u8| 1 <= t <= 12 ==> final(self).slot_v(t) == old(self).slot_v(t) && final(self).content(t) == old(self).content(t),
    {
        let ty = e2.hv.n as u16;
        let ghost s2 = *self;
        self.bodies = Ghost(if s2.bodies@.contains_key(ty) { s2.bodies@ } else { s2.bodies@.insert(ty, s2.cur_view()) });
        self.d = Ghost(self.d@ + e2.hv.k.val());
        self.ct = 0;
        self.e = XEc::new();
        proof {
            lemma_done_wf(&s2, self, ty);
        }
    }

    /// The type is read: it joins the seen set, the cursor moves on, and the block flag updates.
    fn type_pre(&mut self, b: u8) -> (r: (u16, u8, bool))
        requires old(self).wf(), old(self).e@.hv.k == 1,
        ensures
            ({ let ty = r.0; let tag = r.1; let seen = r.2;
                &&& tag == ty_tag(ty) && tag <= 12 && seen == old(self).seen_g@.contains(ty)
                &&& final(self).e@ == ec_step(old(self).e@, b, 2)
                &&& final(self).e.wf() && final(self).e@.hv.k == 2 && final(self).e@.hv.n as u16 == ty && final(self).e@.lv == vc_init()
                &&& final(self).bm_wf() && final(self).seen_g@ == old(self).seen_g@.insert(ty)
                &&& final(self).bodies == old(self).bodies && final(self).kk == old(self).kk
                &&& final(self).flag == (old(self).flag || seen || old(self).seen_g@.contains(EXT_PRE_SHARED_KEY) || ty == EXT_OID_FILTERS)
                &&& final(self).ct == old(self).ct
                &&& final(self).d == old(self).d
                &&& forall|t: u8| 1 <= t <= 12 ==> final(self).slot_v(t) == old(self).slot_v(t) && final(self).slot_wf(t) == old(self).slot_wf(t)
                    && final(self).content(t) == old(self).content(t)
                &&& !(seen || tag == 0) ==> 1 <= tag && old(self).slot_v(tag) is None && tag_ty(tag) == ty
            }),
    {
        proof { lemma_tag_inv(); }
        let ghost s1 = *self;
        proof { assert(s1 == *old(self)); }
        let mut e2 = self.e.dup();
        e2.step(b, 2);
        let ty = e2.hv.n as u16;
        let seen = self.seen_has(ty);
        let psk = self.seen_has(EXT_PRE_SHARED_KEY);
        self.flag = self.flag || seen || psk || ty == EXT_OID_FILTERS;
        let tag = tag_of(ty);
        self.seen_set(ty);
        self.e = e2;
        proof {
            assert forall|t: u8| 1 <= t <= 12 implies self.slot_v(t) == s1.slot_v(t) && self.slot_wf(t) == s1.slot_wf(t) by {}
            assert(s1.wf_l());
            if !(seen || tag == 0) {
                assert(tag_ty(tag) == ty);
                assert(1 <= tag <= 12);
                assert(s1.slot_v(tag) is None);
            }
            assert(tag == ty_tag(ty) && tag <= 12);
            assert(seen == s1.seen_g@.contains(ty));
            assert(self.e@ == ec_step(s1.e@, b, 2));
            assert(self.e.wf() && self.e@.hv.k == 2 && self.e@.hv.n as u16 == ty && self.e@.lv == vc_init());
            assert(self.bm_wf() && self.seen_g@ == s1.seen_g@.insert(ty));
            assert(self.bodies == s1.bodies && self.kk == s1.kk);
            assert(self.flag == (s1.flag || seen || s1.seen_g@.contains(EXT_PRE_SHARED_KEY) || ty == EXT_OID_FILTERS));
            assert(self.ct == s1.ct && self.d == s1.d);
            assert forall|t: u8| 1 <= t <= 12 implies self.content(t) == s1.content(t) by {}
        }
        (ty, tag, seen)
    }

    /// The second type byte: the type is known, the body starts (or is skipped for a repeated type).
    fn type_byte(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).tab_ok(env.tab.d()),
            old(self).e@.hv.k == 1,
        ensures
            final(self).wf(),
            final(self)@ == extl_step(env.g@, old(self)@, b),
            final(self).kk == old(self).kk,
            final(self).tab_ok(env.tab.d()),
    {
        proof { env.lemma_tab(); lemma_tag_inv(); }
        let ghost s1 = *self;
        proof { assert(s1 == *old(self)); assert(s1.wf()); }
        let (ty, tag, seen) = self.type_pre(b);
        proof {
            assert(s1.ct == 0);
            assert(self.slot_v(T_SA) == s1.slot_v(T_SA) && self.slot_v(T_SC) == s1.slot_v(T_SC));
        }
        self.type_slot(tag, seen, env);
        proof {
            assert(self.e.wf() && self.e@.hv.k == 2 && self.e@.hv.n as u16 == ty && self.e@.lv == vc_init());
            assert(self.bm_wf() && self.seen_g@ == s1.seen_g@.insert(ty) && self.bodies == s1.bodies && self.kk == s1.kk);
            lemma_type_wf(&s1, self, ty, tag, seen);
        }
    }

    /// The body of a first-seen type starts: its slot is made, the cursor moves to it.
    fn type_slot(&mut self, tag: u8, seen: bool, env: &Env)
        requires
            env.wf(), env.g@.k == old(self).kk@, old(self).ct == 0, tag <= 12,
            !(seen || tag == 0) ==> old(self).slot_v(tag) is None && 1 <= tag,
        ensures
            final(self).frame_n(old(self)),
            (seen || tag == 0) ==> final(self).ct == 0 && forall|t: u8| 1 <= t <= 12 ==>
                final(self).slot_v(t) == old(self).slot_v(t) && final(self).slot_wf(t) == old(self).slot_wf(t) && final(self).content(t) == old(self).content(t),
            !(seen || tag == 0) ==> {
                &&& final(self).ct == tag && final(self).slot_v(tag) is Some && final(self).slot_wf(tag)
                &&& final(self).content(tag) == Seq::<u8>::empty()
                &&& final(self).slot_v(tag) == Some(body_init(env.g@, tag_ty(tag)))
                &&& forall|t: u8| 1 <= t <= 12 && t != tag ==>
                    final(self).slot_v(t) == old(self).slot_v(t) && final(self).slot_wf(t) == old(self).slot_wf(t) && final(self).content(t) == old(self).content(t)
            },
            old(self).tab_ok(env.tab.d()) ==> final(self).tab_ok(env.tab.d()),
    {
        if seen || tag == 0 {
            self.ct = 0;
        } else {
            self.make_slot(tag, env);
            self.ct = tag;
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_type_wf(s1: &XExt, s2: &XExt, ty: u16, tag: u8, seen: bool)
    requires
        s1.wf(), s1.e@.hv.k == 1, s1.ct == 0,
        ty_tag(ty) == tag, tag <= 12, seen == s1.seen_g@.contains(ty),
        s2.e.wf(), s2.e@.hv.k == 2, s2.e@.hv.n as u16 == ty, s2.e@.lv == vc_init(),
        s2.bm_wf(), s2.seen_g@ == s1.seen_g@.insert(ty), s2.bodies == s1.bodies, s2.kk == s1.kk,
        (seen || tag == 0) ==> s2.ct == 0 && forall|t: u8| 1 <= t <= 12 ==> s2.slot_v(t) == s1.slot_v(t) && s2.slot_wf(t) == s1.slot_wf(t),
        !(seen || tag == 0) ==> {
            &&& s2.ct == tag && 1 <= tag <= 12 && s1.slot_v(tag) is None
            &&& s2.slot_v(tag) is Some && s2.slot_wf(tag)
            &&& forall|t: u8| 1 <= t <= 12 && t != tag ==> s2.slot_v(t) == s1.slot_v(t) && s2.slot_wf(t) == s1.slot_wf(t)
        },
    ensures s2.wf(),
{
    lemma_tag_inv();
    assert(s1.wf_a() && s1.wf_s() && s1.wf_l() && s1.wf_b());
    assert(s2.wf_a());
    assert forall|t: u8| 1 <= t <= 12 implies #[trigger] s2.slot_wf(t) by {
        if !(seen || tag == 0) && t == tag { } else { assert(s1.slot_wf(t)); }
    }
    assert forall|t: u8| 1 <= t <= 12 implies (#[trigger] s2.slot_v(t) is Some) == s2.seen_g@.contains(tag_ty(t)) by {
        assert(s1.slot_v(t) is Some == s1.seen_g@.contains(tag_ty(t)));
        assert(ty_tag(tag_ty(t)) == t);
        if tag != 0 { assert(tag_ty(tag) == ty); }
        if seen || tag == 0 {
            if tag == 0 { assert(tag_ty(t) != ty); } else { assert(s1.seen_g@.contains(ty)); }
        } else {
            if t == tag { assert(s2.seen_g@.contains(ty)); } else { assert(tag_ty(t) != ty); }
        }
    }
    assert forall|t: u8| 1 <= t <= 12 implies (#[trigger] s2.bodies@.contains_key(tag_ty(t))) == (s2.slot_v(t) is Some && s2.ct != t) by {
        assert(s1.bodies@.contains_key(tag_ty(t)) == (s1.slot_v(t) is Some && s1.ct != t));
        if !(seen || tag == 0) && t == tag { assert(!s1.bodies@.contains_key(tag_ty(tag))); }
    }
    assert forall|t: u8| 1 <= t <= 12 && s2.bodies@.contains_key(tag_ty(t)) implies #[trigger] s2.bodies@[tag_ty(t)] == s2.slot_v(t)->Some_0 by {
        assert(s1.bodies@[tag_ty(t)] == s1.slot_v(t)->Some_0);
        if !(seen || tag == 0) && t == tag { assert(!s1.bodies@.contains_key(tag_ty(tag))); }
    }
}


/// The entry `s` was reading is complete: its body goes to `bodies`, the cursor restarts.
#[verifier::spinoff_prover]
proof fn lemma_done_wf(s: &XExt, s2: &XExt, ty: u16)
    requires
        s.wf(), s.e@.hv.k >= 2, ty == s.e@.hv.n as u16,
        s2.bm_wf(), s2.seen_g == s.seen_g, s2.kk == s.kk,
        s2.e.wf(), s2.e@ == ec_init(), s2.ct == 0,
        forall|t: u8| 1 <= t <= 12 ==> s2.slot_v(t) == s.slot_v(t) && s2.slot_wf(t) == s.slot_wf(t),
        s2.bodies@ == (if s.bodies@.contains_key(ty) { s.bodies@ } else { s.bodies@.insert(ty, s.cur_view()) }),
    ensures s2.wf(),
{
    lemma_tag_inv();
    assert(s.wf_a() && s.wf_s() && s.wf_l() && s.wf_b());
    assert(s.seen_g@.contains(ty));
    assert(s2.wf_a());
    assert forall|t: u8| 1 <= t <= 12 implies #[trigger] s2.slot_wf(t) by { assert(s.slot_wf(t)); }
    assert forall|t: u8| 1 <= t <= 12 implies (#[trigger] s2.slot_v(t) is Some) == s2.seen_g@.contains(tag_ty(t)) by {
        assert(s.slot_v(t) is Some == s.seen_g@.contains(tag_ty(t)));
    }
    if s.ct != 0 {
        assert(1 <= s.ct <= 12);
        assert(tag_ty(s.ct) == ty);
        assert(s.slot_v(s.ct) is Some);
        assert(!s.bodies@.contains_key(ty));
    }
    assert forall|t: u8| 1 <= t <= 12 implies (#[trigger] s2.bodies@.contains_key(tag_ty(t))) == (s2.slot_v(t) is Some && s2.ct != t) by {
        assert(ty_tag(tag_ty(t)) == t);
        assert(s.bodies@.contains_key(tag_ty(t)) == (s.slot_v(t) is Some && s.ct != t));
        if s.ct == 0 && s.bodies@.contains_key(ty) { assert(s2.bodies@ == s.bodies@); }
        if tag_ty(t) == ty {
            if s.ct == 0 { assert(s.slot_v(t) is Some); }
        }
    }
    assert forall|t: u8| 1 <= t <= 12 && s2.bodies@.contains_key(tag_ty(t)) implies #[trigger] s2.bodies@[tag_ty(t)] == s2.slot_v(t)->Some_0 by {
        assert(s.bodies@.contains_key(tag_ty(t)) ==> s.bodies@[tag_ty(t)] == s.slot_v(t)->Some_0);
        if tag_ty(t) == ty && s.ct != 0 { assert(t == s.ct); }
    }
}

/// An entry byte that neither starts nor ends an entry: only the cursor moves (`m`: after the body's step).
#[verifier::spinoff_prover]
proof fn lemma_cont_wf(s1: &XExt, m: &XExt, s2: &XExt, b: u8)
    requires
        s1.wf(), m.wf(), s1.e@.hv.k != 1, m.ct == s1.ct, m.e == s1.e,
        s2.e.wf(), s2.e@ == ec_step(s1.e@, b, 2), !ec_done(s2.e@, 2),
        s2.bm_wf(), s2.seen_g == m.seen_g, s2.bodies == m.bodies, s2.ct == m.ct,
        forall|t: u8| 1 <= t <= 12 ==> s2.slot_v(t) == m.slot_v(t) && s2.slot_wf(t) == m.slot_wf(t),
    ensures s2.wf(),
{
    assert(m.wf_a() && m.wf_s() && m.wf_l() && m.wf_b());
    assert(s1.wf_a());
    assert(s2.wf_a());
    assert forall|t: u8| 1 <= t <= 12 implies #[trigger] s2.slot_wf(t) by { assert(m.slot_wf(t)); }
    assert forall|t: u8| 1 <= t <= 12 implies (#[trigger] s2.slot_v(t) is Some) == s2.seen_g@.contains(tag_ty(t)) by {
        assert(m.slot_v(t) is Some == m.seen_g@.contains(tag_ty(t)));
    }
    assert forall|t: u8| 1 <= t <= 12 implies (#[trigger] s2.bodies@.contains_key(tag_ty(t))) == (s2.slot_v(t) is Some && s2.ct != t) by {
        assert(m.bodies@.contains_key(tag_ty(t)) == (m.slot_v(t) is Some && m.ct != t));
    }
    assert forall|t: u8| 1 <= t <= 12 && s2.bodies@.contains_key(tag_ty(t)) implies #[trigger] s2.bodies@[tag_ty(t)] == s2.slot_v(t)->Some_0 by {
        assert(m.bodies@[tag_ty(t)] == m.slot_v(t)->Some_0);
    }
}


/// 0: absent; 1: present and its result is `Some`; 2: present and it is `None`.
pub open spec fn c_oo<T>(o: Option<Option<T>>) -> u8 {
    match o { None => 0, Some(None) => 2, Some(Some(_)) => 1 }
}

/// 0: absent; 1: present and true; 2: present and false.
pub open spec fn c_ob(o: Option<bool>) -> u8 {
    match o { None => 0, Some(true) => 1, Some(false) => 2 }
}

/// What `ch_pick` reads of the extensions, as small codes.
pub struct ExtIn {
    pub ext_bad: bool,
    pub sn: u8,
    pub sn2: bool,
    pub sg: u8,
    pub sa: u8,
    pub al: u8,
    pub pk: u8,
    pub ed: u8,
    pub sv: u8,
    pub sv13: bool,
    pub ck: u8,
    pub pm: u8,
    pub sc: u8,
    pub ks: u8,
    pub tp: bool,
}

impl ExtIn {
    pub open spec fn of(&self, i: ChIn) -> bool {
        &&& self.ext_bad == i.ext_bad && self.sn == c_oo(i.sn) && self.sn2 == i.sn2 && self.sg == c_oo(i.sg) && self.sa == c_oo(i.sa)
        &&& self.al == c_oo(i.al) && self.pk == c_ob(i.pk) && self.ed == c_ob(i.ed) && self.sv == c_oo(i.sv)
        &&& self.sv13 == i.sv13 && self.ck == c_ob(i.ck) && self.pm == c_oo(i.pm) && self.sc == c_oo(i.sc)
        &&& self.ks == c_oo(i.ks) && self.tp == (i.tp is Some)
    }

    /// The codes of the bodies in `m`.
    pub open spec fn of_slots(&self, m: Map<u16, BodyS>, flag: bool) -> bool {
        &&& self.ext_bad == flag
        &&& self.sn == c_oo(sn_of(slot(m, EXT_SERVER_NAME)))
        &&& self.sn2 == sn2_of(slot(m, EXT_SERVER_NAME))
        &&& self.sg == c_oo(l16_of(EXT_SUPPORTED_GROUPS, slot(m, EXT_SUPPORTED_GROUPS)))
        &&& self.sa == c_oo(l16_of(EXT_SIGNATURE_ALGORITHMS, slot(m, EXT_SIGNATURE_ALGORITHMS)))
        &&& self.al == c_oo(alpn_of(slot(m, EXT_ALPN)))
        &&& self.pk == c_ob(pk_of(slot(m, EXT_PRE_SHARED_KEY)))
        &&& self.ed == c_ob(ed_of(slot(m, EXT_EARLY_DATA)))
        &&& self.sv == c_oo(l16_of(EXT_SUPPORTED_VERSIONS, slot(m, EXT_SUPPORTED_VERSIONS)))
        &&& self.sv13 == has13_of(slot(m, EXT_SUPPORTED_VERSIONS))
        &&& self.ck == c_ob(ck_of(slot(m, EXT_COOKIE)))
        &&& self.pm == c_oo(modes_of(slot(m, EXT_PSK_KEY_EXCHANGE_MODES)))
        &&& self.sc == c_oo(l16_of(EXT_SIGNATURE_ALGORITHMS_CERT, slot(m, EXT_SIGNATURE_ALGORITHMS_CERT)))
        &&& self.ks == c_oo(ks_of(slot(m, EXT_KEY_SHARE)))
        &&& self.tp == (tp_of(slot(m, EXT_QUIC_TRANSPORT_PARAMETERS)) is Some)
    }
}

impl XExt {
    /// A finished extension list: every started body is in `bodies`.
    pub open spec fn at_end(&self) -> bool { self.e@.hv.k == 0 }

    pub fn ends(&self) -> (r: bool)
        requires self.wf(),
        ensures r == self.at_end(),
    {
        proof { assert(self.wf_a()); }
        self.e.hv.kis(0)
    }

    /// `bodies` holds the slot of `tag`.
    proof fn lemma_slot_body(&self, tag: u8)
        requires self.wf(), self.at_end(), 1 <= tag <= 12,
        ensures slot(self.bodies@, tag_ty(tag)) == self.slot_v(tag),
    {
        assert(self.wf_a() && self.wf_b());
        assert(self.ct == 0);
        lemma_tag_inv();
    }

    pub fn code_sn(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(sn_of(slot(self.bodies@, EXT_SERVER_NAME))),
    {
        proof { self.lemma_slot_body(T_SN); assert(self.slot_wf(T_SN)); assert(tag_ty(T_SN) == EXT_SERVER_NAME); }
        match &self.sn { None => 0, Some(x) => if x.res() == 0 { 2 } else { 1 } }
    }

    /// server_name names two hosts.
    pub fn code_sn2(&self) -> (c: bool)
        requires self.wf(), self.at_end(),
        ensures c == sn2_of(slot(self.bodies@, EXT_SERVER_NAME)),
    {
        proof { self.lemma_slot_body(T_SN); assert(self.slot_wf(T_SN)); assert(tag_ty(T_SN) == EXT_SERVER_NAME); }
        match &self.sn { None => false, Some(x) => x.twice() }
    }

    pub fn code_sg(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(l16_of(EXT_SUPPORTED_GROUPS, slot(self.bodies@, EXT_SUPPORTED_GROUPS))),
    {
        proof { self.lemma_slot_body(T_SG); assert(self.slot_wf(T_SG)); assert(tag_ty(T_SG) == EXT_SUPPORTED_GROUPS); }
        match &self.sg { None => 0, Some(x) => if x.ok(2, 0xffff) { 1 } else { 2 } }
    }

    pub fn code_sa(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(l16_of(EXT_SIGNATURE_ALGORITHMS, slot(self.bodies@, EXT_SIGNATURE_ALGORITHMS))),
    {
        proof { self.lemma_slot_body(T_SA); assert(self.slot_wf(T_SA)); assert(tag_ty(T_SA) == EXT_SIGNATURE_ALGORITHMS); }
        match &self.sa { None => 0, Some(x) => if x.ok(2, 0xfffe) { 1 } else { 2 } }
    }

    pub fn code_sc(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(l16_of(EXT_SIGNATURE_ALGORITHMS_CERT, slot(self.bodies@, EXT_SIGNATURE_ALGORITHMS_CERT))),
    {
        proof { self.lemma_slot_body(T_SC); assert(self.slot_wf(T_SC)); assert(tag_ty(T_SC) == EXT_SIGNATURE_ALGORITHMS_CERT); }
        match &self.sc { None => 0, Some(x) => if x.ok(2, 0xfffe) { 1 } else { 2 } }
    }

    /// supported_versions: the code, and whether TLS 1.3 is in it.
    pub fn code_sv(&self) -> (r: (u8, bool))
        requires self.wf(), self.at_end(),
        ensures
            r.0 == c_oo(l16_of(EXT_SUPPORTED_VERSIONS, slot(self.bodies@, EXT_SUPPORTED_VERSIONS))),
            r.1 == has13_of(slot(self.bodies@, EXT_SUPPORTED_VERSIONS)),
    {
        proof { self.lemma_slot_body(T_SV); assert(self.slot_wf(T_SV)); assert(tag_ty(T_SV) == EXT_SUPPORTED_VERSIONS); }
        match &self.sv {
            None => (0, false),
            Some(x) => {
                let ok = x.ok(1, 254);
                (if ok { 1 } else { 2 }, ok && x.sm.hit)
            }
        }
    }

    pub fn code_al(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(alpn_of(slot(self.bodies@, EXT_ALPN))),
    {
        proof { self.lemma_slot_body(T_AL); assert(self.slot_wf(T_AL)); assert(tag_ty(T_AL) == EXT_ALPN); }
        match &self.al { None => 0, Some(x) => if x.result_some() { 1 } else { 2 } }
    }

    pub fn code_pk(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_ob(pk_of(slot(self.bodies@, EXT_PRE_SHARED_KEY))),
    {
        proof { self.lemma_slot_body(T_PK); assert(self.slot_wf(T_PK)); assert(tag_ty(T_PK) == EXT_PRE_SHARED_KEY); }
        match &self.pk { None => 0, Some(x) => if x.ok() { 1 } else { 2 } }
    }

    pub fn code_ed(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_ob(ed_of(slot(self.bodies@, EXT_EARLY_DATA))),
    {
        proof { self.lemma_slot_body(T_ED); assert(tag_ty(T_ED) == EXT_EARLY_DATA); }
        match &self.ed { None => 0, Some(e) => if *e { 2 } else { 1 } }
    }

    pub fn code_ck(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_ob(ck_of(slot(self.bodies@, EXT_COOKIE))),
    {
        proof { self.lemma_slot_body(T_CK); assert(self.slot_wf(T_CK)); assert(tag_ty(T_CK) == EXT_COOKIE); }
        match &self.ck { None => 0, Some(x) => if x.done(2) && 1 <= x.n && x.n <= 0xffff { 1 } else { 2 } }
    }

    pub fn code_pm(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(modes_of(slot(self.bodies@, EXT_PSK_KEY_EXCHANGE_MODES))),
    {
        proof { self.lemma_slot_body(T_PM); assert(self.slot_wf(T_PM)); assert(tag_ty(T_PM) == EXT_PSK_KEY_EXCHANGE_MODES); }
        match &self.pm { None => 0, Some(x) => if x.result_some() { 1 } else { 2 } }
    }

    pub fn code_ks(&self) -> (c: u8)
        requires self.wf(), self.at_end(),
        ensures c == c_oo(ks_of(slot(self.bodies@, EXT_KEY_SHARE))),
    {
        proof { self.lemma_slot_body(T_KS); assert(self.slot_wf(T_KS)); assert(tag_ty(T_KS) == EXT_KEY_SHARE); }
        match &self.ks { None => 0, Some(x) => if x.result_some() { 1 } else { 2 } }
    }

    pub fn has_tp(&self) -> (c: bool)
        requires self.wf(), self.at_end(),
        ensures c == (tp_of(slot(self.bodies@, EXT_QUIC_TRANSPORT_PARAMETERS)) is Some),
    {
        proof { self.lemma_slot_body(T_TP); assert(tag_ty(T_TP) == EXT_QUIC_TRANSPORT_PARAMETERS); }
        self.tp.is_some()
    }

    /// The codes `ch_pick` reads.
    pub fn summary(&self) -> (r: ExtIn)
        requires self.wf(), self.at_end(),
        ensures r.of_slots(self.bodies@, self.flag),
    {
        let sv = self.code_sv();
        ExtIn {
            ext_bad: self.flag, sn: self.code_sn(), sn2: self.code_sn2(), sg: self.code_sg(), sa: self.code_sa(), al: self.code_al(),
            pk: self.code_pk(), ed: self.code_ed(), sv: sv.0, sv13: sv.1, ck: self.code_ck(), pm: self.code_pm(),
            sc: self.code_sc(), ks: self.code_ks(), tp: self.has_tp(),
        }
    }
}


/// What the bodies tell the caller besides the verdict.
pub struct ExtOut {
    pub h3: bool,
    pub p256: bool,
    pub sa_mask: u64,
    pub sc_some: bool,
    pub sc_mask: u64,
    pub ks_cnt: u32,
    pub ks_sec: Option<u32>,
    pub share: [u8; 65],
    pub share_ok: bool,
}

impl ExtOut {
    pub open spec fn of_slots(&self, m: Map<u16, BodyS>) -> bool {
        &&& self.h3 == (match al_at(m) { Some(a) => a.l.l.hit, None => false })
        &&& self.p256 == (match l16_at(m, EXT_SUPPORTED_GROUPS) { Some(u) => u.sm.hit, None => false })
        &&& self.sa_mask == (match l16_at(m, EXT_SIGNATURE_ALGORITHMS) { Some(u) => u.sm.mask, None => 0 })
        &&& self.sc_some == (l16_at(m, EXT_SIGNATURE_ALGORITHMS_CERT) is Some)
        &&& self.sc_mask == (match l16_at(m, EXT_SIGNATURE_ALGORITHMS_CERT) { Some(u) => u.sm.mask, None => 0 })
        &&& self.ks_cnt as nat == (match ks_at(m) { Some(k) => k.l.cnt, None => 0 })
        &&& opt_nat(self.ks_sec) == (match ks_at(m) { Some(k) => k.l.sec, None => None })
        &&& (match ks_at(m) {
            Some(k) => k.l.sec matches Some(i) ==> i < k.l.list.len() && (self.share_ok ==> self.share@ == k.l.list[i as int].key_exchange)
                && (!self.share_ok ==> k.l.list[i as int].key_exchange.len() != 65),
            None => true,
        })
    }
}

impl XExt {
    pub fn outs(&self) -> (r: ExtOut)
        requires self.wf(), self.at_end(),
        ensures r.of_slots(self.bodies@),
    {
        proof {
            self.lemma_slot_body(T_AL); self.lemma_slot_body(T_SG); self.lemma_slot_body(T_SA);
            self.lemma_slot_body(T_SC); self.lemma_slot_body(T_KS);
            assert(self.slot_wf(T_AL) && self.slot_wf(T_SG) && self.slot_wf(T_SA) && self.slot_wf(T_SC) && self.slot_wf(T_KS));
            assert(tag_ty(T_AL) == EXT_ALPN && tag_ty(T_SG) == EXT_SUPPORTED_GROUPS && tag_ty(T_SA) == EXT_SIGNATURE_ALGORITHMS);
            assert(tag_ty(T_SC) == EXT_SIGNATURE_ALGORITHMS_CERT && tag_ty(T_KS) == EXT_KEY_SHARE);
        }
        let h3 = match &self.al { Some(x) => x.hit(), None => false };
        let p256 = match &self.sg { Some(x) => x.sm.hit, None => false };
        let sa_mask = match &self.sa { Some(x) => x.sm.mask, None => 0 };
        let sc_some = self.sc.is_some();
        let sc_mask = match &self.sc { Some(x) => x.sm.mask, None => 0 };
        match &self.ks {
            Some(x) => {
                let sh = x.share_out();
                ExtOut { h3, p256, sa_mask, sc_some, sc_mask, ks_cnt: x.cnt(), ks_sec: x.sec(), share: sh.0, share_ok: sh.1 }
            }
            None => ExtOut { h3, p256, sa_mask, sc_some, sc_mask, ks_cnt: 0, ks_sec: None, share: [0u8; 65], share_ok: false },
        }
    }

}

} // verus!

// The fields `XExt::heap_bytes` counts as owning no heap: none has drop glue, so none holds an allocation.
const _: () = assert!(!core::mem::needs_drop::<XEc>() && !core::mem::needs_drop::<Option<XKs>>()
    && !core::mem::needs_drop::<Option<XSn>>() && !core::mem::needs_drop::<Option<XL16>>()
    && !core::mem::needs_drop::<Option<XAl>>() && !core::mem::needs_drop::<Option<XPk>>()
    && !core::mem::needs_drop::<Option<XVc>>() && !core::mem::needs_drop::<Option<XPm>>()
    && !core::mem::needs_drop::<Option<XTp>>() && !core::mem::needs_drop::<Ghost<Set<u16>>>()
    && !core::mem::needs_drop::<Ghost<Map<u16, BodyS>>>() && !core::mem::needs_drop::<Ghost<Option<ChKeptView>>>());
// `heap_bytes`'s 8 bytes per bitmap word.
const _: () = assert!(core::mem::size_of::<u64>() == 8);
