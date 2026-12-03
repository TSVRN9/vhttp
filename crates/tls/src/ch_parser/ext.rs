//! Exec mirror of the extension-list machine (`ExtL`) and the extension block (`XbS`).
use super::env::*;
use super::kept::*;
use super::ks::*;
use super::leaf::*;
use super::lists::*;
use super::sn::*;
use super::sums::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
use crate::codes::*;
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

pub open spec fn env_of(cd: Seq<u16>, kk: Option<ChKeptView>) -> ChEnv {
    ChEnv { cfg: CfgTable { d: cd, chain_masks: Seq::empty(), key_bits: Seq::empty() }, k: kk }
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
    pub cd: Ghost<Seq<u16>>,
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
        let env = env_of(self.cd@, self.kk@);
        if tag == T_KS { match &self.ks { Some(x) => x.wf(), None => true } }
        else if tag == T_SN { match &self.sn { Some(x) => x.wf() && x.l.rf@ == sn_ref(env), None => true } }
        else if tag == T_SG { match &self.sg { Some(x) => x.wf() && x.p@ == l16_lp(env, EXT_SUPPORTED_GROUPS) && x.use_tab == false, None => true } }
        else if tag == T_SA { match &self.sa { Some(x) => x.wf() && x.p@ == l16_lp(env, EXT_SIGNATURE_ALGORITHMS) && x.use_tab == true, None => true } }
        else if tag == T_SV { match &self.sv { Some(x) => x.wf() && x.p@ == l16_lp(env, EXT_SUPPORTED_VERSIONS) && x.use_tab == false, None => true } }
        else if tag == T_SC { match &self.sc { Some(x) => x.wf() && x.p@ == l16_lp(env, EXT_SIGNATURE_ALGORITHMS_CERT) && x.use_tab == true, None => true } }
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

    pub closed spec fn wf(&self) -> bool {
        &&& self.e.wf()
        &&& self.e@.hv.k < 2 ==> self.e@.lv == vc_init()
        &&& self.bm_wf()
        &&& self.ct <= 12
        &&& self.ct != 0 ==> self.e@.hv.k >= 2 && ty_tag(self.e@.hv.n as u16) == self.ct
        &&& self.e@.hv.k >= 2 ==> self.seen_g@.contains(self.e@.hv.n as u16)
        &&& self.e@.hv.k < 2 ==> self.ct == 0
        &&& forall|tag: u8| 1 <= tag <= 12 ==> #[trigger] self.slot_wf(tag)
        // a slot is made when its type is first seen
        &&& forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] self.slot_v(tag) is Some) == self.seen_g@.contains(tag_ty(tag))
        // a type's body is in `bodies` once its first entry is complete
        &&& forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] self.bodies@.contains_key(tag_ty(tag))) == (self.slot_v(tag) is Some && self.ct != tag)
        &&& forall|tag: u8| 1 <= tag <= 12 && self.bodies@.contains_key(tag_ty(tag)) ==> #[trigger] self.bodies@[tag_ty(tag)] == self.slot_v(tag)->Some_0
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
    pub fn new() -> (r: XExt)
        ensures
            r.wf(),
            r@ == extl_init(),
            r.kk@ is None,
            forall|tag: u8| 1 <= tag <= 12 ==> (#[trigger] r.slot_v(tag)) is None,
    {
        let seen = vec![0u64; 1024];
        let r = XExt {
            e: XEc::new(), ct: 0, ks: None, sn: None, sg: None, sa: None, sv: None, sc: None, al: None, pk: None,
            ed: None, ck: None, pm: None, tp: None, seen, seen_g: Ghost(Set::empty()), bodies: Ghost(Map::empty()),
            flag: false, d: Ghost(0), kk: Ghost(None), cd: Ghost(Seq::empty()),
        };
        proof {
            assert forall|t: u16| #[trigger] r.seen_g@.contains(t) == bit(r.seen@[t as int / 64], (t as nat) % 64) by {
                assert(r.seen@[t as int / 64] == 0u64);
                lemma_bit_zero(((t as nat) % 64) as u64);
            }
            assert(r@.seen =~= Set::<u16>::empty());
            assert(r@.bodies =~= Map::<u16, BodyS>::empty());
        }
        r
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
        ensures final(self).bm_wf(), final(self).seen_g@ == old(self).seen_g@.insert(ty),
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
    pub closed spec fn tab_ok(&self, d: Seq<u16>) -> bool {
        (self.sa is None && self.sc is None) || self.cd@ == d
    }

    pub closed spec fn frame(&self, o: &XExt) -> bool {
        &&& self.e == o.e && self.ct == o.ct && self.seen_g == o.seen_g && self.bodies == o.bodies
        &&& self.flag == o.flag && self.d == o.d && self.kk == o.kk && self.cd == o.cd && self.seen == o.seen
    }

    /// `body_step` on the entry being read.
    pub fn step_cur(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).tab_ok(env.tab.d()),
            old(self).ct != 0,
        ensures
            final(self).wf(),
            final(self).cur_view() == body_step(old(self).cur_view(), b),
            final(self).frame(old(self)),
    {
        proof { env.lemma_lens(); env.lemma_tab(); }
        let ct = self.ct;
        proof { assert(1 <= ct <= 12); assert(self.slot_wf(ct)); }
        proof {
            lemma_tag_inv();
            assert(tag_ty(ct) == self.e@.hv.n as u16);
            assert(self.slot_v(ct) is Some);
        }
        if ct == T_KS { self.step_ks(b); }
        else if ct == T_SN { self.step_sn(b, env); }
        else if ct == T_SG { self.step_sg(b, env); }
        else if ct == T_SA { self.step_sa(b, env); }
        else if ct == T_SV { self.step_sv(b, env); }
        else if ct == T_SC { self.step_sc(b, env); }
        else if ct == T_AL { self.step_al(b, env); }
        else if ct == T_PK { self.step_pk(b); }
        else if ct == T_ED { self.step_ed(); }
        else if ct == T_CK { self.step_ck(b); }
        else if ct == T_PM { self.step_pm(b); }
        else { self.step_tp(b, env); }
    }

    fn step_ks(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_KS, old(self).slot_v(T_KS) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_KS)); }
        if let Some(x) = &mut self.ks { x.step(b); }
        proof { self.wf_after(old(self), T_KS); }
    }

    fn step_sn(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SN, old(self).slot_v(T_SN) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_SN)); }
        if let Some(x) = &mut self.sn {
            let n = x.hc_n();
            let ra = env.ra_sn(n, Ghost(x@.l.hc.n));
            let _ = x.step(b, ra);
        }
        proof { self.wf_after(old(self), T_SN); }
    }

    fn step_sg(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SG, old(self).slot_v(T_SG) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_SG)); env.lemma_tab(); }
        if let Some(x) = &mut self.sg {
            let n = x.cm_n();
            let ra = env.ra16(EXT_SUPPORTED_GROUPS, n, Ghost(x@.sm.cm.n));
            x.step(b, 2, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SG); }
    }

    fn step_sa(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SA, old(self).slot_v(T_SA) is Some,
            old(self).cd@ == env.tab.d(),
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_SA)); env.lemma_tab(); }
        if let Some(x) = &mut self.sa {
            let n = x.cm_n();
            let ra = env.ra16(EXT_SIGNATURE_ALGORITHMS, n, Ghost(x@.sm.cm.n));
            x.step(b, 2, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SA); }
    }

    fn step_sv(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SV, old(self).slot_v(T_SV) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_SV)); env.lemma_tab(); }
        if let Some(x) = &mut self.sv {
            let n = x.cm_n();
            let ra = env.ra16(EXT_SUPPORTED_VERSIONS, n, Ghost(x@.sm.cm.n));
            x.step(b, 1, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SV); }
    }

    fn step_sc(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_SC, old(self).slot_v(T_SC) is Some,
            old(self).cd@ == env.tab.d(),
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_SC)); env.lemma_tab(); }
        if let Some(x) = &mut self.sc {
            let n = x.cm_n();
            let ra = env.ra16(EXT_SIGNATURE_ALGORITHMS_CERT, n, Ghost(x@.sm.cm.n));
            x.step(b, 2, env.tab, ra);
        }
        proof { self.wf_after(old(self), T_SC); }
    }

    fn step_al(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_AL, old(self).slot_v(T_AL) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_AL)); }
        if let Some(x) = &mut self.al {
            let n = x.cm_n();
            let ra = env.ra_al(n, Ghost(x@.cm.n));
            x.step(b, ra);
        }
        proof { self.wf_after(old(self), T_AL); }
    }

    fn step_pk(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_PK, old(self).slot_v(T_PK) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_PK)); }
        if let Some(x) = &mut self.pk { x.step(b); }
        proof { self.wf_after(old(self), T_PK); }
    }

    fn step_ed(&mut self)
        requires old(self).wf(), old(self).ct == T_ED, old(self).slot_v(T_ED) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), 0), final(self).frame(old(self)),
    {
        self.ed = Some(true);
        proof { self.wf_after(old(self), T_ED); }
    }

    fn step_ck(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_CK, old(self).slot_v(T_CK) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_CK)); }
        if let Some(x) = &mut self.ck { x.step(b, 2); }
        proof { self.wf_after(old(self), T_CK); }
    }

    fn step_pm(&mut self, b: u8)
        requires old(self).wf(), old(self).ct == T_PM, old(self).slot_v(T_PM) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_PM)); }
        if let Some(x) = &mut self.pm { x.step(b); }
        proof { self.wf_after(old(self), T_PM); }
    }

    fn step_tp(&mut self, b: u8, env: &Env)
        requires
            old(self).wf(), env.wf(), env.g@.k == old(self).kk@, old(self).ct == T_TP, old(self).slot_v(T_TP) is Some,
        ensures final(self).wf(), final(self).cur_view() == body_step(old(self).cur_view(), b), final(self).frame(old(self)),
    {
        proof { assert(old(self).slot_wf(T_TP)); }
        if let Some(x) = &mut self.tp {
            let n = x.cm_n();
            let ra = env.ra_tp(n, Ghost(x@.cm.n));
            x.step(b, ra);
        }
        proof { self.wf_after(old(self), T_TP); }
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
}

} // verus!
