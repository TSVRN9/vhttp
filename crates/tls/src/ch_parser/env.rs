//! What every step is given besides the byte: the scheme table, CH1's kept copy (CH2 only) and their spec views.
use super::kept::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
use crate::codes::*;
use crate::config::SchemeTable;
use vstd::prelude::*;

verus! {

/// CH1's random and session id, the references CH2's are compared against.
pub open spec fn rf_rnd(k: Option<ChKeptView>) -> Seq<u8> { match k { Some(c) => c.random, None => Seq::empty() } }

pub open spec fn rf_sid(k: Option<ChKeptView>) -> Seq<u8> { match k { Some(c) => c.legacy_session_id, None => Seq::empty() } }

pub struct Env<'a> {
    pub tab: &'a SchemeTable,
    pub ch1: Option<&'a ChKept>,
    pub g: Ghost<ChEnv>,
}

impl<'a> Env<'a> {
    pub fn new(tab: &'a SchemeTable, ch1: Option<&'a ChKept>, Ghost(g): Ghost<ChEnv>) -> (r: Env<'a>)
        requires
            tab.wf(), tab.d() == g.cfg.d,
            match ch1 { Some(c) => c.wf() && g.k == Some(c.view()), None => g.k is None },
        ensures r.wf(), r.g@ == g, r.tab == tab, r.ch1 == ch1,
    {
        Env { tab, ch1, g: Ghost(g) }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.tab.wf()
        &&& self.tab.d() == self.g@.cfg.d
        &&& match self.ch1 {
            Some(c) => c.wf() && self.g@.k == Some(c.view()),
            None => self.g@.k is None,
        }
    }

    pub proof fn lemma_tab(&self)
        requires self.wf(),
        ensures self.tab.wf(), self.tab.d() == self.g@.cfg.d,
    {}

    /// Every reference the bodies compare against is short enough for a saturating counter.
    pub proof fn lemma_lens(&self)
        requires self.wf(),
        ensures
            forall|t: u16| is_l16(t) ==> (#[trigger] l16_ref(self.g@, t)).len() < u32::MAX,
            al_ref(self.g@).len() < u32::MAX,
            sn_ref(self.g@).len() < u32::MAX,
            tp_ref(self.g@).len() < u32::MAX,
    {
        if let Some(c) = self.ch1 {
            c.lemma_view();
            c.lemma_lens();
            assert forall|t: u16| is_l16(t) implies (#[trigger] l16_ref(self.g@, t)).len() < u32::MAX by {
                c.lemma_ref(self.g@.cfg, t);
                assert(self.g@ == ChEnv { cfg: self.g@.cfg, k: Some(c.view()) });
                assert(0 <= l16_fld(t) as int && (l16_fld(t) as int) < 10);
                assert(c.bytes_pub(l16_fld(t) as int).len() <= 0x1_0000);
            }
        }
    }

    /// The reference list's element at the compare's index (`n` true, `n_sat` its saturated copy).
    pub fn ra16(&self, t: u16, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u16>)
        requires
            self.wf(), is_l16(t),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < l16_ref(self.g@, t).len() { Some(l16_ref(self.g@, t)[n as int]) } else { None::<u16> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                let fi = if t == EXT_SUPPORTED_VERSIONS { F_SV } else if t == EXT_SUPPORTED_GROUPS { F_SG }
                    else if t == EXT_SIGNATURE_ALGORITHMS { F_SA } else { F_SC };
                c.get16(fi, n_sat)
            }
            None => None,
        }
    }

    pub fn ra_al(&self, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u8>)
        requires
            self.wf(),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < al_ref(self.g@).len() { Some(al_ref(self.g@)[n as int]) } else { None::<u8> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                c.get8(F_AL, n_sat)
            }
            None => None,
        }
    }

    pub fn ra_sn(&self, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u8>)
        requires
            self.wf(),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < sn_ref(self.g@).len() { Some(sn_ref(self.g@)[n as int]) } else { None::<u8> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                c.get8(F_SN, n_sat)
            }
            None => None,
        }
    }

    pub fn ra_tp(&self, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u8>)
        requires
            self.wf(),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < tp_ref(self.g@).len() { Some(tp_ref(self.g@)[n as int]) } else { None::<u8> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                c.get8(F_TP, n_sat)
            }
            None => None,
        }
    }

    pub fn ra_rnd(&self, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u8>)
        requires
            self.wf(),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < rf_rnd(self.g@.k).len() { Some(rf_rnd(self.g@.k)[n as int]) } else { None::<u8> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                c.get8(F_RND, n_sat)
            }
            None => None,
        }
    }

    pub fn ra_sid(&self, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u8>)
        requires
            self.wf(),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < rf_sid(self.g@.k).len() { Some(rf_sid(self.g@.k)[n as int]) } else { None::<u8> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                c.get8(F_SID, n_sat)
            }
            None => None,
        }
    }

    pub fn ra_cs(&self, n_sat: u32, Ghost(n): Ghost<nat>) -> (r: Option<u16>)
        requires
            self.wf(),
            n_sat as nat == (if n < u32::MAX as nat { n } else { u32::MAX as nat }),
        ensures
            r == (if n < cs_lp(self.g@.k).r.len() { Some(cs_lp(self.g@.k).r[n as int]) } else { None::<u16> }),
    {
        match self.ch1 {
            Some(c) => {
                proof { c.lemma_view(); c.lemma_lens(); }
                c.get16(F_CS, n_sat)
            }
            None => None,
        }
    }
}

} // verus!
