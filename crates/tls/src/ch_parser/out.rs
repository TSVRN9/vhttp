//! The parser's answer at the body's end.
#[allow(unused_imports)]
use crate::ch_machine::*;
use vstd::prelude::*;

verus! {

pub struct ChOut {
    pub alert: Option<u64>,
    pub aes: bool,
    pub h3: bool,
    pub p256: bool,
    pub sa_mask: u64,
    pub sc_some: bool,
    pub sc_mask: u64,
    pub ks_cnt: usize,
    pub ks_sec: Option<usize>,
    pub cmp: bool,
    pub share: [u8; 65],
    pub share_ok: bool,
}

impl ChOut {
    pub open spec fn ok(&self, s: ChS) -> bool {
        &&& self.alert == (match ch_result(s) { Err(e) => Some(e), Ok(_) => None })
        &&& ch_result(s) is Ok ==> {
            &&& self.aes == ch_aes(s) &&& self.h3 == ch_h3(s) &&& self.p256 == ch_p256(s)
            &&& self.sa_mask == ch_sa_mask(s) &&& self.sc_some == ch_sc_some(s) &&& self.sc_mask == ch_sc_mask(s)
            &&& self.ks_cnt as nat == ch_ks_cnt(s)
            &&& (match self.ks_sec { Some(i) => ch_ks_sec(s) == Some(i as nat), None => ch_ks_sec(s) is None })
            &&& self.cmp == cmp_flag(s)
            &&& ch_ks_sec(s) matches Some(i) ==> ch_result(s)->Ok_0.key_shares matches Some(ks) && i < ks.len() && {
                &&& self.share_ok ==> self.share@ == ks[i as int].key_exchange
                &&& !self.share_ok ==> ks[i as int].key_exchange.len() != 65
            }
        }
    }
}

} // verus!
