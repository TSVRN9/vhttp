//! `TlsServer`: the handshake (`ServerHandshake`) with the record of what crossed its boundary (`SpecHsWire`), erased at
//! run time. It is the crate's `TlsApi`, and its `wf` keeps `wire_inv`, so `TlsApi::lemma_wf` gives `rfc8446_server` of
//! the record at every moment.
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api::*;
#[allow(unused_imports)]
use crate::api_spec::*;
use crate::codes::*;
use crate::config::ServerConfig;
#[allow(unused_imports)]
use crate::flight::*;
use crate::hs_exec::ServerHandshake;
#[allow(unused_imports)]
use crate::rfc8446::*;
#[allow(unused_imports)]
use crate::rfc8446_inv::*;
#[allow(unused_imports)]
use crate::server::*;

verus! {

pub struct TlsServer<'a> {
    hs: ServerHandshake<'a>,
    wire: Ghost<SpecHsWire>,
}

impl<'a> TlsApi<'a> for TlsServer<'a> {
    closed spec fn view(&self) -> SpecTls {
        SpecTls { hs: self.hs@, cfg: self.hs.cfg_view(), tp: self.hs.tp_view(), wire: self.wire@ }
    }

    closed spec fn wf(&self) -> bool {
        self.hs.wf() && wire_inv(self.hs.cfg_view(), self.hs.tp_view(), self.hs@, self.wire@)
    }

    closed spec fn mem_len(&self) -> nat {
        self.hs.mem_len()
    }

    proof fn lemma_wf(&self) {
        self.hs.lemma_wf();
        lemma_mem_tls_parts();
        lemma_wire_rfc(self.hs.cfg_view(), self.hs.tp_view(), self.hs@, self.wire@);
        lemma_wire_left(self.view());
    }

    fn new(cfg: &'a ServerConfig, local_tp: Vec<u8>, Tracked(b): Tracked<&mut Budget>) -> (r: Self) {
        proof {
            lemma_tls_cost_values();
        }
        let hs = ServerHandshake::new_b(cfg, local_tp, Tracked(b));
        proof {
            lemma_wire_start(hs.cfg_view(), hs.tp_view(), hs@);
        }
        TlsServer { hs, wire: Ghost(wire_start()) }
    }

    fn on_crypto(
        &mut self,
        level: Level,
        data: &[u8],
        rand: &TlsRand,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: (Result<(), u64>, CapVec<TlsEvent>)) {
        hide(spec_on_crypto);
        hide(wire_inv);
        let ghost v = TlsApi::view(self);
        proof {
            self.hs.lemma_wf();
            rand.lemma_parts();
            crate::send_bound::theorem_send_bound(v.cfg, v.tp, v.hs, level, data@, rand@);
            crate::send_bound::theorem_params_fit(v.cfg, v.tp, v.hs, level, data@, rand@);
            crate::send_bound::theorem_send_pot(v.cfg, v.tp, v.hs, level, data@, rand@);
            crate::rfc_scope::theorem_tls_err_in_scope(v.cfg, v.tp, v.hs, level, data@, rand@);
            theorem_wire_step(v.cfg, v.tp, v.hs, v.wire, level, data@, rand@);
        }
        let r = self.hs.on_crypto_cv_b(level, data, rand, Tracked(b));
        self.wire = Ghost(tls_next(v, level, data@, rand@).wire);
        proof {
            assert(tls_events(r.1@) =~= crate::flight_s::evs_view(r.1@));
            assert(Seq::<SpecTlsEvent>::empty() + tls_events(r.1@) =~= tls_events(r.1@));
        }
        r
    }

    fn pending(&self, level: Level) -> (r: bool) {
        self.hs.pending(level)
    }

    fn tp_held(&self) -> (r: Option<(&[u8], usize)>) {
        self.hs.tp_held()
    }

    fn drop_empty(&self, Tracked(b): Tracked<&mut Budget>) {
        proof {
            lemma_tls_cost_values();
        }
        tick(Tracked(b), 0x100);
    }
}

} // verus!

// `ServerHandshake::mem_len` counts the struct's own bytes (0x1000, hs_exec.rs); the record adds none.
const _: () = assert!(core::mem::size_of::<TlsServer<'static>>() == core::mem::size_of::<ServerHandshake<'static>>());
