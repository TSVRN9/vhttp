//! `QuicServerG<'a, C, T, H, S>` (fill QT-7, `impl QuicServerApi`): one QUIC+TLS+HTTP/3 connection over any
//! `H3ServerApi` (the connection's and h3's only door) and any `TlsApi`. `C` and `H` are the connection and h3 types
//! `S` is built over; the glue never names them (ruling QSG-R1: they stay as parameters, so the shell's
//! instantiation reads `QuicServerG<Connection, ServerHandshake, H3Conn, H3ServerG<Connection, H3Conn>>`).
//!
//! The fields are legacy `QuicServer`'s, with `S` for `H3Server` and `T` for `ServerHandshake`; the view is
//! `SpecQuicServer`, and `wf` is the callees' `wf` with the glue's invariant over the view (`inv::qsg_inv`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::*;
use crate::api_spec::qs_view::*;
use crate::server::TlsCall;
use byteq::capvec::CapVec;
use core::marker::PhantomData;
use quic::aead::{KeyPair, MAX_UDP_PAYLOAD};
use quic::api::conn::ConnApi;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::h3_server_api::*;
use h3::api::H3Api;
use tls::api::TlsApi;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use tls::api::mem_tls;
#[cfg(verus_keep_ghost)]
use crate::compose::lemma_qs_mem_parts;

pub mod accept;
pub mod api_impl;
pub mod apply;
pub mod cost;
pub mod events;
pub mod feed;
pub mod inv;
pub mod keychg;
pub mod keys;
pub mod ops;
/// N7 (COORD-R3).
pub mod paths;
pub mod pipe;
pub mod pump;
pub mod receive;
pub mod settle;
pub mod steps;
pub mod tls_step;

use inv::*;

verus! {

/// The memory the glue holds of its own: the stash's datagram (at most `MAX_UDP_PAYLOAD` bytes) and the key slots.
pub open spec fn qsg_own_mem() -> nat {
    0x1_0000
}

pub struct QuicServerG<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> {
    pub s: S,
    pub tls: T,
    pub keys: [Option<KeyPair>; 3],
    /// TLS's receive level: Initial; Handshake at `Secrets { Handshake }`; OneRtt at `Complete`.
    pub level: Level,
    /// `crypto_end(Initial)` when `level` left Initial.
    pub init_end: u64,
    /// The Initial and Handshake CRYPTO bytes handed to TLS so far.
    pub fed_i: u64,
    pub fed_h: u64,
    /// The connection when `level` left Initial.
    pub init_rx: Ghost<SpecConn>,
    /// D13: the datagram `receive` left CRYPTO backlog after while the handshake was incomplete, and its path.
    pub stash: Option<(CapVec<u8>, PathId)>,
    pub log: Ghost<Seq<TlsCall>>,
    pub _p: PhantomData<(C, H, &'a ())>,
}

pub open spec fn stash_view(s: Option<(CapVec<u8>, PathId)>) -> Option<(Seq<u8>, PathId)> {
    match s {
        Some((v, p)) => Some((v@, p)),
        None => None,
    }
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3ServerApi> QuicServerG<'a, C, T, H, S> {
    pub open spec fn view(&self) -> SpecQuicServer {
        SpecQuicServer {
            h3s: self.s.view(),
            tls: self.tls.view(),
            keys: self.keys.deep_view(),
            level: self.level,
            init_end: self.init_end,
            fed_i: self.fed_i,
            fed_h: self.fed_h,
            init_rx: self.init_rx@,
            stash: stash_view(self.stash),
            log: self.log@,
        }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.s.wf()
        &&& self.tls.wf()
        &&& self.stash matches Some((v, _)) ==> v.wf()
        &&& qsg_inv(self.view())
    }

    pub open spec fn mem_len(&self) -> nat {
        self.s.mem_len() + self.tls.mem_len() + qsg_own_mem()
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            qs_inv(self.view()),
            self.mem_len() <= mem_qs(),
            qs_events(self.view()) <= qs_events_cap(),
            self.view().v_conn_spec().v_updates_spec().len() <= quic::conn::CID_UPDATES_CAP as nat,
            quic::api::conn::conn_inv(self.view().v_conn_spec()),
    {
        self.s.lemma_wf();
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(self.s.view().conn);
        let ev = self.s.view().conn.v_events_spec();
        quic::streams::lemma_events_load_eq(quic::recv_stream::event_views(ev));
        assert(quic::recv_stream::event_views(ev).len() == ev.len());
        self.tls.lemma_wf();
        lemma_qs_mem_parts();
    }
}

} // verus!
