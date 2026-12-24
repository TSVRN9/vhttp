//! The glue's shared vocabulary (CUTOVER: moved here from the deleted `quictls::server`): the shell's randomness per
//! call, the TLS call log, the feed cap and the level maps.
use byteq::wipe::*;
use vstd::prelude::*;

#[allow(unused_imports)]
use quic::conn::RAND_LEN;
#[allow(unused_imports)]
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use tls::codes::TlsRand;
use tls::flight::{Level, SpecTlsEvent};

verus! {

/// Fresh randomness for one `accept` or `receive`, filled by the shell: `conn` for the pipeline,
/// `refeed` for `refeed_one_rtt`, `complete` for `on_handshake_complete`, `tls` for `on_crypto`
/// (the ECDHE scalar and the PSS salt, so no derived `Debug`). No array goes to two `Connection`
/// calls, except in `accept`: `conn` goes through `accept_datagram` to both `Connection::accept`
/// and `Connection::on_datagram`, which draw disjoint parts of it (`accept` uses `[0..24]`; on the
/// accepting datagram `on_datagram` draws neither the PATH_CHALLENGE part nor the spin bit).
pub struct Rand {
    pub conn: [u8; RAND_LEN],
    pub refeed: [u8; RAND_LEN],
    pub complete: [u8; RAND_LEN],
    pub tls: TlsRand,
}

/// Each call's randomness (the ECDHE scalar and the PSS salt among it) is zeroed when the call is done (tr-43).
impl Drop for Rand {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        wipe129(&mut self.conn);
        wipe129(&mut self.refeed);
        wipe129(&mut self.complete);
        wipe32(&mut self.tls.hello);
        wipe32(&mut self.tls.scalar);
        wipe32(&mut self.tls.salt);
        assert(self.conn@ == zeroed(129) && self.refeed@ == zeroed(129) && self.complete@ == zeroed(129));
        assert(self.tls@ =~= zeroed(96));
    }
}

/// The glue's TLS calls, logged (ghost).
pub enum TlsCall {
    /// `on_crypto` was given the bytes `data` of `level` and the draw `rand` while TLS received at `current`, and answered
    /// `out`, or refused them.
    Fed { level: Level, current: Level, data: Seq<u8>, rand: Seq<u8>, out: Option<Seq<SpecTlsEvent>> },
    /// Keys above `lower` were installed with `unread` bytes left at `lower`.
    KeyChange { lower: Level, unread: nat },
    /// TLS's traffic secrets of `level`: its packet keys were installed from them.
    Installed { level: Level, client: Seq<u8>, server: Seq<u8> },
    /// The connection began: the client's Destination Connection ID, which its Initial keys come from.
    Born { odcid: Seq<u8> },
    /// The packet `p` at `off` of the datagram `d` was opened with key generation `gen` and processed; `d` was taken up when
    /// the log had `seen` entries.
    Got { d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain },
    /// That packet, `p` its header and number, closed the connection with `code`.
    Bad { d: Seq<u8>, off: nat, gen: nat, seen: nat, code: u64, p: SpecPlain },
    /// TLS's new bytes went to `level`'s CRYPTO stream.
    Sent { level: Level },
}

/// The most CRYPTO bytes one `feed` hands TLS: at least a UDP payload, so a datagram's own bytes always fit.
pub const MAX_FEED: usize = 0x1_0000;

pub open spec fn level_rank(l: Level) -> nat {
    match l {
        Level::Initial => 0,
        Level::Handshake => 1,
        Level::OneRtt => 2,
    }
}

/// The packet space of TLS level `l`.
pub open spec fn level_kind(l: Level) -> PacketKind {
    match l {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

/// The most `Connection::rx_measure` reaches (`Connection::lemma_rx_measure`): the STREAM backlog and the send side's
/// nodes, live and in teardown slots.
pub open spec fn rx_bound() -> nat {
    quic::conn::rx_cap()
}

} // verus!
