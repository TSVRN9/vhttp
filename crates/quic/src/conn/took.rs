//! RFC 9000 §12.2, §12.3, §19.6: which packets of a datagram the connection processed. `dgram_in`: each one's space had keys,
//! its number was new to the space, its Destination Connection ID is one of ours; and while the connection stays open, the
//! CRYPTO bytes held are those held before and the processed packets' frames', the first byte to arrive at an offset kept.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::datagram::SpecPlain;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::reassembly::rfc_received;
#[cfg(verus_keep_ghost)]
use super::rfcq::packet_refused;

verus! {

broadcast use crate::api_spec::conn_paths::lemma_homes_refl;

/// The CRYPTO frames among `fs`: offset and data.
pub open spec fn crypto_chunks(fs: Seq<SpecFrame>) -> Seq<(nat, Seq<u8>)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        match fs.last() {
            SpecFrame::Crypto { offset, data } => crypto_chunks(fs.drop_last()).push((offset as nat, data)),
            _ => crypto_chunks(fs.drop_last()),
        }
    }
}

/// The CRYPTO frames of the packets of kind `k` that `took` marks.
pub open spec fn taken_crypto(ps: Seq<SpecPlain>, took: Seq<bool>, k: PacketKind) -> Seq<(nat, Seq<u8>)>
    decreases took.len(),
{
    if took.len() == 0 {
        Seq::empty()
    } else {
        let n = took.len() - 1;
        let r = taken_crypto(ps, took.drop_last(), k);
        if took[n] && ps[n].kind == k { r + crypto_chunks(ps[n].frames) } else { r }
    }
}

/// `took` marks a Handshake packet: the first one processed ends the Initial space (RFC 9001 §4.9.1).
pub open spec fn took_hs(ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake
}

/// `n` carries the bytes `o` and then `cs` do.
pub open spec fn carries_also(o: Seq<(nat, Seq<u8>)>, n: Seq<(nat, Seq<u8>)>, cs: Seq<(nat, Seq<u8>)>) -> bool {
    rfc_received(n) == rfc_received(o + cs)
}

pub proof fn lemma_received_cat(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>, c: Seq<(nat, Seq<u8>)>)
    requires
        rfc_received(a) == rfc_received(b),
    ensures
        rfc_received(a + c) == rfc_received(b + c),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(a + c =~= a && b + c =~= b);
    } else {
        lemma_received_cat(a, b, c.drop_last());
        assert((a + c).drop_last() =~= a + c.drop_last());
        assert((b + c).drop_last() =~= b + c.drop_last());
        assert((a + c).last() == c.last() && (b + c).last() == c.last());
    }
}

pub proof fn lemma_also_nil(o: Seq<(nat, Seq<u8>)>)
    ensures
        carries_also(o, o, Seq::empty()),
{
    assert(o + Seq::<(nat, Seq<u8>)>::empty() =~= o);
}

pub proof fn lemma_also_cat(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>, c: Seq<(nat, Seq<u8>)>, x: Seq<(nat, Seq<u8>)>,
    y: Seq<(nat, Seq<u8>)>)
    requires
        carries_also(a, b, x),
        carries_also(b, c, y),
    ensures
        carries_also(a, c, x + y),
{
    lemma_received_cat(b, a + x, y);
    assert(a + x + y =~= a + (x + y));
}

/// A frame whose bytes all arrived before adds none.
pub proof fn lemma_also_known(o: Seq<(nat, Seq<u8>)>, e: (nat, Seq<u8>))
    requires
        forall|p: nat| e.0 <= p < e.0 + e.1.len() ==> #[trigger] rfc_received(o).contains_key(p),
    ensures
        carries_also(o, o, seq![e]),
{
    let l = o + seq![e];
    assert(l.drop_last() =~= o);
    assert(l.last() == e);
    assert(rfc_received(l) =~= rfc_received(o));
}

pub proof fn lemma_crypto_of_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        crypto_chunks(a + b) == crypto_chunks(a) + crypto_chunks(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(crypto_chunks(a) + crypto_chunks(b) =~= crypto_chunks(a));
    } else {
        lemma_crypto_of_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(crypto_chunks(a + b) =~= crypto_chunks(a) + crypto_chunks(b));
    }
}

pub proof fn lemma_crypto_of_one(f: SpecFrame)
    ensures
        crypto_chunks(seq![f]) == match f {
            SpecFrame::Crypto { offset, data } => seq![(offset as nat, data)],
            _ => Seq::empty(),
        },
{
    assert(seq![f].drop_last() =~= Seq::<SpecFrame>::empty());
    assert(crypto_chunks(Seq::<SpecFrame>::empty()) =~= Seq::empty());
    assert(crypto_chunks(seq![f]) =~= match f {
        SpecFrame::Crypto { offset, data } => seq![(offset as nat, data)],
        _ => Seq::empty(),
    });
}

pub proof fn lemma_taken_crypto_none(ps: Seq<SpecPlain>, took: Seq<bool>, k: PacketKind)
    requires
        forall|i: int| 0 <= i < took.len() ==> !#[trigger] took[i],
    ensures
        taken_crypto(ps, took, k) == Seq::<(nat, Seq<u8>)>::empty(),
    decreases took.len(),
{
    if took.len() > 0 {
        assert forall|i: int| 0 <= i < took.drop_last().len() implies !#[trigger] took.drop_last()[i] by {
            assert(!took[i]);
        }
        lemma_taken_crypto_none(ps, took.drop_last(), k);
    }
}

impl Connection {
    /// The CRYPTO bytes held are `o`'s and, at level `k`, those of the frames `fs`.
    #[verifier::opaque]
    pub(super) open(super) spec fn got(&self, o: Connection, k: PacketKind, fs: Seq<SpecFrame>) -> bool {
        forall|j: PacketKind| carries_also(o.crypto_frames(j), #[trigger] self.crypto_frames(j), if j == k {
            crypto_chunks(fs)
        } else {
            Seq::empty()
        })
    }

    /// `p` may be processed in state `o`: its space has keys and has not seen its number, and it names this connection.
    pub(super) open(super) spec fn admits(o: Connection, p: SpecPlain) -> bool {
        &&& o.live(p.kind)
        &&& !o.recv(p.kind).received_pns().contains(p.pn)
        &&& p.dcid == o.odcid_spec() || o.issued_g@.contains(p.dcid)
    }

    /// The error `e` handed over with the datagram, code and header, of a packet that authenticated and could have been
    /// processed after those of `took`: its space had keys, its number was new, it named this connection.
    pub open(super) spec fn refused_new(&self, o: Connection, ps: Seq<SpecPlain>, took: Seq<bool>, h: SpecPlain) -> bool {
        &&& o.live(h.kind)
        &&& !o.recv(h.kind).received_pns().contains(h.pn)
        &&& h.dcid == o.odcid_spec() || self.issued_g@.contains(h.dcid)
        &&& forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> !(ps[i].kind == h.kind && ps[i].pn == h.pn)
        // and the packets of `took`, those of its own datagram, had not taken the Initial keys (RFC 9001 §4.9.1)
        &&& h.kind is Initial ==> self.live(h.kind)
    }

    /// Why the datagram closed the connection with `c`: a processed packet's frames, or the error handed over.
    pub open(super) spec fn closed_for(&self, o: Connection, ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>, c: u64) -> bool {
        ||| exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && packet_refused(o.out_log(), ps[i], c)
        ||| e matches Some((x, h)) && x == c && self.refused_new(o, ps, took, h)
    }

    /// `dgram_in`'s step for one packet: processed (`t`), or dropped.
    #[verifier::opaque]
    pub(super) open(super) spec fn packet_in(o: Connection, c: Connection, p: SpecPlain, t: bool) -> bool {
        &&& t ==> Connection::admits(o, p)
        &&& c.phase_spec() is Open ==> c.got(o, p.kind, if t { p.frames } else { Seq::empty() })
        &&& c.phase_spec() is Closing ==> t && (c.close_spec() matches Some((app, x, _)) && !app && packet_refused(o.out_log(), p, x))
        &&& c.records_only(o, t, p.kind, p.pn)
        &&& c.live(PacketKind::Initial) == (o.live(PacketKind::Initial) && !(t && p.kind is Handshake))
    }

    /// The packet numbers recorded are those of `o`, and since then at most `pn` of space `k`, and that only if `t`.
    /// And the client's first connection ID is the same.
    #[verifier::opaque]
    pub(super) open(super) spec fn records_only(&self, o: Connection, t: bool, k: PacketKind, pn: u64) -> bool {
        &&& self.odcid_spec() == o.odcid_spec() && self.client_scid_spec() == o.client_scid_spec()
        &&& forall|j: PacketKind, q: u64| #[trigger] self.recv(j).received_pns().contains(q) ==> o.recv(j).received_pns().contains(q) || t && j == k
            && q == pn
        &&& forall|j: PacketKind, q: u64| o.recv(j).received_pns().contains(q) ==> #[trigger] self.recv(j).received_pns().contains(q)
    }

    /// `records_only` from a state with the records of `a`, to one with those of `c`.
    pub(super) proof fn lemma_records_from(a: Connection, b: Connection, c: Connection, d: Connection, t: bool, k: PacketKind, pn: u64)
        requires
            c.records_only(b, t, k, pn),
            forall|j: PacketKind| #[trigger] b.recv(j).received_pns() == a.recv(j).received_pns(),
            b.odcid_spec() == a.odcid_spec() && b.client_scid_spec() == a.client_scid_spec(),
            forall|j: PacketKind| #[trigger] d.recv(j) == c.recv(j),
            d.odcid_spec() == c.odcid_spec() && d.client_scid_spec() == c.client_scid_spec(),
        ensures
            d.records_only(a, t, k, pn),
    {
        reveal(Connection::records_only);
        assert forall|j: PacketKind, q: u64| #[trigger] d.recv(j).received_pns().contains(q) implies a.recv(j).received_pns().contains(q) || t && j == k
            && q == pn by {
            assert(c.recv(j).received_pns().contains(q));
            assert(b.recv(j).received_pns() == a.recv(j).received_pns());
        }
        assert forall|j: PacketKind, q: u64| a.recv(j).received_pns().contains(q) implies #[trigger] d.recv(j).received_pns().contains(q) by {
            assert(b.recv(j).received_pns() == a.recv(j).received_pns());
            assert(c.recv(j).received_pns().contains(q));
        }
    }

    /// Of the datagram's packets `ps`, `took` marks those processed: each in a space with keys, with a number new to it, to a
    /// connection ID of ours. While the connection is open, their CRYPTO bytes are held. If the datagram closed it, one of
    /// them or the error `e` handed over is why. However it ended, no other packet number was recorded, and none if it was not
    /// open.
    #[verifier::opaque]
    pub open(super) spec fn dgram_in(&self, o: Connection, ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>) -> bool {
        &&& o.phase_spec() is Open && self.phase_spec() is Closing ==> (self.close_spec() matches Some((app, c, _)) && !app
            && self.closed_for(o, ps, took, e, c))
        &&& forall|i: int| 0 <= i < took.len() && #[trigger] took[i] ==> o.live(ps[i].kind) && !o.recv(ps[i].kind).received_pns().contains(
            ps[i].pn,
        ) && (ps[i].dcid == o.odcid_spec() || self.issued_g@.contains(ps[i].dcid))
        &&& forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] ==> !(ps[i].kind == ps[j].kind
            && ps[i].pn == ps[j].pn)
        &&& self.phase_spec() is Open ==> forall|k: PacketKind| carries_also(
            o.crypto_frames(k),
            #[trigger] self.crypto_frames(k),
            taken_crypto(ps, took, k),
        )
        &&& self.odcid_spec() == o.odcid_spec() && self.client_scid_spec() == o.client_scid_spec()
        &&& forall|k: PacketKind, pn: u64| #[trigger] self.recv(k).received_pns().contains(pn) ==> o.recv(k).received_pns().contains(pn)
            || o.phase_spec() is Open && took_pn(ps, took, k, pn)
        // The Initial space ends with the first Handshake packet processed, whatever became of the connection, and with nothing else.
        &&& self.live(PacketKind::Initial) == (o.live(PacketKind::Initial) && !took_hs(ps, took))
        // One Handshake packet processed is recorded, or the one that closed the connection validated the handshake's path.
        &&& took_hs(ps, took) && self.phase_spec() is Open ==> self.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty()
        &&& took_hs(ps, took) && self.phase_spec() is Closing ==> self.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty()
            || self.paths.state_spec(self.hs_path) is Validated
        // one recorded stays so, and of the packets processed only the last may be missing: the one that ended the connection
        &&& forall|k: PacketKind, pn: u64| o.recv(k).received_pns().contains(pn) ==> #[trigger] self.recv(k).received_pns().contains(pn)
        &&& forall|i: int, j: int| 0 <= i < j < took.len() && #[trigger] took[i] && #[trigger] took[j] ==> self.recv(ps[i].kind).received_pns().contains(ps[i].pn)
    }

    pub(super) proof fn lemma_got_same(a: Connection, b: Connection, k: PacketKind, fs: Seq<SpecFrame>)
        requires
            b.frames_same(a),
            crypto_chunks(fs).len() == 0,
        ensures
            b.got(a, k, fs),
    {
        reveal(Connection::got);
        assert(crypto_chunks(fs) =~= Seq::empty());
        assert forall|j: PacketKind| carries_also(a.crypto_frames(j), #[trigger] b.crypto_frames(j), Seq::empty()) by {
            assert(b.crypto_frames(j) == a.crypto_frames(j));
            lemma_also_nil(a.crypto_frames(j));
        }
    }

    pub(super) proof fn lemma_got_cat(a: Connection, b: Connection, c: Connection, k: PacketKind, x: Seq<SpecFrame>, y: Seq<SpecFrame>)
        requires
            b.got(a, k, x),
            c.got(b, k, y),
        ensures
            c.got(a, k, x + y),
    {
        reveal(Connection::got);
        lemma_crypto_of_cat(x, y);
        let e = Seq::<(nat, Seq<u8>)>::empty();
        assert(e + e =~= e);
        assert forall|j: PacketKind| carries_also(a.crypto_frames(j), #[trigger] c.crypto_frames(j), if j == k {
            crypto_chunks(x + y)
        } else {
            Seq::empty()
        }) by {
            let (u, v) = if j == k { (crypto_chunks(x), crypto_chunks(y)) } else { (e, e) };
            assert(carries_also(a.crypto_frames(j), b.crypto_frames(j), u));
            lemma_also_cat(a.crypto_frames(j), b.crypto_frames(j), c.crypto_frames(j), u, v);
        }
    }

    /// The packet's space live at `b` was live at `a`, and so on: `packet_in` from an earlier state that differs in no field it
    /// reads, or a later one.
    pub(super) proof fn lemma_in_pre(a: Connection, b: Connection, c: Connection, p: SpecPlain, t: bool)
        requires
            t ==> Connection::admits(a, p),
            b.frames_same(a),
            c.records_only(a, t, p.kind, p.pn),
            c.phase_spec() is Open ==> c.got(b, p.kind, if t { p.frames } else { Seq::empty() }),
            c.phase_spec() is Closing ==> t && (c.close_spec() matches Some((app, x, _)) && !app && packet_refused(a.out_log(), p, x)),
            c.live(PacketKind::Initial) == (a.live(PacketKind::Initial) && !(t && p.kind is Handshake)),
        ensures
            Connection::packet_in(a, c, p, t),
    {
        reveal(Connection::packet_in);
        if c.phase_spec() is Open {
            let fs = if t { p.frames } else { Seq::<SpecFrame>::empty() };
            let e = Seq::<SpecFrame>::empty();
            Connection::lemma_got_same(a, b, p.kind, e);
            Connection::lemma_got_cat(a, b, c, p.kind, e, fs);
            assert(e + fs =~= fs);
        }
    }

    pub(super) proof fn lemma_in_nil(o: Connection, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        ensures
            o.dgram_in(o, ps, Seq::empty(), e),
    {
        reveal(Connection::dgram_in);
        assert forall|k: PacketKind| carries_also(o.crypto_frames(k), #[trigger] o.crypto_frames(k), taken_crypto(ps, Seq::empty(), k)) by {
            lemma_also_nil(o.crypto_frames(k));
        }
    }

    /// What the first `n` packets of the datagram did, `self` still going: `took` marks those processed, exactly those the gate
    /// passed (`marks_run`).
    #[verifier::opaque]
    pub(super) open(super) spec fn took_n(&self, o: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, n: nat) -> bool {
        exists|took: Seq<bool>| #[trigger] self.took_by(o, path, ps, e, took) && took.len() == n
            && marks_run(o.view_spec(), path, len, first, ps.take(n as int), took, self.view_spec())
    }

    /// The same for the whole datagram, up to the packet that stopped it (`conn_marked`).
    #[verifier::opaque]
    pub(super) open(super) spec fn took_all(&self, o: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> bool {
        exists|took: Seq<bool>| #[trigger] self.took_by(o, path, ps, e, took) && conn_marked(o.view_spec(), self.view_spec(), path, len, ps, e, took)
    }

    /// RFC 9002 A.7: loss recovery took the packets' frames in order, up to the one that ended the connection.
    pub(super) open(super) spec fn cut_took(&self, o: Connection, ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
        crate::api_spec::ld_frames::kinds_upto(o.ld_run(), self.ld_run(), ps, took, self.now, self.peer_ack_tp_spec())
    }

    /// The same of one packet `p`, processed (`t`) or not.
    pub(super) open(super) spec fn cut_one(o: Connection, c: Connection, p: SpecPlain, t: bool) -> bool {
        &&& c.now == o.now
        &&& c.peer_tp == o.peer_tp
        &&& crate::api_spec::ld_frames::ld_upto(o.ld_run(), c.ld_run(), if t { crate::api_spec::ld_frames::of_kind(p.kind, p.frames) } else { Seq::empty() }, c.now, c.peer_ack_tp_spec())
    }

    pub(super) proof fn lemma_cut_nil(o: Connection, p: SpecPlain)
        ensures
            Connection::cut_one(o, o, p, false),
    {
        crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
        crate::api_spec::ld_frames::lemma_upto_none(o.ld_run(), o.ld_run(), Seq::empty(), o.now, o.peer_ack_tp_spec());
    }

    /// Packet `took.len()`, after those that left the connection open.
    proof fn lemma_cut_push(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
        requires
            took.len() < ps.len(),
            b.dgram_took(o, path, ps, took),
            Connection::cut_one(b, c, ps[took.len() as int], t),
        ensures
            c.cut_took(o, ps, took.push(t)),
    {
        reveal(Connection::dgram_took);
        crate::api_spec::ld_frames::lemma_kinds_next(o.ld_run(), b.ld_run(), c.ld_run(), ps, took, t, c.now, c.peer_ack_tp_spec());
    }

    /// Steps of no frame after the packets.
    proof fn lemma_cut_idle(o: Connection, b: Connection, c: Connection, ps: Seq<SpecPlain>, took: Seq<bool>)
        requires
            b.cut_took(o, ps, took),
            crate::api_spec::ld_frames::ld_idle(b.ld_run(), c.ld_run()),
            c.now == b.now,
            c.peer_tp == b.peer_tp,
        ensures
            c.cut_took(o, ps, took),
    {
        crate::api_spec::ld_frames::lemma_kinds_idle(o.ld_run(), b.ld_run(), c.ld_run(), ps, took, c.now, c.peer_ack_tp_spec());
    }

    /// A datagram of no 1-RTT packet carries no PATH_RESPONSE, so it leaves no path newly waiting for its second validation
    /// (RFC 9000 §12.4, Table 3).
    pub(super) proof fn lemma_probed_long(o: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, q: PathId)
        requires
            o.wf(),
            c.wf(),
            c.took_all(o, path, len, ps, e),
            !crate::conn::rx_rec::has_short(ps),
            forall|i: int| 0 <= i < ps.len() ==> crate::datagram::plain_wf(#[trigger] ps[i]),
            o.paths.has(q),
            c.paths.has(q),
            !crate::api_spec::conn_paths::path_unprobed(o.paths, q),
        ensures
            !crate::api_spec::conn_paths::path_unprobed(c.paths, q),
    {
        reveal(Connection::took_all);
        assert(o.paths.wf() && c.paths.wf()) by { reveal(parts::wf_parts); }
        o.paths.lemma_wf();
        c.paths.lemma_wf();
        let took = choose|took: Seq<bool>| #[trigger] c.took_by(o, path, ps, e, took) && conn_marked(o.view_spec(), c.view_spec(), path, len, ps, e, took);
        let src = crate::api_spec::path_by::taken_set(ps, took);
        reveal(crate::api_spec::path_by::paths_by);
        reveal(crate::conn::frame_stop::conn_marked);
        let (t, u) = (crate::api_spec::path_heard::tr(o.paths, q), crate::api_spec::path_heard::tr(c.paths, q));
        assert(crate::api_spec::path_heard::tr_grew(t, u));
        assert forall|n: int| t.len() <= n < u.len() implies !((#[trigger] u[n]) is Answered) by {
            assert(crate::api_spec::path_by::ev_by(u[n], q, path, src));
            if let crate::amp::AmpEv::Answered(x) = u[n] {
                let p = choose|p: SpecPlain| #[trigger] src.contains(p) && p.frames.contains(SpecFrame::PathResponse(x@));
                assert(took.len() == ps.len());
                assert(src.contains(p) && p.frames.contains(SpecFrame::PathResponse(x@)));
                assert(exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p);
                let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
                assert(0 <= i < ps.len() && ps[i] == p);
                assert(crate::datagram::plain_wf(ps[i]));
                assert(!(ps[i].kind is OneRtt));
                let j = choose|j: int| 0 <= j < p.frames.len() && p.frames[j] == SpecFrame::PathResponse(x@);
                assert(crate::datagram::plain_wf(p));
                assert(crate::payload::frame_permitted(crate::frame::spec_frame_type(p.frames[j]), p.kind));
            }
        }
        crate::api_spec::conn_paths::lemma_probed_on(o.paths, c.paths, q);
    }

    /// `dgram_in` and, while open, `dgram_took`.
    pub(super) open(super) spec fn took_by(&self, o: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
        self.dgram_in(o, ps, took, e) && crate::api_spec::ld_from::ld_from(o.ld_run(), self.ld_run(), crate::api_spec::ld_from::took_set(ps, took)) && self.cut_took(o, ps, took) && crate::api_spec::path_by::paths_by(o.paths, self.paths, path, crate::api_spec::path_by::taken_set(ps, took)) && crate::api_spec::path_by::path_held(o.paths, self.paths, path, took.contains(true)) && crate::api_spec::chals_by::chals_by(o.paths, self.paths, path, ps, took) && (self.phase_spec() is Open ==> self.dgram_took(o, path, ps, took))
    }

    /// One packet: processed exactly if the gate passed it and its path is held or was added.
    #[verifier::opaque]
    pub(super) open(super) spec fn took_mid(&self, o: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain) -> bool {
        exists|t: bool| #[trigger] Connection::packet_in(o, *self, p, t) && crate::api_spec::ld_from::ld_from(o.ld_run(), self.ld_run(), crate::api_spec::ld_from::took_if(p, t)) && Connection::cut_one(o, *self, p, t) && crate::api_spec::path_by::paths_by(o.paths, self.paths, path, crate::api_spec::path_by::one_if(p, t)) && crate::api_spec::path_by::path_held(o.paths, self.paths, path, t) && crate::api_spec::chals_by::chals_by(o.paths, self.paths, path, seq![p], seq![t]) && (self.phase_spec() is Open ==> Connection::packet_took(
            o,
            *self,
            path,
            p,
            t,
        )) && t == Connection::marks_one(o, *self, path, len, first, p)
    }

    /// RFC 9000 §8.1: where a Handshake packet processed left the connection: the packet is recorded, or, if it closed the
    /// connection, the handshake's path is validated.
    pub(super) open(super) spec fn hs_ok(c: Connection) -> bool {
        &&& c.phase_spec() is Open ==> c.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty()
        &&& c.phase_spec() is Closing ==> c.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty() || c.paths.state_spec(
            c.hs_path,
        ) is Validated
    }

    /// `took_mid`, and what a Handshake packet processed leaves.
    pub(super) open(super) spec fn took_one(&self, o: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain) -> bool {
        &&& self.took_mid(o, path, len, first, p)
        &&& p.kind is Handshake && Connection::marks_one(o, *self, path, len, first, p) ==> Connection::hs_ok(*self)
    }

    pub(super) open(super) spec fn marks_one(o: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain) -> bool {
        packet_taken(o.view_spec(), path, len, first, p) && (c.phase_spec() is Open ==> c.paths.has(path))
    }

    pub(super) proof fn lemma_one(o: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, t: bool)
        requires
            Connection::packet_in(o, c, p, t),
            crate::api_spec::ld_from::ld_from(o.ld_run(), c.ld_run(), crate::api_spec::ld_from::took_if(p, t)),
            Connection::cut_one(o, c, p, t),
            crate::api_spec::path_by::paths_by(o.paths, c.paths, o.hs_path, crate::api_spec::path_by::one_if(p, t)),
            crate::api_spec::path_by::path_held(o.paths, c.paths, path, t),
            crate::api_spec::chals_by::chals_by(o.paths, c.paths, path, seq![p], seq![t]),
            c.phase_spec() is Open ==> Connection::packet_took(o, c, path, p, t),
            t == Connection::marks_one(o, c, path, len, first, p),
        ensures
            c.took_mid(o, path, len, first, p),
    {
        reveal(Connection::took_mid);
        // A Handshake packet passes the gate on the handshake's path alone.
        if t && p.kind is Handshake {
            crate::api_spec::conn_vocab::unfold::lemma_unfold_v_gate_spec(o.view_spec(), path, len, p);
        }
        crate::api_spec::path_by::lemma_by_on(o.paths, c.paths, o.hs_path, path, crate::api_spec::path_by::one_if(p, t));
    }

    pub(super) proof fn lemma_one_nil(o: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain)
        requires
            o.wf(),
            o.phase_spec() is Open,
        ensures
            !Connection::marks_one(o, o, path, len, first, p) ==> o.took_one(o, path, len, first, p),
            o.paths.wf(),
            Connection::packet_took(o, o, path, p, false),
    {
        assert(o.paths.wf()) by { reveal(parts::wf_parts); }
        Connection::lemma_took_nil(o, path, Seq::empty());
        assert(Connection::packet_took(o, o, path, p, false));
        Connection::lemma_got_same(o, o, p.kind, Seq::empty());
        assert(o.records_only(o, false, p.kind, p.pn)) by { reveal(Connection::records_only); }
        Connection::lemma_in_pre(o, o, o, p, false);
        if !Connection::marks_one(o, o, path, len, first, p) {
            crate::api_spec::ld_from::lemma_from_refl(o.ld_run(), crate::api_spec::ld_from::took_if(p, false));
            crate::api_spec::path_by::lemma_by_self(o.paths, o.hs_path, crate::api_spec::path_by::one_if(p, false));
            crate::api_spec::chals_by::lemma_chals_self(o.paths, path, seq![p], seq![false]);
            Connection::lemma_cut_nil(o, p);
            Connection::lemma_one(o, o, path, len, first, p, false);
        }
    }

    pub(super) proof fn lemma_n_open(&self, o: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> (took: Seq<bool>)
        requires
            self.took_all(o, path, len, ps, e),
        ensures
            took.len() == ps.len(),
            self.dgram_in(o, ps, took, e),
            crate::api_spec::ld_from::ld_from(o.ld_run(), self.ld_run(), crate::api_spec::ld_from::took_set(ps, took)),
            self.cut_took(o, ps, took),
            crate::api_spec::path_by::paths_by(o.paths, self.paths, path, crate::api_spec::path_by::taken_set(ps, took)),
            crate::api_spec::path_by::path_held(o.paths, self.paths, path, took.contains(true)),
            crate::api_spec::chals_by::chals_by(o.paths, self.paths, path, ps, took),
            self.phase_spec() is Open ==> self.dgram_took(o, path, ps, took),
            conn_marked(o.view_spec(), self.view_spec(), path, len, ps, e, took),
    {
        reveal(Connection::took_all);
        reveal(conn_marked);
        choose|took: Seq<bool>| #[trigger] self.took_by(o, path, ps, e, took) && conn_marked(o.view_spec(), self.view_spec(), path, len, ps, e, took)
    }

    pub(super) proof fn lemma_n_arrive(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            c.took_all(b, path, len, ps, e),
            b.phase_spec() == o.phase_spec(),
            b.out_log() == o.out_log(),
            o.wf(),
            paths_idle(o.paths, b.paths),
            c.phase_spec() is Open ==> streams_took(o.streams, b.streams, Seq::empty()),
            b.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == o.paths.state_spec(q),
            forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == o.recv(k).received_pns(),
            crate::api_spec::path_by::paths_by(o.paths, b.paths, path, ISet::empty()),
            crate::api_spec::path_by::path_held(o.paths, b.paths, path, false),
            b.hs_path == o.hs_path,
            c.amp_grew(b),
            b.frames_same(o),
            b.rs == o.rs,
            b.idle == o.idle,
            b.live_i == o.live_i,
            b.live_h == o.live_h,
            b.complete == o.complete,
            b.odcid_spec() == o.odcid_spec() && b.client_scid_spec() == o.client_scid_spec(),
            b.rxq() == o.rxq(),
            b.pns_keyed(o),
            b.ids == o.ids,
            b.paths.has(path) == o.paths.has(path),
            gate_kept(o.view_spec(), b.view_spec(), path, len),
            gate_reads(o.view_spec(), b.view_spec(), path),
            no_room(b.view_spec(), path) == no_room(o.view_spec(), path),
        ensures
            c.took_all(o, path, len, ps, e),
    {
        let took = c.lemma_n_open(b, path, len, ps, e);
        Connection::lemma_in_arrive(o, b, c, ps, took, e);
        if c.phase_spec() is Open {
            assert(o.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_arrive(o, b, c, path, ps, took);
        }
        Connection::lemma_marked_counted(o, b, c, path, len, ps, e, took);
        let src = crate::api_spec::path_by::taken_set(ps, took);
        crate::api_spec::path_by::lemma_by_cat(o.paths, b.paths, c.paths, path, ISet::empty(), src, src);
        crate::api_spec::chals_by::lemma_chals_cat(o.paths, b.paths, c.paths, path, ps, took);
        reveal(Connection::took_all);
        assert(c.took_by(o, path, ps, e, took));
    }

    /// The validations a datagram starts, after its packets (`ask_moved`): none of the frames'.
    pub(super) proof fn lemma_n_calm(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            b.took_all(o, path, len, ps, e),
            b.wf(),
            b.phase_spec() is Open,
            c.lc == b.lc,
            c.streams == b.streams,
            Connection::rx_calm(b, c),
            c.frames_kept(b),
            c.issued_g@ == b.issued_g@,
            c.live_i == b.live_i,
            crate::api_spec::path_by::paths_by(b.paths, c.paths, path, ISet::empty()),
            crate::api_spec::path_by::path_held(b.paths, c.paths, path, false),
            forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == b.recv(k).received_pns(),
            c.odcid_spec() == b.odcid_spec() && c.client_scid_spec() == b.client_scid_spec(),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
            c.amp_grew(b),
            c.rxq() == b.rxq(),
            gate_kept(b.view_spec(), c.view_spec(), path, len),
            crate::api_spec::conn_paths::paths_stand(c.paths, b.paths),
            // Row mm-rec-paths: the validations add no path and take no step of recovery, and the clock stands.
            c.paths.ids() == b.paths.ids(),
            c.rs == b.rs,
            c.now == b.now,
            c.peer_tp == b.peer_tp,
            c.peer_cids == b.peer_cids && c.hs_path == b.hs_path,
        ensures
            c.took_all(o, path, len, ps, e),
    {
        let took = b.lemma_n_open(o, path, len, ps, e);
        assert(c.dgram_in(o, ps, took, e)) by {
            reveal(Connection::dgram_in);
            assert forall|k: PacketKind| carries_also(o.crypto_frames(k), #[trigger] c.crypto_frames(k), taken_crypto(ps, took, k)) by {
                assert(c.crypto_frames(k) == b.crypto_frames(k));
            }
        }
        assert(c.dgram_took(o, path, ps, took)) by {
            reveal(Connection::dgram_took);
            assert(b.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_quiet_took(b, c, path, SpecFrame::Ping);
            crate::api_spec::ld_frames::lemma_idle_refl(b.ld_run());
            assert(crate::api_spec::ld_resp::gap(b.ld_run(), c.ld_run(), b.paths, c.paths, o.hs_path, path));
            crate::api_spec::ld_resp::lemma_dgram_after(o.ld_run(), b.ld_run(), c.ld_run(), o.paths, b.paths, c.paths, o.hs_path, path, ps, took, c.now, c.peer_ack_tp_spec());
            let fs = taken_frames(ps, took);
            lemma_took_cat(o.paths, b.paths, c.paths, o.hs_path, path, fs, Seq::empty());
            assert(fs + Seq::<SpecFrame>::empty() =~= fs);
            assert forall|k: PacketKind| #[trigger] c.recv(k) == b.recv(k) by {}
        }
        Connection::lemma_marked_asked(o, b, c, path, len, ps, e, took);
        assert(c.cut_took(o, ps, took)) by {
            reveal(Connection::dgram_took);
            crate::api_spec::ld_frames::lemma_kinds_all(o.ld_run(), c.ld_run(), ps, took, c.now, c.peer_ack_tp_spec());
        }
        let src = crate::api_spec::path_by::taken_set(ps, took);
        crate::api_spec::path_by::lemma_by_cat(o.paths, b.paths, c.paths, path, src, ISet::empty(), src);
        crate::api_spec::chals_by::lemma_chals_cat(o.paths, b.paths, c.paths, path, ps, took);
        reveal(Connection::took_all);
        assert(c.took_by(o, path, ps, e, took));
    }

    pub(super) proof fn lemma_n_nil(o: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            o.wf(),
        ensures
            o.took_n(o, path, len, first, ps, e, 0),
            ps.len() == 0 ==> o.took_all(o, path, len, ps, e),
    {
        reveal(Connection::took_n);
        assert(o.paths.wf()) by { reveal(parts::wf_parts); }
        Connection::lemma_took_nil(o, path, ps);
        Connection::lemma_in_nil(o, ps, e);
        let took = Seq::<bool>::empty();
        assert(took.len() == 0);
        crate::api_spec::ld_from::lemma_from_refl(o.ld_run(), crate::api_spec::ld_from::took_set(ps, took));
        crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
        crate::api_spec::ld_frames::lemma_kinds_none(o.ld_run(), o.ld_run(), ps, took, o.now, o.peer_ack_tp_spec());
        crate::api_spec::path_by::lemma_by_self(o.paths, path, crate::api_spec::path_by::taken_set(ps, took));
        crate::api_spec::chals_by::lemma_chals_self(o.paths, path, ps, took);
        assert(o.took_by(o, path, ps, e, took));
        assert(marks_run(o.view_spec(), path, len, first, ps.take(0), took, o.view_spec())) by { reveal(marks_run); }
        if ps.len() == 0 {
            reveal(Connection::took_all);
            reveal(conn_marked);
            assert(conn_marked(o.view_spec(), o.view_spec(), path, len, ps, e, took));
        }
    }

    /// Packet `n`, after which the datagram goes on.
    pub(super) proof fn lemma_n_step(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, n: nat, g: nat,
        rand: Seq<u8>, r: Option<bool>)
        requires
            n < ps.len(),
            b.took_n(o, path, len, first, ps, None, n),
            o.phase_spec() is Open,
            b.out_log() == o.out_log(),
            c.took_one(b, path, len, first, ps[n as int]),
            Connection::one_judged(b, c, path, len, first, ps[n as int], r),
            r matches Some(kn) ==> c.phase_spec() is Open && c.paths.has(path) == kn,
            first == ps[0].dcid,
            c.wf(),
            c.hs_path == b.hs_path,
            c.out_log() == b.out_log(),
            b.phase_spec() is Open,
            b.crypto_kept_g(o, g),
            Connection::dgram_frame(o, b),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
            c.amp_grew(b),
            Connection::n9_from(b, c, rand),
        ensures
            r is Some ==> c.took_n(o, path, len, first, ps, None, n + 1),
            r is None ==> c.took_all(o, path, len, ps, None),
    {
        reveal(Connection::took_n);
        reveal(Connection::took_mid);
        let took = choose|took: Seq<bool>| #[trigger] b.took_by(o, path, ps, None, took) && took.len() == n
            && marks_run(o.view_spec(), path, len, first, ps.take(n as int), took, b.view_spec());
        let p = ps[n as int];
        let t = choose|t: bool| #[trigger] Connection::packet_in(b, c, p, t) && crate::api_spec::ld_from::ld_from(b.ld_run(), c.ld_run(), crate::api_spec::ld_from::took_if(p, t)) && Connection::cut_one(b, c, p, t) && crate::api_spec::path_by::paths_by(b.paths, c.paths, path, crate::api_spec::path_by::one_if(p, t)) && crate::api_spec::path_by::path_held(b.paths, c.paths, path, t) && crate::api_spec::chals_by::chals_by(b.paths, c.paths, path, seq![p], seq![t]) && (c.phase_spec() is Open
            ==> Connection::packet_took(b, c, path, p, t)) && t == Connection::marks_one(b, c, path, len, first, p);
        Connection::lemma_live_back(o, b, g);
        Connection::lemma_in_step(o, b, c, path, ps, took, None, t, rand_cids(rand));
        if c.phase_spec() is Open {
            assert(c.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_step(o, b, c, path, ps, took, t);
        }
        crate::api_spec::ld_from::lemma_from_push(o.ld_run(), b.ld_run(), c.ld_run(), ps, took, t);
        Connection::lemma_cut_push(o, b, c, path, ps, took, t);
        crate::api_spec::path_by::lemma_taken_push(ps, took, t);
        crate::api_spec::chals_by::lemma_chals_push(o.paths, b.paths, c.paths, path, ps, took, t);
        crate::api_spec::path_by::lemma_by_cat(o.paths, b.paths, c.paths, path, crate::api_spec::path_by::taken_set(ps, took), crate::api_spec::path_by::one_if(p, t), crate::api_spec::path_by::taken_set(ps, took.push(t)));
        assert(took.push(t).len() == n + 1);
        assert(took.push(t).contains(true) ==> took.contains(true) || t) by {
            if took.push(t).contains(true) {
                let i = took.push(t).index_of(true);
                assert(i < n ==> took[i]);
            }
        }
        assert(took.contains(true) || t ==> took.push(t).contains(true)) by {
            assert(took.push(t)[n as int] == t);
            if took.contains(true) {
                assert(took.push(t)[took.index_of(true)]);
            }
        }
        assert(c.took_by(o, path, ps, None, took.push(t)));
        if r is Some {
            Connection::lemma_mark_went(b, c, path, len, first, p, r->0);
            lemma_marks_next(o.view_spec(), path, len, first, ps, n as int, took, b.view_spec(), c.view_spec());
        } else {
            assert(c.phase_spec() is Closing ==> t && (c.close_spec() matches Some((_, x, _)) && packet_refused(o.out_log(), p, x))) by {
                reveal(Connection::packet_in);
            }
            Connection::lemma_n_stopped(o, b, c, path, len, ps, took, t);
        }
    }

    /// A packet that ran is marked as the gate says: a path the table has no room for stops the datagram.
    proof fn lemma_mark_went(b: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, kn: bool)
        requires
            Connection::one_judged(b, c, path, len, first, p, Some(kn)),
        ensures
            packet_runs(b.view_spec(), path, len, first, p, c.view_spec()),
            Connection::marks_one(b, c, path, len, first, p) == packet_taken(b.view_spec(), path, len, first, p),
    {
        reveal(Connection::one_judged);
        reveal(packet_runs);
        reveal(gate_moves);
        super::bridge::lemma_bridge_has_path();
    }

    /// Packet `took.len()` stopped the datagram: the packets after it are not taken.
    #[verifier::spinoff_prover]
    proof fn lemma_n_stopped(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
        requires
            took.len() < ps.len(),
            marks_run(o.view_spec(), path, len, ps[0].dcid, ps.take(took.len() as int), took, b.view_spec()),
            o.phase_spec() is Open,
            b.phase_spec() is Open,
            c.took_by(o, path, ps, None, took.push(t)),
            c.phase_spec() is Closing ==> t && (c.close_spec() matches Some((_, x, _)) && packet_refused(o.out_log(), ps[took.len() as int], x)),
            t == Connection::marks_one(b, c, path, len, ps[0].dcid, ps[took.len() as int]),
            Connection::one_judged(b, c, path, len, ps[0].dcid, ps[took.len() as int], None),
            c.wf(),
            c.hs_path == o.hs_path,
            c.amp_grew(o),
        ensures
            c.took_all(o, path, len, ps, None),
    {
        let n = took.len() as int;
        let tk = took.push(t);
        let more = Seq::new((ps.len() - n - 1) as nat, |i: int| false);
        Connection::lemma_in_pad(o, c, ps, tk, None, more);
        if c.phase_spec() is Open {
            assert(c.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_pad(o, c, path, ps, tk, more);
        }
        let w = tk + more;
        assert(w.take(n) =~= took);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_has_path();
        reveal(Connection::one_judged);
        let (v0, v, z, f) = (o.view_spec(), b.view_spec(), c.view_spec(), ps[0].dcid);
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        assert(t == !(z.v_phase_spec() is Open)) by { reveal(packet_stops); }
        assert(packets_from(v0, path, len, ps, n, v, z, None)) by {
            lemma_marks_run(v0, path, len, f, ps.take(n), took, v);
        }
        assert forall|i: int| n <= i < w.len() implies #[trigger] w[i] == (i == n && !(z.v_phase_spec() is Open)) by {
            if i > n {
                assert(!more[i - n - 1]);
            }
        }
        assert(marks_from(v0, path, len, ps, n, v, z, None, w));
        assert(err_new(v0, z, len, ps, n, None, w)) by {
            super::bridge::lemma_bridge_close_spec();
            super::bridge::lemma_bridge_out_log();
            assert(w[n] == t);
        }
        assert(conn_counted(v0, path, len, v0));
        assert(conn_firsts(v0, z, len, ps, None, w)) by {
            lemma_marks_first_fit(v0, path, len, f, ps.take(n), took, v);
            super::bridge::lemma_bridge_close_spec();
            super::bridge::lemma_bridge_out_log();
            if packet_taken(v, path, len, f, ps[n]) {
                lemma_gate_first(v, path, len, ps[n]);
            }
            assert(w[n] == t);
            assert forall|i: int| 0 <= i < w.len() && #[trigger] w[i] implies first_fits(v0, len, ps[i]) by {
                if i < n {
                    assert(took[i]);
                    assert(ps.take(n)[i] == ps[i]);
                }
            }
        }
        assert(conn_marked(v0, z, path, len, ps, None, w)) by { reveal(conn_marked); }
        crate::api_spec::ld_from::lemma_from_pad(o.ld_run(), c.ld_run(), ps, tk, more);
        crate::api_spec::ld_frames::lemma_kinds_more(o.ld_run(), c.ld_run(), ps, tk, more, c.now, c.peer_ack_tp_spec());
        crate::api_spec::path_by::lemma_taken_cat(ps, tk, more);
        crate::api_spec::chals_by::lemma_chals_pad(o.paths, c.paths, path, ps, tk, more);
        assert(w.contains(true) ==> tk.contains(true)) by {
            if w.contains(true) {
                let i = w.index_of(true);
                assert(i < tk.len() ==> tk[i]);
                assert(i >= tk.len() ==> !more[i - tk.len()]);
            }
        }
        assert(took.contains(true) || t ==> w.contains(true)) by {
            assert(w[took.len() as int] == t);
            if took.contains(true) {
                assert(w[took.index_of(true)]);
            }
        }
        crate::api_spec::path_by::lemma_by_self(c.paths, path, ISet::empty());
        crate::api_spec::path_by::lemma_by_cat(o.paths, c.paths, c.paths, path, crate::api_spec::path_by::taken_set(ps, tk), ISet::empty(), crate::api_spec::path_by::taken_set(ps, w));
        assert(c.took_by(o, path, ps, None, w));
        reveal(Connection::took_all);
    }

    /// A connection that is not open processes no packet.
    pub(super) proof fn lemma_n_none(o: Connection, c: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            !(o.phase_spec() is Open),
            !(c.phase_spec() is Open),
            c.rs == o.rs,
            c.live_i == o.live_i,
            c.paths == o.paths,
            forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == o.recv(k).received_pns(),
            c.odcid_spec() == o.odcid_spec() && c.client_scid_spec() == o.client_scid_spec(),
        ensures
            c.took_all(o, path, len, ps, e),
    {
        Connection::lemma_in_none(o, c, ps, e);
        let took = Seq::new(ps.len(), |i: int| false);
        super::bridge::lemma_bridge_phase_spec();
        assert(conn_marked(o.view_spec(), c.view_spec(), path, len, ps, e, took)) by { reveal(conn_marked); }
        crate::api_spec::ld_from::lemma_from_refl(o.ld_run(), crate::api_spec::ld_from::took_set(ps, took));
        crate::api_spec::ld_frames::lemma_idle_refl(o.ld_run());
        crate::api_spec::ld_frames::lemma_kinds_none(o.ld_run(), o.ld_run(), ps, took, c.now, c.peer_ack_tp_spec());
        crate::api_spec::path_by::lemma_by_self(o.paths, path, crate::api_spec::path_by::taken_set(ps, took));
        crate::api_spec::chals_by::lemma_chals_self(o.paths, path, ps, took);
        assert(c.took_by(o, path, ps, e, took));
        reveal(Connection::took_all);
    }

    /// The error handed over with the datagram, after its packets: nothing, or the connection closed for it. With none, `c`
    /// is `b`.
    pub(super) proof fn lemma_n_after(o: Connection, b: Connection, c: Connection, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>,
        e: Option<(u64, SpecPlain)>, g: nat)
        requires
            b.took_n(o, path, len, first, ps, None, ps.len()),
            ps.len() > 0 ==> first == ps[0].dcid,
            o.phase_spec() is Open,
            b.phase_spec() is Open,
            b.crypto_kept_g(o, g),
            Connection::dgram_frame(o, b),
            Connection::n9_kept(b, c),
            c.phase_spec() is Open ==> c == b,
            c.live_i == b.live_i,
            crate::api_spec::ld_from::ld_from(b.ld_run(), c.ld_run(), ISet::empty()),
            crate::api_spec::ld_frames::ld_idle(b.ld_run(), c.ld_run()),
            c.now == b.now,
            c.peer_tp == b.peer_tp,
            crate::api_spec::path_by::paths_by(b.paths, c.paths, path, ISet::empty()),
            crate::api_spec::path_by::path_held(b.paths, c.paths, path, false),
            forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == b.recv(k).received_pns(),
            c.odcid_spec() == b.odcid_spec() && c.client_scid_spec() == b.client_scid_spec(),
            !(c.phase_spec() is Open) ==> Connection::err_ended(b, c, path, len, first, e),
            c.phase_spec() is Closing ==> (e matches Some((_, h)) && Connection::admits(b, h)),
        ensures
            c.took_all(o, path, len, ps, e),
    {
        reveal(Connection::took_n);
        let took = choose|took: Seq<bool>| #[trigger] b.took_by(o, path, ps, None, took) && took.len() == ps.len()
            && marks_run(o.view_spec(), path, len, first, ps.take(ps.len() as int), took, b.view_spec());
        Connection::lemma_live_back(o, b, g);
        match e {
            Some((x, h)) => {
                if c.phase_spec() is Open {
                    assert(c.dgram_in(o, ps, took, e)) by { reveal(Connection::dgram_in); }
                } else {
                    Connection::lemma_in_after(o, b, c, path, ps, took, x, h);
                }
            },
            None => {},
        }
        let src = crate::api_spec::ld_from::took_set(ps, took);
        crate::api_spec::ld_from::lemma_from_cat(o.ld_run(), b.ld_run(), c.ld_run(), src, ISet::empty(), src);
        Connection::lemma_cut_idle(o, b, c, ps, took);
        let src = crate::api_spec::path_by::taken_set(ps, took);
        crate::api_spec::path_by::lemma_by_cat(o.paths, b.paths, c.paths, path, src, ISet::empty(), src);
        crate::api_spec::chals_by::lemma_chals_cat(o.paths, b.paths, c.paths, path, ps, took);
        assert(c.took_by(o, path, ps, e, took));
        assert(took.take(ps.len() as int) =~= took);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_pns_keyed();
        super::bridge::lemma_bridge_now_spec();
        let (v0, v, z) = (o.view_spec(), b.view_spec(), c.view_spec());
        lemma_marks_run(v0, path, len, first, ps.take(ps.len() as int), took, v);
        assert(ps.take(ps.len() as int) =~= ps);
        lemma_marks_first_fit(v0, path, len, first, ps, took, v);
        assert(z.v_phase_spec() is Closing ==> first_fits(v0, len, e->Some_0.1) && initial_first(ps, took, e->Some_0.1)) by {
            if z.v_phase_spec() is Closing {
                lemma_err_first(v0, path, len, first, ps, v, took, e->Some_0.1);
                lemma_gate_first(v, path, len, e->Some_0.1);
            }
        }
        assert(conn_firsts(v0, z, len, ps, e, took));
        assert(conn_marked(v0, z, path, len, ps, e, took)) by {
            reveal(conn_marked);
            if ps.len() > 0 {
                assert(packets_from(v0, path, len, ps, ps.len() as int, v, z, e));
                assert(marks_from(v0, path, len, ps, ps.len() as int, v, z, e, took));
                assert(err_new(v0, z, len, ps, ps.len() as int, e, took)) by {
                    super::bridge::lemma_bridge_refused_new();
                }
                assert(conn_counted(v0, path, len, v0));
            }
        }
        reveal(Connection::took_all);
    }

    /// A datagram a packet stopped: the error handed over with it was not looked at.
    pub(super) proof fn lemma_n_err(&self, o: Connection, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            self.took_all(o, path, len, ps, None),
        ensures
            self.took_all(o, path, len, ps, e),
    {
        let took = self.lemma_n_open(o, path, len, ps, None);
        assert(self.dgram_in(o, ps, took, e)) by { reveal(Connection::dgram_in); }
        assert(self.took_by(o, path, ps, e, took));
        let (v, z) = (o.view_spec(), self.view_spec());
        assert(conn_marked(v, z, path, len, ps, e, took)) by {
            reveal(conn_marked);
            if v.v_phase_spec() is Open && ps.len() > 0 {
                let (v0, n, m) = choose|v0: SpecConn, n: int, m: SpecConn| conn_counted(v, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, m, z, None, took)
                    && err_new(v, z, len, ps, n, None, took);
                assert(packets_from(v0, path, len, ps, n, m, z, e));
                assert(marks_from(v0, path, len, ps, n, m, z, e, took));
            }
        }
        reveal(Connection::took_all);
    }

    /// The CRYPTO frame (`offset`, `data`) at level `k`, taken: recorded, unless all its bytes were read before.
    pub(super) proof fn lemma_got_crypto(a: Connection, b: Connection, k: PacketKind, offset: u64, data: Seq<u8>)
        requires
            a.crx_spec(k).reads_got(),
            forall|j: PacketKind| j != k ==> #[trigger] b.crypto_frames(j) == a.crypto_frames(j),
            b.crypto_frames(k) == if offset + data.len() > a.crx_spec(k).base_spec() && data.len() > 0 {
                a.crypto_frames(k).push((offset as nat, data))
            } else {
                a.crypto_frames(k)
            },
        ensures
            b.got(a, k, seq![SpecFrame::Crypto { offset, data }]),
    {
        reveal(Connection::got);
        let e = (offset as nat, data);
        lemma_crypto_of_one(SpecFrame::Crypto { offset, data });
        let o = a.crypto_frames(k);
        if offset + data.len() > a.crx_spec(k).base_spec() && data.len() > 0 {
            assert(o.push(e) =~= o + seq![e]);
        } else {
            reveal(CryptoStream::reads_got);
            assert forall|p: nat| offset <= p < offset + data.len() implies #[trigger] rfc_received(o).contains_key(p) by {
                assert(a.crx_spec(k).received(p));
                a.crx_spec(k).lemma_received(p);
            }
            lemma_also_known(o, e);
        }
        assert forall|j: PacketKind| carries_also(a.crypto_frames(j), #[trigger] b.crypto_frames(j), if j == k {
            crypto_chunks(seq![SpecFrame::Crypto { offset, data }])
        } else {
            Seq::empty()
        }) by {
            lemma_also_nil(a.crypto_frames(j));
        }
    }

    /// No packet processed.
    pub(super) proof fn lemma_in_none(o: Connection, c: Connection, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            !(o.phase_spec() is Open && c.phase_spec() is Closing),
            c.phase_spec() is Open ==> c.frames_same(o),
            c.live_i == o.live_i,
            forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == o.recv(k).received_pns(),
            c.odcid_spec() == o.odcid_spec() && c.client_scid_spec() == o.client_scid_spec(),
        ensures
            c.dgram_in(o, ps, Seq::new(ps.len(), |i: int| false), e),
    {
        reveal(Connection::dgram_in);
        let took = Seq::new(ps.len(), |i: int| false);
        if c.phase_spec() is Open {
            assert forall|k: PacketKind| carries_also(o.crypto_frames(k), #[trigger] c.crypto_frames(k), taken_crypto(ps, took, k)) by {
                assert(c.crypto_frames(k) == o.crypto_frames(k));
                lemma_also_nil(o.crypto_frames(k));
                lemma_taken_crypto_none(ps, took, k);
            }
        }
    }

    /// What the gate lets through (RFC 9000 §5.2, §12.3).
    pub(super) proof fn lemma_gate_admits(o: Connection, path: PathId, len: usize, p: &PlainPacket)
        requires
            o.wf(),
            o.phase_spec() is Open,
            o.gate_spec(path, len, p),
        ensures
            Connection::admits(o, p@),
    {
        reveal(parts::wf_parts);
        o.recv(p.kind).lemma_wf();
        assert(o.recv(p.kind).whole());
        o.local_cids.lemma_wf();
        let (a, c, g) = (o.local_cids.active_spec(), p.dcid@, o.issued_g@);
        if local_has_cid(a, c) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).1@ == c;
            let s = a[i].0 as int;
            assert(o.local_cids.issued()[s] == c);
            assert(g[s] =~= c);
        }
    }

    /// No space's keys come back.
    pub(super) proof fn lemma_live_back(a: Connection, b: Connection, g: nat)
        requires
            b.crypto_kept_g(a, g),
            Connection::dgram_frame(a, b),
        ensures
            forall|k: PacketKind| #[trigger] b.live(k) ==> a.live(k),
            b.odcid_spec() == a.odcid_spec() && b.client_scid_spec() == a.client_scid_spec(),
    {
        reveal(Connection::dgram_frame);
    }

    pub(super) proof fn lemma_in_step(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>,
        e: Option<(u64, SpecPlain)>, t: bool, ks: Seq<Seq<u8>>)
        requires
            b.dgram_in(o, ps, took, e),
            b.out_log() == o.out_log(),
            b.dgram_took(o, path, ps, took),
            o.phase_spec() is Open,
            b.phase_spec() is Open,
            took.len() < ps.len(),
            Connection::packet_in(b, c, ps[took.len() as int], t),
            t && ps[took.len() as int].kind is Handshake ==> Connection::hs_ok(c),
            forall|k: PacketKind| #[trigger] b.live(k) ==> o.live(k),
            b.odcid_spec() == o.odcid_spec() && b.client_scid_spec() == o.client_scid_spec(),
            issued_from(b.issued_g@, c.issued_g@, ks),
        ensures
            c.dgram_in(o, ps, took.push(t), e),
    {
        reveal(Connection::dgram_in);
        reveal(Connection::dgram_took);
        reveal(Connection::packet_in);
        reveal(Connection::records_only);
        let n = took.len() as int;
        let took2 = took.push(t);
        let p = ps[n];
        assert(took2.drop_last() =~= took);
        lemma_issued_has(b.issued_g@, c.issued_g@, ks);
        assert forall|i: int| 0 <= i < took2.len() && #[trigger] took2[i] implies o.live(ps[i].kind) && !o.recv(ps[i].kind).received_pns().contains(
            ps[i].pn,
        ) && (ps[i].dcid == o.odcid_spec() || c.issued_g@.contains(ps[i].dcid)) by {
            if i < n {
                assert(took[i]);
            } else {
                assert(b.live(p.kind));
                assert(b.recv(p.kind).received_pns().contains(p.pn) <==> o.recv(p.kind).received_pns().contains(p.pn) || took_pn(ps, took, p.kind, p.pn));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < took2.len() && #[trigger] took2[i] && #[trigger] took2[j] implies !(ps[i].kind
            == ps[j].kind && ps[i].pn == ps[j].pn) by {
            assert(took[i]);
            if j < n {
                assert(took[j]);
            } else if ps[i].kind == p.kind && ps[i].pn == p.pn {
                assert(took_pn(ps, took, p.kind, p.pn));
                assert(b.recv(p.kind).received_pns().contains(p.pn));
            }
        }
        assert forall|k: PacketKind, q: u64| #[trigger] c.recv(k).received_pns().contains(q) implies o.recv(k).received_pns().contains(q)
            || took_pn(ps, took2, k, q) by {
            if b.recv(k).received_pns().contains(q) {
                if took_pn(ps, took, k, q) {
                    let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind == k && ps[i].pn == q;
                    assert(took2[i]);
                }
            } else {
                assert(took2[n]);
            }
        }
        assert(took_hs(ps, took2) == (took_hs(ps, took) || t && p.kind is Handshake)) by {
            if took_hs(ps, took) {
                let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i].kind is Handshake;
                assert(took2[i]);
            }
            if t && p.kind is Handshake {
                assert(took2[n]);
            }
            if took_hs(ps, took2) {
                let i = choose|i: int| 0 <= i < took2.len() && #[trigger] took2[i] && ps[i].kind is Handshake;
                assert(i < n ==> took[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < took2.len() && #[trigger] took2[i] && #[trigger] took2[j] implies c.recv(
            ps[i].kind,
        ).received_pns().contains(ps[i].pn) by {
            assert(took[i]);
            assert(took_pn(ps, took, ps[i].kind, ps[i].pn));
            assert(b.recv(ps[i].kind).received_pns().contains(ps[i].pn));
        }
        if c.phase_spec() is Closing {
            assert(took2[n] && packet_refused(o.out_log(), ps[n], (c.close_spec()->0).1));
        }
        // One taken before is recorded in `b`, and stays so; this one is as `hs_ok` says.
        if took_hs(ps, took) {
            let r = b.recv(PacketKind::Handshake).received_pns();
            assert(r != Set::<u64>::empty());
            assert(exists|q: u64| r.contains(q)) by {
                if forall|q: u64| !r.contains(q) {
                    assert(r =~= Set::<u64>::empty());
                }
            }
            let q = choose|q: u64| r.contains(q);
            assert(c.recv(PacketKind::Handshake).received_pns().contains(q));
        }
        if c.phase_spec() is Open {
            reveal(Connection::got);
            let e = Seq::<(nat, Seq<u8>)>::empty();
            assert(crypto_chunks(Seq::<SpecFrame>::empty()) == e);
            assert forall|k: PacketKind| carries_also(o.crypto_frames(k), #[trigger] c.crypto_frames(k), taken_crypto(ps, took2, k)) by {
                let v = if k == p.kind { crypto_chunks(if t { p.frames } else { Seq::empty() }) } else { e };
                let u = taken_crypto(ps, took, k);
                assert(carries_also(o.crypto_frames(k), b.crypto_frames(k), u));
                lemma_also_cat(o.crypto_frames(k), b.crypto_frames(k), c.crypto_frames(k), u, v);
                assert(u + e =~= u);
            }
        }
    }

    /// The packets after the last one looked at are not taken.
    pub(super) proof fn lemma_in_pad(o: Connection, b: Connection, ps: Seq<SpecPlain>, took: Seq<bool>, e: Option<(u64, SpecPlain)>, more: Seq<bool>)
        requires
            b.dgram_in(o, ps, took, e),
            forall|i: int| 0 <= i < more.len() ==> !#[trigger] more[i],
        ensures
            b.dgram_in(o, ps, took + more, e),
        decreases more.len(),
    {
        if more.len() == 0 {
            assert(took + more =~= took);
        } else {
            let m = more.drop_last();
            assert forall|i: int| 0 <= i < m.len() implies !#[trigger] m[i] by {
                assert(!more[i]);
            }
            Connection::lemma_in_pad(o, b, ps, took, e, m);
            reveal(Connection::dgram_in);
            let (w, w2) = (took + m, took + more);
            assert(w2.drop_last() =~= w);
            assert(!w2[w.len() as int]) by {
                assert(!more[m.len() as int]);
            }
            assert forall|i: int| 0 <= i < w2.len() && #[trigger] w2[i] implies i < w.len() && w[i] by {
                assert(i != w.len());
                assert(w[i] == w2[i]);
            }
            assert forall|k: PacketKind| #[trigger] taken_crypto(ps, w2, k) == taken_crypto(ps, w, k) by {}
            assert(took_hs(ps, w2) == took_hs(ps, w)) by {
                if took_hs(ps, w) {
                    let i = choose|i: int| 0 <= i < w.len() && #[trigger] w[i] && ps[i].kind is Handshake;
                    assert(w2[i]);
                }
            }
            assert forall|k: PacketKind, q: u64| #[trigger] took_pn(ps, w, k, q) implies took_pn(ps, w2, k, q) by {
                let i = choose|i: int| 0 <= i < w.len() && #[trigger] w[i] && ps[i].kind == k && ps[i].pn == q;
                assert(w2[i]);
            }
        }
    }

    proof fn lemma_in_after(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, x: u64,
        h: SpecPlain)
        requires
            b.dgram_in(o, ps, took, None),
            b.dgram_took(o, path, ps, took),
            b.phase_spec() is Open,
            c.phase_spec() is Open ==> c == b,
            c.live_i == b.live_i,
            forall|k: PacketKind| #[trigger] c.recv(k).received_pns() == b.recv(k).received_pns(),
            c.odcid_spec() == b.odcid_spec() && c.client_scid_spec() == b.client_scid_spec(),
            c.phase_spec() is Closing ==> Connection::admits(b, h) && (c.close_spec() matches Some((app, y, _)) && !app && y == x),
            c.issued_g == b.issued_g,
            forall|k: PacketKind| #[trigger] b.live(k) ==> o.live(k),
            b.odcid_spec() == o.odcid_spec() && b.client_scid_spec() == o.client_scid_spec(),
        ensures
            c.dgram_in(o, ps, took, Some((x, h))),
            c.phase_spec() is Closing ==> c.refused_new(o, ps, took, h),
    {
        reveal(Connection::dgram_in);
        if c.phase_spec() is Closing {
            reveal(Connection::dgram_took);
            assert(b.live(h.kind));
            assert(b.recv(h.kind).received_pns().contains(h.pn) <==> o.recv(h.kind).received_pns().contains(h.pn) || took_pn(ps, took, h.kind, h.pn));
            assert(c.refused_new(o, ps, took, h));
        }
    }

    /// The datagram's count on its path (`arrive`) before the packets.
    pub(super) proof fn lemma_in_arrive(o: Connection, b: Connection, c: Connection, ps: Seq<SpecPlain>, took: Seq<bool>,
        e: Option<(u64, SpecPlain)>)
        requires
            c.dgram_in(b, ps, took, e),
            b.phase_spec() == o.phase_spec(),
            b.out_log() == o.out_log(),
            b.frames_same(o),
            b.live_i == o.live_i,
            b.live_h == o.live_h,
            b.complete == o.complete,
            b.odcid_spec() == o.odcid_spec() && b.client_scid_spec() == o.client_scid_spec(),
            forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == o.recv(k).received_pns(),
        ensures
            c.dgram_in(o, ps, took, e),
    {
        reveal(Connection::dgram_in);
        assert forall|i: int| 0 <= i < took.len() && #[trigger] took[i] implies o.live(ps[i].kind) && !o.recv(ps[i].kind).received_pns().contains(
            ps[i].pn,
        ) && (ps[i].dcid == o.odcid_spec() || c.issued_g@.contains(ps[i].dcid)) by {
            assert(b.live(ps[i].kind));
            assert(b.recv(ps[i].kind).received_pns() == o.recv(ps[i].kind).received_pns());
        }
        assert forall|k: PacketKind| #[trigger] b.crypto_frames(k) == o.crypto_frames(k) by {}
        if c.phase_spec() is Open {
            assert forall|k: PacketKind| carries_also(o.crypto_frames(k), #[trigger] c.crypto_frames(k), taken_crypto(ps, took, k)) by {
                assert(b.crypto_frames(k) == o.crypto_frames(k));
            }
        }
    }
}

proof fn lemma_issued_has(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, ks: Seq<Seq<u8>>)
    requires
        issued_from(a, b, ks),
    ensures
        forall|c: Seq<u8>| a.contains(c) ==> #[trigger] b.contains(c),
{
    assert forall|c: Seq<u8>| a.contains(c) implies #[trigger] b.contains(c) by {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == c;
        assert(b[i] == a[i]);
        assert(b[i] == c);
    }
}

} // verus!
