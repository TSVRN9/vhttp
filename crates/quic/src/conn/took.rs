//! RFC 9000 §12.2, §12.3, §19.6: which packets of a datagram the connection processed. `dgram_in`: each one's space had keys,
//! its number was new to the space, its Destination Connection ID is one of ours; and while the connection stays open, the
//! CRYPTO bytes held are those held before and the processed packets' frames', the first byte to arrive at an offset kept.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::datagram::SpecPlain;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::reassembly::rfc_received;
#[cfg(verus_keep_ghost)]
use super::rfcq::packet_refused;

verus! {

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
    }

    /// Of the datagram's packets `ps`, `took` marks those processed: each in a space with keys, with a number new to it, to a
    /// connection ID of ours. While the connection is open, their CRYPTO bytes are held. If the datagram closed it, one of
    /// them or the error `e` handed over is why.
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
            c.phase_spec() is Open ==> c.got(b, p.kind, if t { p.frames } else { Seq::empty() }),
            c.phase_spec() is Closing ==> t && (c.close_spec() matches Some((app, x, _)) && !app && packet_refused(a.out_log(), p, x)),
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

    /// `dgram_in` and, while open, `dgram_took`, for the first `n` packets of the datagram.
    #[verifier::opaque]
    pub(super) open(super) spec fn took_n(&self, o: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, n: nat) -> bool {
        exists|took: Seq<bool>| took.len() == n && #[trigger] self.dgram_in(o, ps, took, e) && (self.phase_spec() is Open ==> self.dgram_took(
            o,
            path,
            ps,
            took,
        ))
    }

    /// The same for one packet.
    #[verifier::opaque]
    pub(super) open(super) spec fn took_one(&self, o: Connection, path: PathId, p: SpecPlain) -> bool {
        exists|t: bool| #[trigger] Connection::packet_in(o, *self, p, t) && (self.phase_spec() is Open ==> Connection::packet_took(
            o,
            *self,
            path,
            p,
            t,
        ))
    }

    pub(super) proof fn lemma_one(o: Connection, c: Connection, path: PathId, p: SpecPlain, t: bool)
        requires
            Connection::packet_in(o, c, p, t),
            c.phase_spec() is Open ==> Connection::packet_took(o, c, path, p, t),
        ensures
            c.took_one(o, path, p),
    {
        reveal(Connection::took_one);
    }

    pub(super) proof fn lemma_one_nil(o: Connection, path: PathId, p: SpecPlain)
        requires
            o.wf(),
            o.phase_spec() is Open,
        ensures
            o.took_one(o, path, p),
            o.paths.wf(),
            Connection::packet_took(o, o, path, p, false),
    {
        assert(o.paths.wf()) by { reveal(parts::wf_parts); }
        Connection::lemma_took_nil(o, path, Seq::empty());
        assert(Connection::packet_took(o, o, path, p, false));
        Connection::lemma_got_same(o, o, p.kind, Seq::empty());
        Connection::lemma_in_pre(o, o, o, p, false);
        Connection::lemma_one(o, o, path, p, false);
    }

    pub(super) proof fn lemma_n_open(&self, o: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            self.took_n(o, path, ps, e, ps.len()),
        ensures
            exists|took: Seq<bool>| took.len() == ps.len() && #[trigger] self.dgram_in(o, ps, took, e) && (self.phase_spec() is Open
                ==> self.dgram_took(o, path, ps, took)),
    {
        reveal(Connection::took_n);
    }

    pub(super) proof fn lemma_n_arrive(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            c.took_n(b, path, ps, e, ps.len()),
            b.phase_spec() == o.phase_spec(),
            b.out_log() == o.out_log(),
            o.wf(),
            paths_idle(o.paths, b.paths),
            c.phase_spec() is Open ==> streams_took(o.streams, b.streams, Seq::empty()),
            b.paths.ids() == o.paths.ids(),
            forall|q: PathId| #[trigger] b.paths.state_spec(q) == o.paths.state_spec(q),
            forall|k: PacketKind| #[trigger] b.recv(k).received_pns() == o.recv(k).received_pns(),
            b.hs_path == o.hs_path,
            c.amp_grew(b),
            b.frames_same(o),
            b.live_i == o.live_i,
            b.live_h == o.live_h,
            b.complete == o.complete,
            b.odcid_spec() == o.odcid_spec(),
        ensures
            c.took_n(o, path, ps, e, ps.len()),
    {
        reveal(Connection::took_n);
        let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] c.dgram_in(b, ps, took, e) && (c.phase_spec() is Open
            ==> c.dgram_took(b, path, ps, took));
        Connection::lemma_in_arrive(o, b, c, ps, took, e);
        if c.phase_spec() is Open {
            assert(o.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_arrive(o, b, c, path, ps, took);
        }
    }

    /// The validations a datagram starts, after its packets (`ask_moved`): none of the frames'.
    pub(super) proof fn lemma_n_calm(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            b.took_n(o, path, ps, e, ps.len()),
            b.wf(),
            b.phase_spec() is Open,
            c.lc == b.lc,
            c.streams == b.streams,
            Connection::rx_calm(b, c),
            c.frames_kept(b),
            c.issued_g@ == b.issued_g@,
            b.hs_path == o.hs_path,
            b.amp_grew(o),
            c.amp_grew(b),
        ensures
            c.took_n(o, path, ps, e, ps.len()),
    {
        reveal(Connection::took_n);
        let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.dgram_in(o, ps, took, e) && b.dgram_took(o, path, ps, took);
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
            let fs = taken_frames(ps, took);
            lemma_took_cat(o.paths, b.paths, c.paths, o.hs_path, path, fs, Seq::empty());
            assert(fs + Seq::<SpecFrame>::empty() =~= fs);
            assert forall|k: PacketKind| #[trigger] c.recv(k) == b.recv(k) by {}
        }
    }

    pub(super) proof fn lemma_n_nil(o: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            o.wf(),
        ensures
            o.took_n(o, path, ps, e, 0),
    {
        reveal(Connection::took_n);
        assert(o.paths.wf()) by { reveal(parts::wf_parts); }
        Connection::lemma_took_nil(o, path, ps);
        Connection::lemma_in_nil(o, ps, e);
        assert(Seq::<bool>::empty().len() == 0);
    }

    pub(super) proof fn lemma_n_step(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, n: nat, g: nat,
        rand: Seq<u8>)
        requires
            n < ps.len(),
            b.took_n(o, path, ps, e, n),
            b.out_log() == o.out_log(),
            c.took_one(b, path, ps[n as int]),
            b.phase_spec() is Open,
            b.crypto_kept_g(o, g),
            Connection::dgram_frame(o, b),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
            c.amp_grew(b),
            Connection::n9_from(b, c, rand),
        ensures
            c.took_n(o, path, ps, e, n + 1),
    {
        reveal(Connection::took_n);
        reveal(Connection::took_one);
        let took = choose|took: Seq<bool>| took.len() == n && #[trigger] b.dgram_in(o, ps, took, e) && b.dgram_took(o, path, ps, took);
        let t = choose|t: bool| #[trigger] Connection::packet_in(b, c, ps[n as int], t) && (c.phase_spec() is Open
            ==> Connection::packet_took(b, c, path, ps[n as int], t));
        Connection::lemma_live_back(o, b, g);
        Connection::lemma_in_step(o, b, c, path, ps, took, e, t, rand_cids(rand));
        if c.phase_spec() is Open {
            Connection::lemma_took_step(o, b, c, path, ps, took, t);
        }
        assert(took.push(t).len() == n + 1);
    }

    pub(super) proof fn lemma_n_pad(o: Connection, b: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, n: nat)
        requires
            n <= ps.len(),
            b.took_n(o, path, ps, e, n),
            b.wf(),
            b.hs_path == o.hs_path,
            b.amp_grew(o),
        ensures
            b.took_n(o, path, ps, e, ps.len()),
    {
        reveal(Connection::took_n);
        let took = choose|took: Seq<bool>| took.len() == n && #[trigger] b.dgram_in(o, ps, took, e) && (b.phase_spec() is Open
            ==> b.dgram_took(o, path, ps, took));
        let more = Seq::new((ps.len() - n) as nat, |i: int| false);
        Connection::lemma_in_pad(o, b, ps, took, e, more);
        if b.phase_spec() is Open {
            assert(b.paths.wf()) by { reveal(parts::wf_parts); }
            Connection::lemma_took_pad(o, b, path, ps, took, more);
        }
        assert((took + more).len() == ps.len());
    }

    pub(super) proof fn lemma_n_none(o: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>)
        requires
            !(o.phase_spec() is Open && c.phase_spec() is Closing),
            !(c.phase_spec() is Open),
        ensures
            c.took_n(o, path, ps, e, ps.len()),
    {
        reveal(Connection::took_n);
        Connection::lemma_in_none(o, c, ps, e);
        assert(Seq::new(ps.len(), |i: int| false).len() == ps.len());
    }

    /// The error handed over with the datagram, after its packets: nothing, or the connection closed for it.
    pub(super) proof fn lemma_n_after(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, x: u64, h: SpecPlain,
        g: nat)
        requires
            b.took_n(o, path, ps, None, ps.len()),
            b.phase_spec() is Open,
            b.crypto_kept_g(o, g),
            Connection::dgram_frame(o, b),
            Connection::n9_kept(b, c),
            c.phase_spec() is Open ==> c == b,
            c.phase_spec() is Closing ==> Connection::admits(b, h) && (c.close_spec() matches Some((app, y, _)) && !app && y == x),
        ensures
            c.took_n(o, path, ps, Some((x, h)), ps.len()),
    {
        reveal(Connection::took_n);
        let took = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] b.dgram_in(o, ps, took, None) && b.dgram_took(o, path, ps, took);
        Connection::lemma_live_back(o, b, g);
        Connection::lemma_in_after(o, b, c, path, ps, took, x, h);
    }

    /// With no error handed over, or one that was not looked at.
    pub(super) proof fn lemma_n_err(&self, o: Connection, path: PathId, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, n: nat)
        requires
            self.took_n(o, path, ps, None, n),
        ensures
            self.took_n(o, path, ps, e, n),
    {
        reveal(Connection::took_n);
        let took = choose|took: Seq<bool>| took.len() == n && #[trigger] self.dgram_in(o, ps, took, None) && (self.phase_spec() is Open
            ==> self.dgram_took(o, path, ps, took));
        assert(self.dgram_in(o, ps, took, e)) by { reveal(Connection::dgram_in); }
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
            b.odcid_spec() == a.odcid_spec(),
    {
        reveal(Connection::dgram_frame);
    }

    pub(super) proof fn lemma_in_step(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>,
        e: Option<(u64, SpecPlain)>, t: bool, ks: Seq<Seq<u8>>)
        requires
            b.dgram_in(o, ps, took, e),
            b.out_log() == o.out_log(),
            b.dgram_took(o, path, ps, took),
            b.phase_spec() is Open,
            took.len() < ps.len(),
            Connection::packet_in(b, c, ps[took.len() as int], t),
            forall|k: PacketKind| #[trigger] b.live(k) ==> o.live(k),
            b.odcid_spec() == o.odcid_spec(),
            issued_from(b.issued_g@, c.issued_g@, ks),
        ensures
            c.dgram_in(o, ps, took.push(t), e),
    {
        reveal(Connection::dgram_in);
        reveal(Connection::dgram_took);
        reveal(Connection::packet_in);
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
        if c.phase_spec() is Closing {
            assert(took2[n] && packet_refused(o.out_log(), ps[n], (c.close_spec()->0).1));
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
        }
    }

    proof fn lemma_in_after(o: Connection, b: Connection, c: Connection, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, x: u64,
        h: SpecPlain)
        requires
            b.dgram_in(o, ps, took, None),
            b.dgram_took(o, path, ps, took),
            b.phase_spec() is Open,
            c.phase_spec() is Open ==> c == b,
            c.phase_spec() is Closing ==> Connection::admits(b, h) && (c.close_spec() matches Some((app, y, _)) && !app && y == x),
            c.issued_g == b.issued_g,
            forall|k: PacketKind| #[trigger] b.live(k) ==> o.live(k),
            b.odcid_spec() == o.odcid_spec(),
        ensures
            c.dgram_in(o, ps, took, Some((x, h))),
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
            b.odcid_spec() == o.odcid_spec(),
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
