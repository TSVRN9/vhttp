//! Master clause A on the wire: a STREAM frame of a datagram `poll_transmit` returned carries what h3 emitted on its stream,
//! at its offset (`frame_said`): the frame is a piece of what the transport was given (`frame_written`), and that is a
//! prefix of what h3 emitted (`h3s_bytes_ok`).
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_ensures::{h3s_own_at, h3s_own_ok};
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use wire::varint::VARINT_MAX;
#[cfg(verus_keep_ghost)]
use crate::datagram::SpecOutDatagram;
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::h3_server_api::{h3s_bytes_ok, h3s_bytes_on, h3s_held_ok};
#[cfg(verus_keep_ghost)]
use crate::h3s_tx::tx_match;
#[cfg(verus_keep_ghost)]
use crate::streams::frame_written;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# The data at a given offset MUST NOT change if it is sent
//# multiple times;
/// Frame `f`, if a STREAM frame, carries what h3 emitted on its stream (`em`) at its offset, and says something: bytes, or
/// the end. Its stream is a request's or our control stream; only a request stream ends, after all h3 emitted there, which is not nothing.
/// And it is no PADDING: that is counted in `SpecOutPacket::padding`.
pub open spec fn frame_said(em: spec_fn(u64) -> Seq<u8>, f: SpecFrame) -> bool {
    !(f is Padding) && (f matches SpecFrame::Stream { stream_id, offset, data, fin } ==> {
        let m = em(stream_id);
        &&& stream_id % 4 == 0 || stream_id == 3
        &&& data.len() > 0 || fin
        &&& offset + data.len() <= m.len()
        &&& data == m.subrange(offset as int, offset + data.len())
        &&& fin ==> stream_id % 4 == 0 && offset + data.len() == m.len() && m.len() > 0
    })
}

/// `frame_said` of every frame of datagram `d`.
pub open spec fn dgram_said(em: spec_fn(u64) -> Seq<u8>, d: SpecOutDatagram) -> bool {
    forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> frame_said(em, #[trigger] d.packets[i].frames[j])
}

/// A stream holds at most 2^62 - 1 bytes (RFC 9000 §4.5).
pub open spec fn em_fits(v: SpecH3Server) -> bool {
    forall|x: u64| (#[trigger] v.v_emitted(x)).len() <= VARINT_MAX
}

/// Our own streams' bytes fit: the control stream holds our SETTINGS and at most two GOAWAY frames.
pub proof fn lemma_own_fits(v: SpecH3Server)
    requires
        h3s_held_ok(v),
        h3s_own_ok(v),
    ensures
        forall|x: u64| x % 4 != 0 ==> (#[trigger] v.v_emitted(x)).len() <= VARINT_MAX,
{
    reveal(h3s_own_at);
    h3::api::lemma_ctrl_short(v.h3);
    assert forall|x: u64| x % 4 != 0 implies (#[trigger] v.v_emitted(x)).len() <= VARINT_MAX by {
        assert(v.v_emitted(x) == (v.emitted)(x));
    }
}

/// A frame of the bytes the transport was given is one of h3's.
pub proof fn lemma_frame_said(v: SpecH3Server, f: SpecFrame)
    requires
        h3s_held_ok(v),
        h3s_own_ok(v),
        em_fits(v),
        frame_written(v.conn.v_streams_view(), f),
    ensures
        frame_said(v.emitted, f),
{
    if let SpecFrame::Stream { stream_id, offset, data, fin } = f {
        reveal(h3s_bytes_ok);
        reveal(h3s_own_at);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_streams_view(v.conn);
        let s = v.conn.streams.streams->0;
        assert(h3s_bytes_on(v, stream_id));
        assert((v.emitted)(stream_id) == v.v_emitted(stream_id));
        let m = v.v_emitted(stream_id);
        let w = s.wrote(stream_id);
        assert(tx_match(s, v.pending, m, stream_id));
        assert(w == m.subrange(0, w.len() as int));
        assert(data =~= m.subrange(offset as int, offset + data.len()));
        if stream_id % 4 != 0 && stream_id != 3 {
            assert((v.emitted)(stream_id).len() == 0);
        }
    }
}

} // verus!
