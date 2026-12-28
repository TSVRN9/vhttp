//! The field-section limit h3 keeps of the client (`v_peer_max_field_section`) is what the SETTINGS of the client's control stream
//! say (`lim_of`, RFC 9114 §7.2.4.1), and once there it stays: a second SETTINGS frame is an error. Spec and proof only.
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::h3_codes::lemma_added_empty;
#[cfg(verus_keep_ghost)]
use super::h3_refused::{h3_seen_ok, lemma_kind_stays, lemma_uni_no_err};
#[allow(unused_imports)]
use super::h3_step::*;
#[allow(unused_imports)]
use super::h3_view::SpecH3;
#[allow(unused_imports)]
use super::h3_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api::h3_inv;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::uni::*;
#[allow(unused_imports)]
use wire::varint::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4
//# A SETTINGS frame MUST be sent as the first frame of
//# each control stream (see Section 6.2.1) by each peer, and it MUST NOT
//# be sent subsequently.
/// The SETTINGS_MAX_FIELD_SECTION_SIZE that the bytes `b` of a client's unidirectional stream carry, with the types `s` seen before.
pub open spec fn lim_of(b: Seq<u8>, s: SeenUni) -> Option<u64> {
    events_fs(rfc_uni_stream(b, false, s).0, None)
}

/// Unidirectional stream `y`, which h3 tracks: its events are those of its bytes, and if it is the control stream the limit is what they
/// carry.
pub open spec fn lim_one(v: SpecH3, y: u64) -> bool {
    let h = v.v_uni_hist(y);
    &&& y % 4 == 2
    &&& h.2 == rfc_uni_stream(h.0, false, h.1).0
    &&& kind_of_bytes(h.0) is Control ==> v.v_peer_max_field_section() == events_fs(h.2, None)
}

/// While h3 is open: `lim_one` of every stream, and no limit before a control stream.
#[verifier::opaque]
pub open spec fn h3_lim_ok(v: SpecH3) -> bool {
    !v.v_closed() ==> {
        &&& forall|y: u64| #[trigger] v.v_uni_known(y) ==> lim_one(v, y)
        &&& v.v_peer_max_field_section() is Some ==> v.v_uni_seen().control
    }
}

/// The limit, once there, is the same after a call that leaves h3 open.
pub open spec fn lim_stays(v0: SpecH3, v1: SpecH3) -> bool {
    !v1.v_closed() && v0.v_peer_max_field_section() is Some ==> v1.v_peer_max_field_section() == v0.v_peer_max_field_section()
}

pub proof fn lemma_fs_add(a: Seq<SpecUniEvent>, b: Seq<SpecUniEvent>, cur: Option<u64>)
    ensures
        events_fs(a + b, cur) == events_fs(b, events_fs(a, cur)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_fs_add(a, b.drop_last(), cur);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// Events with no SETTINGS leave the limit.
proof fn lemma_fs_quiet(e: Seq<SpecUniEvent>, cur: Option<u64>)
    requires
        forall|i: int| 0 <= i < e.len() ==> !(#[trigger] e[i] is PeerSettings),
    ensures
        events_fs(e, cur) == cur,
    decreases e.len(),
{
    if e.len() > 0 {
        assert(!(e[e.len() - 1] is PeerSettings));
        lemma_fs_quiet(e.drop_last(), cur);
    }
}

/// After the first SETTINGS the frames that follow leave the limit.
proof fn lemma_settings_once(b: Seq<u8>, st: CtrlState, fin: bool, cur: Option<u64>)
    requires
        st.settings,
    ensures
        events_fs(rfc_control(b, st, fin).0, cur) == cur,
    decreases b.len(),
{
    lemma_frame_header_bounds(b);
    if let Some((h, ty, len)) = rfc_frame_header(b) {
        if rfc_control_header_error(st, ty, len) is None && b.len() >= h + len {
            if let Ok(f) = rfc_frame_payload(ty, b.subrange(h as int, h + len)) {
                if let Ok((evs, st2)) = rfc_control_frame(st, f) {
                    let r = rfc_control(b.skip(h + len), st2, fin).0;
                    lemma_settings_once(b.skip(h + len), st2, fin, cur);
                    lemma_fs_add(evs, r, cur);
                    assert(!(f is Settings));
                    lemma_fs_quiet(evs, cur);
                }
            }
        }
    }
}

/// The limit of a control stream's bytes is its first frame's.
proof fn lemma_ctrl_stays(b: Seq<u8>, d: Seq<u8>)
    requires
        events_fs(rfc_control(b, ctrl_init(), false).0, None) is Some,
    ensures
        events_fs(rfc_control(b + d, ctrl_init(), false).0, None) == events_fs(rfc_control(b, ctrl_init(), false).0, None),
{
    let st = ctrl_init();
    lemma_frame_header_bounds(b);
    lemma_frame_header_prefix(b, d);
    let (h, ty, len) = rfc_frame_header(b)->0;
    let c = b + d;
    assert(rfc_frame_header(c) == Some((h, ty, len)));
    assert(c.subrange(h as int, h + len) =~= b.subrange(h as int, h + len));
    let f = rfc_frame_payload(ty, b.subrange(h as int, h + len))->Ok_0;
    let (evs, st2) = rfc_control_frame(st, f)->Ok_0;
    assert(f is Settings);
    lemma_settings_once(b.skip(h + len), st2, false, events_fs(evs, None));
    lemma_settings_once(c.skip(h + len), st2, false, events_fs(evs, None));
    lemma_fs_add(evs, rfc_control(b.skip(h + len), st2, false).0, None);
    lemma_fs_add(evs, rfc_control(c.skip(h + len), st2, false).0, None);
}

/// **A limit that has come stays**, whatever follows on the control stream.
pub proof fn lemma_lim_stays(b: Seq<u8>, d: Seq<u8>, s: SeenUni, s2: SeenUni)
    requires
        kind_of_bytes(b) is Control,
        !s2.control,
        lim_of(b, s) is Some,
    ensures
        kind_of_bytes(b + d) is Control,
        lim_of(b + d, s2) == lim_of(b, s),
{
    hide(rfc_control);
    assert(events_fs(Seq::<SpecUniEvent>::empty(), None) is None);
    lemma_decode_prefix(b, d);
    let n = rfc_varint_decode(b).unwrap().0 as int;
    lemma_decode_len_bounds(b);
    assert((b + d).skip(n) =~= b.skip(n) + d);
    lemma_ctrl_stays(b.skip(n), d);
}

/// Only a control stream has events.
proof fn lemma_quiet_kind(b: Seq<u8>, fin: bool, s: SeenUni)
    ensures
        !(kind_of_bytes(b) is Control) ==> rfc_uni_stream(b, fin, s).0.len() == 0,
        rfc_uni_stream(b, fin, s).1 is None && kind_of_bytes(b) is Control ==> !s.control,
{
    hide(rfc_control);
}

/// A call that delivers no byte of a unidirectional stream keeps the link.
pub proof fn lemma_lim_kept(v0: SpecH3, v1: SpecH3)
    requires
        h3_lim_ok(v0),
        v0.v_closed() ==> v1.v_closed(),
        !v1.v_closed() ==> {
            &&& v1.v_uni_seen() == v0.v_uni_seen()
            &&& v1.v_peer_max_field_section() == v0.v_peer_max_field_section()
            &&& forall|y: u64| #[trigger] v1.v_uni_known(y) ==> v0.v_uni_known(y) && v1.v_uni_hist(y) == v0.v_uni_hist(y)
        },
    ensures
        h3_lim_ok(v1),
{
    reveal(h3_lim_ok);
    if !v1.v_closed() {
        assert forall|y: u64| #[trigger] v1.v_uni_known(y) implies lim_one(v1, y) by {
            assert(lim_one(v0, y));
        }
    }
}

/// Nor does h3 begin with a limit.
pub proof fn lemma_lim_fresh(v: SpecH3)
    requires
        v.v_peer_max_field_section() is None,
        forall|y: u64| !v.v_uni_known(y),
    ensures
        h3_lim_ok(v),
{
    reveal(h3_lim_ok);
}

/// What the call on stream `id` does to the limit.
#[verifier::spinoff_prover]
proof fn lemma_lim_here(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        id % 4 == 2,
        !old.v_closed(),
        !new.v_closed(),
        old.v_uni_known(id) ==> lim_one(old, id),
        old.v_uni_known(id) && kind_of_bytes(old.v_uni_hist(id).0) is Control ==> old.v_uni_seen().control,
        old.v_peer_max_field_section() is Some ==> old.v_uni_seen().control,
        v_uni_fed(old, new, id, data, fin, o),
        o.len() == 0,
    ensures
        !fin ==> lim_one(new, id),
        kind_of_bytes(new.v_uni_hist(id).0) is Control ==> !fin && new.v_uni_seen().control,
        !(kind_of_bytes(new.v_uni_hist(id).0) is Control) ==> new.v_peer_max_field_section() == old.v_peer_max_field_section(),
        old.v_uni_seen().control ==> new.v_uni_seen().control,
        old.v_peer_max_field_section() is Some ==> new.v_peer_max_field_section() == old.v_peer_max_field_section(),
{
    hide(rfc_uni_stream);
    let b0 = if old.v_uni_known(id) { old.v_uni_hist(id).0 } else { Seq::<u8>::empty() };
    let e0 = if old.v_uni_known(id) { old.v_uni_hist(id).2 } else { Seq::<SpecUniEvent>::empty() };
    let h = new.v_uni_hist(id);
    let ne = h.2.skip(e0.len() as int);
    let m0 = old.v_peer_max_field_section();
    assert(h.2 =~= e0 + ne);
    lemma_fs_add(e0, ne, None);
    lemma_kind_stays(b0, data);
    lemma_quiet_kind(h.0, fin, h.1);
    if kind_of_bytes(h.0) is Control {
        assert(uni_err_outs(rfc_uni_stream(h.0, fin, h.1).1).len() == 0);
        lemma_uni_no_err(h.0, fin, h.1);
        if kind_of_bytes(b0) is Undetermined {
            if old.v_uni_known(id) {
                lemma_quiet_kind(b0, false, old.v_uni_hist(id).1);
            }
            assert(m0 is None);
        } else if m0 is Some {
            assert(b0 + data == h.0);
            assert(lim_of(b0, h.1) == m0);
            lemma_lim_stays(b0, data, h.1, h.1);
        }
    }
}

/// A unidirectional stream's bytes keep it. No other stream may be a control stream when `id` is one (`h3_seen_ok`).
proof fn lemma_lim_uni(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        id % 4 == 2,
        h3_lim_ok(old),
        h3_seen_ok(old),
        !old.v_closed(),
        !new.v_closed(),
        v_uni_fed(old, new, id, data, fin, o),
        o.len() == 0,
        v_frame(old, new, Some(id)),
        forall|y: u64| y != id && #[trigger] new.v_uni_known(y) && kind_of_bytes(new.v_uni_hist(y).0) is Control ==> !(kind_of_bytes(
            new.v_uni_hist(id).0,
        ) is Control),
    ensures
        h3_lim_ok(new),
        lim_stays(old, new),
{
    hide(rfc_uni_stream);
    reveal(h3_lim_ok);
    reveal(h3_seen_ok);
    if old.v_uni_known(id) {
        assert(lim_one(old, id));
    }
    lemma_lim_here(old, new, id, data, fin, o);
    assert forall|y: u64| #[trigger] new.v_uni_known(y) implies lim_one(new, y) by {
        if y != id {
            assert(old.v_uni_known(y) && new.v_uni_hist(y) == old.v_uni_hist(y));
            assert(lim_one(old, y));
        }
    }
}

/// `on_stream_data` keeps it.
pub proof fn lemma_lim_on_stream_data(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_data(old, new, id, data, fin, Seq::empty(), o1),
        h3_lim_ok(old),
        h3_seen_ok(old),
        h3_seen_ok(new),
        h3_inv(old),
        h3_inv(new),
    ensures
        h3_lim_ok(new),
        lim_stays(old, new),
{
    hide(rfc_uni_stream);
    hide(v_req_call);
    lemma_added_empty(o1);
    let o = outs_view(o1);
    if !new.v_closed() && id % 4 == 2 {
        if o.len() > 0 {
            assert(o[0] is CloseConnection);
        }
        assert(!fin && kind_of_bytes(new.v_uni_hist(id).0) is Control ==> new.v_uni_known(id));
        lemma_lim_one_control(old, new, id, data, fin, o);
        lemma_lim_uni(old, new, id, data, fin, o);
    } else {
        lemma_lim_kept(old, new);
    }
}

/// No second control stream beside `id`.
proof fn lemma_lim_one_control(old: SpecH3, new: SpecH3, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        h3_seen_ok(new),
        !new.v_closed(),
        v_uni_fed(old, new, id, data, fin, o),
        o.len() == 0,
    ensures
        forall|y: u64| y != id && #[trigger] new.v_uni_known(y) && kind_of_bytes(new.v_uni_hist(y).0) is Control ==> !(kind_of_bytes(
            new.v_uni_hist(id).0,
        ) is Control),
{
    hide(rfc_uni_stream);
    reveal(h3_seen_ok);
    let h = new.v_uni_hist(id);
    if kind_of_bytes(h.0) is Control {
        assert(uni_err_outs(rfc_uni_stream(h.0, fin, h.1).1).len() == 0);
        lemma_uni_no_err(h.0, fin, h.1);
        assert(new.v_uni_known(id));
    }
}

/// `on_stream_reset` keeps it.
pub proof fn lemma_lim_on_stream_reset(old: SpecH3, new: SpecH3, id: u64, code: u64, unread: bool, o1: Seq<Output>)
    requires
        h3_step_on_stream_reset(old, new, id, code, unread, Seq::empty(), o1),
        h3_lim_ok(old),
        h3_inv(old),
        h3_inv(new),
    ensures
        h3_lim_ok(new),
        lim_stays(old, new),
{
    lemma_lim_kept(old, new);
}

} // verus!
