//! `H3Conn`'s view as `SpecH3` (H3Api's view, T24-H's first common gap) and the bridges from `H3Conn`'s call specs
//! to the step relations over the view (`h3_step_*`, generated from the same text with the accessors renamed).
//! The view's fields are the ghost maps the accessors read; `buffered` is empty: no machine holds input past a call
//! beyond its own constant bound (ruling R-e).
use super::*;
#[allow(unused_imports)]
use crate::api_spec::h3_step::*;
use crate::api_spec::h3_view::SpecH3;
#[allow(unused_imports)]
use crate::api_spec::h3_vocab::*;

verus! {

impl H3Conn {
    /// The view `H3Api` states its contract over.
    pub closed spec fn spec_h3(&self) -> SpecH3 {
        SpecH3 {
            closed: self.closed(),
            ctrl: self.ctrl_bytes(),
            goaways: self.goaways(),
            highest: self.highest_accepted(),
            peer_fs: self.peer_max_field_section(),
            rstate: self.rstate@,
            rhist: self.rhist@,
            buffered: Map::empty(),
            uset: self.uset@,
            uhist: self.uhist@,
            seen: self.uni_seen(),
        }
    }
}

/// The view field by field (for `drain`, which moves only `closed` and the tables).
pub(super) proof fn lemma_view_eq(c: H3Conn)
    ensures
        c.spec_h3() == (SpecH3 {
            closed: c.closed,
            ctrl: c.ctrl@,
            goaways: c.goaways@,
            highest: c.highest,
            peer_fs: c.peer_max,
            rstate: c.rstate@,
            rhist: c.rhist@,
            buffered: Map::empty(),
            uset: c.uset@,
            uhist: c.uhist@,
            seen: c.seen,
        }),
{
}

/// Each view accessor is the `H3Conn` accessor of the same name.
pub proof fn lemma_view_acc(c: H3Conn)
    ensures
        c.spec_h3().v_closed() == c.closed(),
        c.spec_h3().v_ctrl_bytes() == c.ctrl_bytes(),
        c.spec_h3().v_goaways() == c.goaways(),
        c.spec_h3().v_highest_accepted() == c.highest_accepted(),
        c.spec_h3().v_peer_max_field_section() == c.peer_max_field_section(),
        c.spec_h3().v_uni_seen() == c.uni_seen(),
        forall|id: u64| #[trigger] c.spec_h3().v_req_state(id) == c.req_state(id),
        forall|id: u64| #[trigger] c.spec_h3().v_req_known(id) == c.req_known(id),
        forall|id: u64| #[trigger] c.spec_h3().v_req_receiving(id) == c.req_receiving(id),
        forall|id: u64| #[trigger] c.spec_h3().v_req_respondable(id) == c.req_respondable(id),
        forall|id: u64| #[trigger] c.spec_h3().v_req_answerable(id) == c.req_answerable(id),
        forall|id: u64| #[trigger] c.spec_h3().v_req_body_open(id) == c.req_body_open(id),
        forall|id: u64| #[trigger] c.spec_h3().v_req_hist(id) == c.req_hist(id),
        forall|id: u64| #[trigger] c.spec_h3().v_buffered_of(id) == 0,
        forall|id: u64| #[trigger] c.spec_h3().v_uni_known(id) == c.uni_known(id),
        c.spec_h3().v_req_count() == c.req_count(),
        c.spec_h3().v_uni_count() == c.uni_count(),
        forall|id: u64| #[trigger] c.spec_h3().v_uni_hist(id) == c.uni_hist(id),
{
    assert forall|id: u64| #[trigger] c.spec_h3().v_req_known(id) == c.req_known(id) by {
        assert(c.spec_h3().v_req_state(id) == c.req_state(id));
    }
    assert forall|id: u64| #[trigger] c.spec_h3().v_req_receiving(id) == c.req_receiving(id) by {
        assert(c.spec_h3().v_req_state(id) == c.req_state(id));
    }
    assert forall|id: u64| #[trigger] c.spec_h3().v_req_respondable(id) == c.req_respondable(id) by {
        assert(c.spec_h3().v_req_state(id) == c.req_state(id));
    }
    assert forall|id: u64| #[trigger] c.spec_h3().v_req_answerable(id) == c.req_answerable(id) by {
        assert(c.spec_h3().v_req_state(id) == c.req_state(id));
    }
    assert forall|id: u64| #[trigger] c.spec_h3().v_req_body_open(id) == c.req_body_open(id) by {
        assert(c.spec_h3().v_req_state(id) == c.req_state(id));
    }
}

pub proof fn lemma_view_step(c0: H3Conn, c1: H3Conn, o0: Seq<Output>, o1: Seq<Output>)
    requires
        step(c0, c1, o0, o1),
    ensures
        v_step(c0.spec_h3(), c1.spec_h3(), o0, o1),
{
    lemma_view_acc(c0);
    lemma_view_acc(c1);
}

pub proof fn lemma_view_frame(c0: H3Conn, c1: H3Conn, x: Option<u64>)
    requires
        frame(c0, c1, x),
    ensures
        v_frame(c0.spec_h3(), c1.spec_h3(), x),
{
    lemma_view_acc(c0);
    lemma_view_acc(c1);
    let (v0, v1) = (c0.spec_h3(), c1.spec_h3());
    assert forall|y: u64| x != Some(y) implies #[trigger] v1.v_req_state(y) == v0.v_req_state(y) && v1.v_uni_known(y)
        == v0.v_uni_known(y) && v1.v_req_hist(y) == v0.v_req_hist(y) && v1.v_uni_hist(y) == v0.v_uni_hist(y) by {
        assert(c1.req_state(y) == c0.req_state(y));
    }
}

pub proof fn lemma_view_req_call(c0: H3Conn, c1: H3Conn, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        req_call(c0, c1, id, data, fin, o),
    ensures
        v_req_call(c0.spec_h3(), c1.spec_h3(), id, data, fin, o),
{
    lemma_view_acc(c0);
    lemma_view_acc(c1);
    let (v0, v1) = (c0.spec_h3(), c1.spec_h3());
    assert(v_state_before(v0, id) == state_before(c0, id));
    assert(rejected_id(c0, id) == v_rejected_id(v0, id));
    if c0.req_receiving(id) || (!c0.req_known(id) && !rejected_id(c0, id)) {
        assert(req_fed(c0, c1, id, data, fin, o));
        assert(v_req_fed(v0, v1, id, data, fin, o));
    }
}

pub proof fn lemma_view_uni_fed(c0: H3Conn, c1: H3Conn, id: u64, data: Seq<u8>, fin: bool, o: Seq<SpecOutput>)
    requires
        uni_fed(c0, c1, id, data, fin, o),
    ensures
        v_uni_fed(c0.spec_h3(), c1.spec_h3(), id, data, fin, o),
{
    lemma_view_acc(c0);
    lemma_view_acc(c1);
}

pub proof fn lemma_view_outs(c: H3Conn)
    ensures
        start_outs(c) == v_start_outs(c.spec_h3()),
        shutdown_outs(c) == v_shutdown_outs(c.spec_h3()),
{
    lemma_view_acc(c);
}

/// `on_stream_data`'s ensures, its cost aside, are `h3_step_on_stream_data` over the view.
pub proof fn lemma_view_on_stream_data(
    old: H3Conn,
    new: H3Conn,
    id: u64,
    data: &[u8],
    fin: bool,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    spent: int,
)
    requires
        H3Conn::on_stream_data_ensures_b(old, new, id, data, fin, o0, o1, spent),
    ensures
        h3_step_on_stream_data(old.spec_h3(), new.spec_h3(), id, data@, fin, o0@, o1@),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, o0@, o1@);
    lemma_view_frame(old, new, Some(id));
    if !old.closed() && id % 4 == 0 {
        lemma_view_req_call(old, new, id, data@, fin, added(o0@, o1@));
    }
    if !old.closed() && id % 4 == 2 {
        lemma_view_uni_fed(old, new, id, data@, fin, added(o0@, o1@));
    }
}

/// `on_stream_reset`'s ensures, its cost aside, are `h3_step_on_stream_reset` over the view.
pub proof fn lemma_view_on_stream_reset(
    old: H3Conn,
    new: H3Conn,
    id: u64,
    code: u64,
    unread: bool,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    spent: int,
)
    requires
        H3Conn::on_stream_reset_ensures_b(old, new, id, code, unread, o0, o1, spent),
    ensures
        h3_step_on_stream_reset(old.spec_h3(), new.spec_h3(), id, code, unread, o0@, o1@),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, o0@, o1@);
    lemma_view_frame(old, new, Some(id));
}

/// `on_stop_sending`'s ensures, its cost aside, are `h3_step_on_stop_sending` over the view.
pub proof fn lemma_view_on_stop_sending(
    old: H3Conn,
    new: H3Conn,
    id: u64,
    code: u64,
    o0: CapVec<Output>,
    o1: CapVec<Output>,
    spent: int,
)
    requires
        H3Conn::on_stop_sending_ensures_b(old, new, id, code, o0, o1, spent),
    ensures
        h3_step_on_stop_sending(old.spec_h3(), new.spec_h3(), id, code, o0@, o1@),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, o0@, o1@);
    lemma_view_frame(old, new, Some(id));
}

/// `start`'s ensures are `h3_step_start` over the view.
pub proof fn lemma_view_start(old: H3Conn, new: H3Conn, o1: Seq<Output>)
    requires
        H3Conn::start_ensures_b(old, new, o1),
    ensures
        h3_step_start(old.spec_h3(), new.spec_h3(), Seq::empty(), o1),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, Seq::empty(), o1);
    lemma_view_frame(old, new, None);
    lemma_view_outs(old);
}

/// `shutdown`'s ensures are `h3_step_shutdown` over the view.
pub proof fn lemma_view_shutdown(old: H3Conn, new: H3Conn, o1: Seq<Output>)
    requires
        H3Conn::shutdown_ensures_b(old, new, o1),
    ensures
        h3_step_shutdown(old.spec_h3(), new.spec_h3(), Seq::empty(), o1),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, Seq::empty(), o1);
    lemma_view_frame(old, new, None);
    lemma_view_outs(old);
}

/// `send_response`'s refusal clause over `H3Conn` is `allowed_h3_response_err` over the view.
pub proof fn lemma_view_resp_err(c: H3Conn, id: u64, r: SpecResponse, fin: bool)
    ensures
        (c.closed() || !c.req_answerable(id) || !valid_response_f(r, c.req_state(id)->0.is_head, fin)
            || !fits_peer(c.peer_max_field_section(), fields_size(resp_fields(r)))
            || crate::api::h3_resp_too_long(r)) ==> crate::api::allowed_h3_response_err(c.spec_h3(), id, r, fin),
{
    lemma_view_acc(c);
}

/// `send_response`'s ensures are `h3_step_send_response` over the view, and its refusal clause over `H3Conn` is
/// `allowed_h3_response_err` over the view.
pub proof fn lemma_view_send_response(
    old: H3Conn,
    new: H3Conn,
    id: u64,
    resp: &Response,
    fin: bool,
    o1: Seq<Output>,
    r: Result<(), ()>,
)
    requires
        H3Conn::send_response_ensures_b(old, new, id, resp, fin, o1, r),
    ensures
        h3_step_send_response(old.spec_h3(), new.spec_h3(), id, resp@, fin, Seq::empty(), o1, r),
        (old.closed() || !old.req_answerable(id) || !valid_response_f(resp@, old.req_state(id)->0.is_head, fin)
            || !fits_peer(old.peer_max_field_section(), fields_size(resp_fields(resp@)))
            || crate::api::h3_resp_too_long(resp@)) ==> crate::api::allowed_h3_response_err(
            old.spec_h3(),
            id,
            resp@,
            fin,
        ),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, Seq::empty(), o1);
    lemma_view_frame(old, new, Some(id));
}

/// `send_body`'s ensures are `h3_step_send_body` over the view.
pub proof fn lemma_view_send_body(
    old: H3Conn,
    new: H3Conn,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    o1: Seq<Output>,
    r: Result<(), ()>,
)
    requires
        H3Conn::send_body_ensures_b(old, new, id, data, fin, o1, r),
    ensures
        h3_step_send_body(old.spec_h3(), new.spec_h3(), id, data, fin, Seq::empty(), o1, r),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_view_step(old, new, Seq::empty(), o1);
    lemma_view_frame(old, new, Some(id));
}

/// `send_body`'s refusal clause over `H3Conn` is `allowed_h3_body_err` over the view.
pub proof fn lemma_view_body_err(c: H3Conn, id: u64, d: Seq<u8>)
    ensures
        (c.closed() || !c.req_body_open(id) || ((c.req_state(id)->0.is_head
            || c.req_state(id)->0.no_content) && d.len() > 0)
            || crate::api::h3_body_too_long(d)) ==> crate::api::allowed_h3_body_err(c.spec_h3(), id, d),
{
    lemma_view_acc(c);
}

} // verus!
