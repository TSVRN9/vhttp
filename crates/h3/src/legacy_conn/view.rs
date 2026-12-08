//! `LegacyH3Conn`'s view as `SpecH3`, the same definition as `H3Conn`'s (conn/view.rs), so that its `send_response`
//! states the acceptance clause `allowed_h3_response_err` (coordinator ruling, 2026-12-03; carryover sc-h3-legacy).
use super::*;
use crate::api_spec::h3_view::SpecH3;
#[allow(unused_imports)]
use crate::api_spec::h3_vocab::*;

verus! {

impl LegacyH3Conn {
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
            buffered: Map::new(tv(self.reqs).dom() + tv(self.unis).dom(), |id: u64| self.buffered_of(id)),
            uset: self.uset@,
            uhist: self.uhist@,
            seen: self.uni_seen(),
        }
    }
}

/// Each view accessor is the `LegacyH3Conn` accessor of the same name.
pub proof fn lemma_view_acc(c: LegacyH3Conn)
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
        forall|id: u64| #[trigger] c.spec_h3().v_req_hist(id) == c.req_hist(id),
        forall|id: u64| #[trigger] c.spec_h3().v_buffered_of(id) == c.buffered_of(id),
        forall|id: u64| #[trigger] c.spec_h3().v_uni_known(id) == c.uni_known(id),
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
    assert forall|id: u64| #[trigger] c.spec_h3().v_buffered_of(id) == c.buffered_of(id) by {
        let d = tv(c.reqs).dom() + tv(c.unis).dom();
        if d.contains(id) {
            assert(c.spec_h3().buffered.contains_key(id));
        } else {
            assert(!c.spec_h3().buffered.contains_key(id));
        }
    }
}

/// `send_response`'s refusal clause over `LegacyH3Conn` is `allowed_h3_response_err` over the view.
pub proof fn lemma_view_resp_err(c: LegacyH3Conn, id: u64, r: SpecResponse)
    ensures
        (c.closed() || !c.req_respondable(id) || !valid_response(r, c.req_state(id)->0.is_head)
            || !fits_peer(c.peer_max_field_section(), fields_size(resp_fields(r)))
            || crate::api::h3_resp_too_long(r)) ==> crate::api::allowed_h3_response_err(c.spec_h3(), id, r, true),
{
    lemma_view_acc(c);
}

} // verus!
