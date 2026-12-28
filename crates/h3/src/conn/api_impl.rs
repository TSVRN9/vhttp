//! `impl H3Api for H3Conn` (F-H3 H3-C): the view is `spec_h3`, `wf` the connection's, `mem_len` its tables'
//! entries and machines (`conn/mem.rs`). Each method is the `_b` entry point into a fresh output buffer: its
//! ensures carried to the view by the bridges in `conn/view.rs`, P6 by `api_spec/h3_codes.rs`, its cost by the
//! table height against `mem_len` (`api_spec/h3_height.rs`).
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::*;
use crate::api::*;
#[allow(unused_imports)]
use crate::api_spec::h3_codes::*;
#[allow(unused_imports)]
use crate::api_spec::h3_wlen::*;
#[allow(unused_imports)]
use crate::api_spec::h3_wtgt::*;
#[allow(unused_imports)]
use crate::api_spec::h3_glue::*;
#[allow(unused_imports)]
use crate::api_spec::h3_must::*;
#[allow(unused_imports)]
use crate::api_spec::h3_refused::*;
#[allow(unused_imports)]
use crate::api_spec::h3_limit::*;
use crate::api_spec::h3_verb::*;
#[allow(unused_imports)]
use crate::api_spec::h3_heads::*;
#[allow(unused_imports)]
use crate::api_spec::h3_height::*;
use crate::api_spec::h3_view::SpecH3;
use byteq::budget::{tick, Budget};

verus! {

/// A call's table charge fits the trait's level term: `c_map()` per level of a table whose height is logarithmic in the
/// streams it holds (`lemma_ht_of`), at most `mem_len` of them.
proof fn lemma_level(c: H3Conn, id: u64)
    requires
        c.wf(),
    ensures
        c_map() * (ht_of(c, id) + 1) <= c_h3_level() * (cost_log2(c.mem_len()) + 1),
{
    c.lemma_mem();
    lemma_load_ok(c);
    lemma_ht_of(c, id);
    lemma_h_log(ht_of(c, id), tracked_of(c, id));
    lemma_h_cost(ht_of(c, id), tracked_of(c, id), c_map(), c.mem_len());
}

/// A drain step's charge on either table fits the trait's call cost.
proof fn lemma_drain_cost(c: H3Conn)
    requires
        c.wf(),
    ensures
        c_h3_drain(ht(c.reqs)) <= x_h3_call(c.mem_len()),
        c_h3_drain(ht(c.unis)) <= x_h3_call(c.mem_len()),
{
    c.lemma_mem();
    lemma_tables_open(c.reqs, c.unis, c.rhist@, c.uhist@, c.rstate@, c.uset@);
    lemma_ht_cost(c.unis, c_map(), c.mem_len());
    lemma_ht_cost(c.reqs, c_map(), c.mem_len());
    lemma_h3_cost_values();
    assert(c_req_drop() + uni_tok::c_uni_drop() + 1 <= c_h3_unit()) by {
        reveal_with_fuel(c_req_drop, 1);
    }
}

/// An input call's cost on `d` bytes, with its output buffer, fits the trait's.
proof fn lemma_in_cost(c: H3Conn, id: u64, d: nat)
    requires
        c.wf(),
    ensures
        1 + MAX_OUTS + x_in(d, ht_of(c, id)) <= x_h3_stream_data(d, c.mem_len()),
        1 + MAX_OUTS + x_in(0, ht_of(c, id)) <= x_h3_call(c.mem_len()),
{
    lemma_level(c, id);
    lemma_h3_cost_values();
}

/// The stream tables' invariant over the view (`h3_inv`): `req_entry_ok`'s keys and forget rule, and the uni keys.
pub proof fn lemma_h3_inv(c: H3Conn)
    requires
        c.wf(),
    ensures
        h3_inv(c.spec_h3()),
{
    lemma_view_acc(c);
    lemma_tables_open(c.reqs, c.unis, c.rhist@, c.uhist@, c.rstate@, c.uset@);
    assert forall|x: u64|
        (c.spec_h3().v_req_known(x) ==> x % 4 == 0 && !(c.spec_h3().v_req_state(x)->0.fin_seen
            && !c.spec_h3().v_req_state(x)->0.send_open)) && (c.spec_h3().v_req_receiving(x)
            ==> !c.spec_h3().v_req_state(x)->0.fin_seen) && (c.spec_h3().v_uni_known(x) ==> x % 4 == 2) by {
        lemma_req_get(tv(c.reqs), c.rhist@, c.rstate@, x);
        lemma_uni_get(tv(c.unis), c.uhist@, c.uset@, x);
        if c.spec_h3().v_req_known(x) {
            assert(c.req_known(x));
            assert(c.spec_h3().v_req_state(x) == c.req_state(x));
        }
        assert(c.spec_h3().v_req_state(x) == c.req_state(x));
    }
}

/// Our control stream as the peer reads it, and our GOAWAYs (`h3_ctrl_ok`): the connection's invariant (`theorem_wf`)
/// through the decoders (`theorem_ctrl_preamble`, `theorem_goaway_roundtrip`).
pub proof fn lemma_ctrl_ok(c: H3Conn)
    requires
        c.wf(),
    ensures
        h3_ctrl_ok(c.spec_h3()),
{
    reveal(h3_ctrl_ok);
    lemma_view_acc(c);
    H3Conn::theorem_wf(c);
    assert forall|i: int| 0 <= i < c.goaways().len() implies rfc_frame_payload(
        FRAME_GOAWAY,
        spec_varint(#[trigger] c.goaways()[i]),
    ) == Ok::<SpecFrame, u64>(SpecFrame::Goaway(c.goaways()[i])) by {
        theorem_goaway_roundtrip(c.goaways()[i]);
    }
    if c.ctrl_bytes().len() > 0 {
        lemma_settings_first(goaway_frames(c.goaways()));
    } else {
        assert(c.ctrl_bytes() =~= Seq::<u8>::empty());
    }
}

/// Whatever follows `ctrl_preamble`, the peer reads the control stream type and then our SETTINGS.
proof fn lemma_settings_first(t: Seq<u8>)
    ensures
        h3_settings_first(ctrl_preamble() + t),
{
    let p = ctrl_preamble();
    let len = spec_pairs_bytes(our_settings()).len();
    let h = spec_frame_header_bytes(FRAME_SETTINGS, len as u64).len();
    lemma_settings_bounds();
    theorem_ctrl_preamble();
    lemma_decode_prefix(p, t);
    assert((p + t).skip(1) =~= p.skip(1) + t);
    crate::request::lemma_header_extend(p.skip(1), t);
    assert((p + t).skip(1).subrange(h as int, (h + len) as int) =~= p.skip(1).skip(h as int));
}

/// `h3_kept` for `on_stream_data`, from `H3Conn`'s own ensures (ruling H34F-R16).
proof fn lemma_kept_data(old: H3Conn, new: H3Conn, id: u64, data: &[u8], fin: bool, o0: CapVec<Output>, o1: CapVec<Output>)
    requires
        old.wf(),
        H3Conn::on_stream_data_ensures_b(old, new, id, data, fin, o0, o1, 0),
    ensures
        h3_kept(old.spec_h3(), new.spec_h3(), id, fin),
        h3_fed_kept(old.spec_h3(), new.spec_h3(), id, fin),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    lemma_h3_inv(old);
    assert forall|y: u64|
        old.spec_h3().v_req_known(y) && !(#[trigger] new.spec_h3().v_req_known(y)) && !new.spec_h3().v_closed()
            implies y == id && (fin || old.spec_h3().v_req_state(y)->0.fin_seen) by {
        if y != id {
            assert(new.req_state(y) == old.req_state(y));
        }
    }
}

/// `h3_kept` for `on_stop_sending`, from `H3Conn`'s own ensures (ruling H34F-R16).
proof fn lemma_kept_stop(old: H3Conn, new: H3Conn, id: u64, code: u64, o0: CapVec<Output>, o1: CapVec<Output>)
    requires
        H3Conn::on_stop_sending_ensures_b(old, new, id, code, o0, o1, 0),
    ensures
        h3_kept(old.spec_h3(), new.spec_h3(), id, false),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    assert forall|y: u64|
        old.spec_h3().v_req_known(y) && !(#[trigger] new.spec_h3().v_req_known(y)) && !new.spec_h3().v_closed()
            implies y == id && old.spec_h3().v_req_state(y)->0.fin_seen by {
        if y != id {
            assert(new.req_state(y) == old.req_state(y));
        }
    }
}

/// `h3_kept` for `send_response` and `send_body` (ruling H34F-R20): the frame keeps every other stream, and the stream
/// itself is forgotten only once its FIN was seen (`end_send_b`).
proof fn lemma_kept_send(old: H3Conn, new: H3Conn, id: u64)
    requires
        frame(old, new, Some(id)),
        old.req_known(id) && !new.req_known(id) ==> old.req_state(id)->0.fin_seen,
    ensures
        h3_kept(old.spec_h3(), new.spec_h3(), id, false),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    assert forall|y: u64|
        old.spec_h3().v_req_known(y) && !(#[trigger] new.spec_h3().v_req_known(y)) && !new.spec_h3().v_closed()
            implies y == id && old.spec_h3().v_req_state(y)->0.fin_seen by {
        if y != id {
            assert(new.req_state(y) == old.req_state(y));
        }
    }
}

/// `h3_seen_ok` for a call that names stream `id` and moves no unidirectional stream.
proof fn lemma_seen_same(old: H3Conn, new: H3Conn, id: u64)
    requires
        h3_seen_ok(old.spec_h3()),
        frame(old, new, Some(id)),
        uni_kept(old, new, id),
        old.closed() ==> new.closed(),
        new.uni_seen() == old.uni_seen(),
        h3_lim_ok(old.spec_h3()),
        new.peer_max_field_section() == old.peer_max_field_section(),
    ensures
        h3_seen_ok(new.spec_h3()),
        h3_lim_ok(new.spec_h3()),
{
    lemma_view_acc(old);
    lemma_view_acc(new);
    let (v0, v1) = (old.spec_h3(), new.spec_h3());
    assert forall|y: u64|
        (#[trigger] v1.v_uni_known(y) <==> v0.v_uni_known(y)) && v1.v_uni_hist(y) == v0.v_uni_hist(y) by {
        assert(v1.v_uni_known(y) == new.uni_known(y) && v0.v_uni_known(y) == old.uni_known(y));
        assert(v1.v_uni_hist(y) == new.uni_hist(y) && v0.v_uni_hist(y) == old.uni_hist(y));
        assert(y != id ==> new.uni_known(y) == old.uni_known(y));
    }
    assert forall|y: u64| #[trigger]
        v0.v_uni_known(y) implies v1.v_uni_known(y) by {}
    lemma_seen_kept(v0, v1);
    lemma_lim_kept(v0, v1);
}

impl H3Api for H3Conn {
    open spec fn view(&self) -> SpecH3 {
        self.spec_h3()
    }

    /// The connection's invariant, and the critical streams seen are those the peer's bytes opened (C8).
    open spec fn wf(&self) -> bool {
        H3Conn::wf(self) && h3_seen_ok(self.spec_h3()) && h3_lim_ok(self.spec_h3()) && h3_verb_ok(self.spec_h3())
    }

    open spec fn mem_len(&self) -> nat {
        H3Conn::mem_len(self)
    }

    proof fn lemma_wf(&self) {
        self.lemma_mem();
        lemma_h3_inv(*self);
        lemma_ctrl_ok(*self);
        lemma_load_ok(*self);
        lemma_view_eq(*self);
    }

    fn drain_step(&mut self, Tracked(b): Tracked<&mut Budget>) {
        proof {
            lemma_drain_cost(*self);
        }
        self.drain_step_b(Tracked(b));
        proof {
            lemma_seen_kept(old(self).spec_h3(), self.spec_h3());
            lemma_lim_kept(old(self).spec_h3(), self.spec_h3());
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
        }
    }

    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof {
            lemma_view_eq(*self);
            lemma_h3_cost_values();
        }
        self.is_droppable_b(Tracked(b))
    }

    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>) {
        proof {
            lemma_view_eq(self);
            lemma_h3_cost_values();
        }
        self.drop_empty_b(Tracked(b));
    }

    fn new(Tracked(b): Tracked<&mut Budget>) -> (r: Self) {
        proof {
            lemma_h3_cost_values();
        }
        // The connection's own struct; its tables start empty (no allocation).
        tick(Tracked(b), 1);
        let r = H3Conn::fresh();
        proof {
            lemma_view_acc(r);
            lemma_seen_fresh(r.spec_h3());
            lemma_lim_fresh(r.spec_h3());
            lemma_verb_fresh(r.spec_h3());
        }
        r
    }

    fn start(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>) {
        proof {
            lemma_h3_cost_values();
        }
        let r = self.start_b(Tracked(b));
        proof {
            lemma_view_start(*old(self), *self, r@);
            lemma_seen_kept(old(self).spec_h3(), self.spec_h3());
            lemma_lim_kept(old(self).spec_h3(), self.spec_h3());
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
            lemma_p6_start(old(self).spec_h3(), self.spec_h3(), r@);
            lemma_wlen_start(old(self).spec_h3(), self.spec_h3(), r@);
            lemma_wnew_start(old(self).spec_h3(), self.spec_h3(), r@);
        }
        r
    }

    fn shutdown(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>) {
        proof {
            lemma_h3_cost_values();
        }
        let r = self.shutdown_b(Tracked(b));
        proof {
            lemma_view_shutdown(*old(self), *self, r@);
            lemma_seen_kept(old(self).spec_h3(), self.spec_h3());
            lemma_lim_kept(old(self).spec_h3(), self.spec_h3());
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
            lemma_p6_shutdown(old(self).spec_h3(), self.spec_h3(), r@);
            lemma_wlen_shutdown(old(self).spec_h3(), self.spec_h3(), r@);
        }
        r
    }

    fn on_stream_data(&mut self, stream_id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r:
        CapVec<Output>) {
        proof {
            lemma_in_cost(*self, stream_id, data@.len() as nat);
            lemma_view_acc(*self);
        }
        // The output buffer, made at its final length (ruling R8).
        let ghost ask0 = *b;
        tick(Tracked(b), 1);
        tick(Tracked(b), MAX_OUTS as u64);
        let mut out: CapVec<Output> = CapVec::new(MAX_OUTS);
        proof {
            lemma_ask_sizes();
            Budget::ask_slots(b, ask0, MAX_OUTS as nat, slot_bytes::<Output>());
            lemma_out_slot();
        }
        let ghost o0 = out;
        self.on_stream_data_b(stream_id, data, fin, &mut out, Tracked(b));
        proof {
            lemma_view_on_stream_data(*old(self), *self, stream_id, data, fin, o0, out, 0);
            lemma_must_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_refused_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_h3_inv(*old(self));
            lemma_h3_inv(*self);
            lemma_seen_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_lim_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_verb_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_p6_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_wlen_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_wnew_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_rs_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
            lemma_kept_data(*old(self), *self, stream_id, data, fin, o0, out);
            lemma_heads_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
        }
        out
    }

    fn on_stream_reset(&mut self, stream_id: u64, code: u64, unread: bool, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>) {
        proof {
            lemma_in_cost(*self, stream_id, 0);
        }
        // The output buffer, made at its final length (ruling R8).
        let ghost ask0 = *b;
        tick(Tracked(b), 1);
        tick(Tracked(b), MAX_OUTS as u64);
        let mut out: CapVec<Output> = CapVec::new(MAX_OUTS);
        proof {
            lemma_ask_sizes();
            Budget::ask_slots(b, ask0, MAX_OUTS as nat, slot_bytes::<Output>());
            lemma_out_slot();
        }
        let ghost o0 = out;
        self.on_stream_reset_b(stream_id, code, unread, &mut out, Tracked(b));
        proof {
            lemma_view_on_stream_reset(*old(self), *self, stream_id, code, unread, o0, out, 0);
            lemma_h3_inv(*old(self));
            lemma_h3_inv(*self);
            lemma_added_empty(out@);
            lemma_seen_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, unread, out@);
            lemma_lim_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, unread, out@);
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
            lemma_p6_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, unread, out@);
            lemma_wlen_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, unread, out@);
            lemma_wnew_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, unread, out@);
            lemma_rs_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, unread, out@);
        }
        out
    }

    fn on_stop_sending(&mut self, stream_id: u64, code: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>) {
        proof {
            lemma_in_cost(*self, stream_id, 0);
        }
        // The output buffer, made at its final length (ruling R8).
        let ghost ask0 = *b;
        tick(Tracked(b), 1);
        tick(Tracked(b), MAX_OUTS as u64);
        let mut out: CapVec<Output> = CapVec::new(MAX_OUTS);
        proof {
            lemma_ask_sizes();
            Budget::ask_slots(b, ask0, MAX_OUTS as nat, slot_bytes::<Output>());
            lemma_out_slot();
        }
        let ghost o0 = out;
        self.on_stop_sending_b(stream_id, code, &mut out, Tracked(b));
        proof {
            lemma_view_on_stop_sending(*old(self), *self, stream_id, code, o0, out, 0);
            lemma_seen_same(*old(self), *self, stream_id);
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
            lemma_p6_on_stop_sending(old(self).spec_h3(), self.spec_h3(), stream_id, code, out@);
            lemma_wlen_on_stop_sending(old(self).spec_h3(), self.spec_h3(), stream_id, code, out@);
            lemma_wnew_on_stop_sending(old(self).spec_h3(), self.spec_h3(), stream_id, code, out@);
            lemma_rs_on_stop_sending(old(self).spec_h3(), self.spec_h3(), stream_id, code, out@);
            lemma_kept_stop(*old(self), *self, stream_id, code, o0, out);
        }
        out
    }

    fn answerable(&self, stream_id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof {
            lemma_tbl_sizes();
        }
        proof {
            self.lemma_mem();
            lemma_tables_open(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_ht_log(self.reqs);
            lemma_cost_log2_mono(seq(self.reqs).len(), self.mem_len());
            lemma_h3_cost_values();
            lemma_view_acc(*self);
            lemma_req_get(tv(self.reqs), self.rhist@, self.rstate@, stream_id);
            let l = cost_log2(self.mem_len());
            assert(1 * (ht(self.reqs) + 1) + 1 <= x_h3_call(self.mem_len())) by (nonlinear_arith)
                requires
                    ht(self.reqs) <= 2 * cost_log2(seq(self.reqs).len()) + 3,
                    cost_log2(seq(self.reqs).len()) <= l,
                    x_h3_call(self.mem_len()) == 0x4000 + 0x100 * (l + 1),
            ;
        }
        match tbl_get_b(&self.reqs, stream_id, Tracked(b)) {
            Some(e) => e.head && e.send_open && !e.resp_open,
            None => false,
        }
    }

    fn tracked(&self, stream_id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof {
            lemma_tbl_sizes();
        }
        proof {
            self.lemma_mem();
            lemma_tables_open(self.reqs, self.unis, self.rhist@, self.uhist@, self.rstate@, self.uset@);
            lemma_ht_log(self.reqs);
            lemma_ht_log(self.unis);
            lemma_cost_log2_mono(seq(self.reqs).len(), self.mem_len());
            lemma_cost_log2_mono(seq(self.unis).len(), self.mem_len());
            lemma_h3_cost_values();
            lemma_view_acc(*self);
            lemma_req_get(tv(self.reqs), self.rhist@, self.rstate@, stream_id);
            lemma_uni_get(tv(self.unis), self.uhist@, self.uset@, stream_id);
            let l = cost_log2(self.mem_len());
            assert(1 * (ht(self.reqs) + 1) + 1 * (ht(self.unis) + 1) + 2 <= x_h3_call(self.mem_len())) by (nonlinear_arith)
                requires
                    ht(self.reqs) <= 2 * cost_log2(seq(self.reqs).len()) + 3,
                    ht(self.unis) <= 2 * cost_log2(seq(self.unis).len()) + 3,
                    cost_log2(seq(self.reqs).len()) <= l,
                    cost_log2(seq(self.unis).len()) <= l,
                    x_h3_call(self.mem_len()) == 0x4000 + 0x100 * (l + 1),
            ;
        }
        let a = tbl_get_b(&self.reqs, stream_id, Tracked(b)).is_some();
        let c = tbl_get_b(&self.unis, stream_id, Tracked(b)).is_some();
        a || c
    }

    fn send_response(&mut self, stream_id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            // The trait's acceptance clause, restated where the refusal is made (rule 5).
            r.0 is Err ==> allowed_h3_response_err(old(self).view(), stream_id, resp@, fin),
    {
        proof {
            lemma_level(*self, stream_id);
            lemma_h3_cost_values();
            lemma_resp_fields_size(resp@);
            assert(c_resp() * (fields_size(resp_fields(resp@)) + resp@.body.len() + 1) <= c_h3_byte() * (
            fields_size(resp_fields(resp@)) as nat + resp@.body.len() + 1)) by (nonlinear_arith)
                requires
                    c_resp() <= c_h3_byte(),
                    fields_size(resp_fields(resp@)) >= 0,
            ;
        }
        let r = self.send_response_b(stream_id, resp, fin, Tracked(b));
        proof {
            lemma_view_send_response(*old(self), *self, stream_id, resp, fin, r.1@, r.0);
            lemma_seen_same(*old(self), *self, stream_id);
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
            lemma_p6_send_response(old(self).spec_h3(), self.spec_h3(), stream_id, resp@, fin, r.1@, r.0);
            lemma_wlen_send_response(old(self).spec_h3(), self.spec_h3(), stream_id, resp@, fin, r.1@, r.0);
            lemma_kept_send(*old(self), *self, stream_id);
        }
        r
    }

    fn send_body(&mut self, stream_id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            r.0 is Err ==> allowed_h3_body_err(old(self).view(), stream_id, data@),
    {
        proof {
            lemma_level(*self, stream_id);
            lemma_h3_cost_values();
            assert(c_wb(data@.len()) <= c_h3_byte() * (data@.len() + 1)) by (nonlinear_arith)
                requires
                    c_h3_byte() == 0x100,
                    c_wb(data@.len()) == 2 * data@.len() + 80,
            ;
        }
        let r = self.send_body_b(stream_id, data, fin, Tracked(b));
        proof {
            lemma_view_send_body(*old(self), *self, stream_id, data@, fin, r.1@, r.0);
            lemma_seen_same(*old(self), *self, stream_id);
            lemma_verb_kept(old(self).spec_h3(), self.spec_h3());
            lemma_view_body_err(*old(self), stream_id, data@);
            lemma_p6_send_body(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, r.1@, r.0);
            lemma_wlen_send_body(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, r.1@, r.0);
            lemma_kept_send(*old(self), *self, stream_id);
        }
        r
    }
}

} // verus!
