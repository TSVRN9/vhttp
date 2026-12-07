//! `impl H3Api for H3Conn` (F-H3 H3-C): the view is `spec_h3`, `wf` the connection's, `mem_len` its tables'
//! entries and machines (`conn/mem.rs`). Each method is the `_b` entry point into a fresh output buffer: its
//! ensures carried to the view by the bridges in `conn/view.rs`, P6 by `api_spec/h3_codes.rs`, its cost by the
//! table height against `mem_len` (`api_spec/h3_height.rs`).
use super::*;
use crate::api::*;
#[allow(unused_imports)]
use crate::api_spec::h3_codes::*;
#[allow(unused_imports)]
use crate::api_spec::h3_height::*;
use crate::api_spec::h3_view::SpecH3;
use byteq::budget::{tick, Budget};

verus! {

/// A call's table charge fits the trait's level term: `c_map()` per level of a table of at most `mem_len` entries.
proof fn lemma_level(c: H3Conn, id: u64)
    requires
        c.wf(),
    ensures
        c_map() * (ht_of(c, id) + 1) <= c_h3_level() * (cost_log2(c.mem_len()) + 1),
{
    c.lemma_mem();
    lemma_tables_open(c.reqs, c.unis, c.rhist@, c.uhist@, c.rstate@, c.uset@);
    if id % 4 == 2 {
        lemma_ht_cost(c.unis, c_map(), c.mem_len());
    } else {
        lemma_ht_cost(c.reqs, c_map(), c.mem_len());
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

impl H3Api for H3Conn {
    open spec fn view(&self) -> SpecH3 {
        self.spec_h3()
    }

    open spec fn wf(&self) -> bool {
        H3Conn::wf(self)
    }

    open spec fn mem_len(&self) -> nat {
        H3Conn::mem_len(self)
    }

    proof fn lemma_wf(&self) {
        self.lemma_mem();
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
            lemma_p6_start(old(self).spec_h3(), self.spec_h3(), r@);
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
            lemma_p6_shutdown(old(self).spec_h3(), self.spec_h3(), r@);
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
        tick(Tracked(b), 1);
        tick(Tracked(b), MAX_OUTS as u64);
        let mut out: CapVec<Output> = CapVec::new(MAX_OUTS);
        let ghost o0 = out;
        self.on_stream_data_b(stream_id, data, fin, &mut out, Tracked(b));
        proof {
            lemma_view_on_stream_data(*old(self), *self, stream_id, data, fin, o0, out, 0);
            lemma_p6_on_stream_data(old(self).spec_h3(), self.spec_h3(), stream_id, data@, fin, out@);
        }
        out
    }

    fn on_stream_reset(&mut self, stream_id: u64, code: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>) {
        proof {
            lemma_in_cost(*self, stream_id, 0);
        }
        // The output buffer, made at its final length (ruling R8).
        tick(Tracked(b), 1);
        tick(Tracked(b), MAX_OUTS as u64);
        let mut out: CapVec<Output> = CapVec::new(MAX_OUTS);
        let ghost o0 = out;
        self.on_stream_reset_b(stream_id, code, &mut out, Tracked(b));
        proof {
            lemma_view_on_stream_reset(*old(self), *self, stream_id, code, o0, out, 0);
            lemma_p6_on_stream_reset(old(self).spec_h3(), self.spec_h3(), stream_id, code, out@);
        }
        out
    }

    fn on_stop_sending(&mut self, stream_id: u64, code: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>) {
        proof {
            lemma_in_cost(*self, stream_id, 0);
        }
        // The output buffer, made at its final length (ruling R8).
        tick(Tracked(b), 1);
        tick(Tracked(b), MAX_OUTS as u64);
        let mut out: CapVec<Output> = CapVec::new(MAX_OUTS);
        let ghost o0 = out;
        self.on_stop_sending_b(stream_id, code, &mut out, Tracked(b));
        proof {
            lemma_view_on_stop_sending(*old(self), *self, stream_id, code, o0, out, 0);
            lemma_p6_on_stop_sending(old(self).spec_h3(), self.spec_h3(), stream_id, code, out@);
        }
        out
    }

    fn send_response(&mut self, stream_id: u64, resp: &Response, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        ensures
            // The trait's acceptance clause, restated where the refusal is made (rule 5).
            r.0 is Err ==> allowed_h3_response_err(old(self).view(), stream_id, resp@),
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
        let r = self.send_response_b(stream_id, resp, Tracked(b));
        proof {
            lemma_view_send_response(*old(self), *self, stream_id, resp, r.1@, r.0);
            lemma_p6_send_response(old(self).spec_h3(), self.spec_h3(), stream_id, resp@, r.1@, r.0);
        }
        r
    }
}

} // verus!
