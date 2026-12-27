//! What CRYPTO frames carry over a run (RFC 9001 §4.1.3, RFC 9000 §19.6): `api_spec::crypto_log::log_crypto` on the
//! connection's view, as the glue's packet log uses it.
use super::*;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;

verus! {

/// Every CRYPTO frame the connection ever sent carries bytes TLS wrote for the packet's own level, at their offsets: data
/// of an earlier level is retransmitted at that level only (RFC 9001 §4, §4.9), whatever keys TLS has given since.
pub open spec fn crypto_carried(v: SpecConn) -> bool {
    log_crypto(v.out_log, v.tls_out)
}

/// `crypto_carried` over a step. Transitive by its form.
pub open spec fn crypto_step(o: SpecConn, n: SpecConn) -> bool {
    crypto_carried(o) ==> crypto_carried(n)
}

impl Connection {
    /// `wf` holds the log to it (`wf_written`).
    pub(super) proof fn lemma_crypto_step(o: Connection, c: Connection)
        requires
            c.wf(),
        ensures
            crypto_step(o.view_spec(), c.view_spec()),
    {
        reveal(parts::wf_written);
        assert(c.wf_written());
    }

    /// TLS wrote nothing between `o` and `self`, and what of it counts as acknowledged was, if so it was at `o` (`conn_crypt`).
    pub(super) open(super) spec fn written_same(&self, o: Connection) -> bool {
        &&& self.ctx_i.all_written() == o.ctx_i.all_written()
        &&& self.ctx_h.all_written() == o.ctx_h.all_written()
        &&& self.tls_out() == o.tls_out()
        &&& crypt(o.ctx_i, o.ctx_h, o.ld_run()) ==> crypt(self.ctx_i, self.ctx_h, self.ld_run())
    }
}

} // verus!
