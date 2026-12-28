# cl-h3holes-echo: row rt4-rejected-echo (WIP, no source changed yet)

Read so far, from c71e8bb66; nothing here is proved or run.

- The echo: `quic::streams::recv` (two calls, exec and `_b`) hands the client's code to `SendStream::on_stop_sending`/`on_stop_sending_b`, whose ensures say the reset has it.
- Plan: `SendStream` keeps its contract (it resets with the code it is given). The choice of code goes in one named spec fn with an exec twin, e.g. `stop_reset_code(code)`:
  H3_REQUEST_CANCELLED for H3_REQUEST_REJECTED, else `code`, citing RFC 9000 §3.5 (any application error code may be used) and RFC 9114 §4.1.1. The callers in `streams::recv` pass it.
- Left to change with it: the specs that say the reset copies the code (`conn::streams_move` and what it uses, `api_spec::conn_vocab::critic` near line 286, `api_spec::conn_rx`),
  `h3s_whyrun::reset_reason` (first disjunct), `master::frame_ok` (ResetStream arm, `times_in(g, StopSending ..)`). Each takes the copy of other codes, and H3_REQUEST_CANCELLED for a STOP_SENDING(H3_REQUEST_REJECTED), nothing more.
- Then: `critic::asked::lemma_rejected_after_reply` to a `_rejects` (and its call in `critic/mod.rs`), the premises about STOP_SENDING in `critic::clauses` and `lemma_reset_reason_rejects`,
  a test, the RCA in docs/rca/, the row closed.
