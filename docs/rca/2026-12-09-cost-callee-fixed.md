# QuicServerApi's call cost below its callees' fixed terms (2026-12-09, QS-G)

- **Defect**: `quictls::api::c_qs_unit` was 0x8000_0000 (2^31), so `x_qs_call(n) <= 2,149,122,048` and
  `x_qs_bytes(0, n) <= 2,182,676,480`. The `H3ServerApi` calls a `QuicServerApi` method must make have fixed terms
  above that: `x_h3s_pump(0, n)` holds `c_h3s_byte * (B_PUMP + 1)` = 4,296,015,872, and `crypto_drop`,
  `discard_closed` and `backlog_step` each require `x_h3s_bytes(B_PUMP, n)` of the same size. So `on_timeout`
  (`S::on_timeout` requires 4,312,997,888), `retire` (`discard_closed` plus `crypto_drop`, 8,609,013,760) and
  `receive` on a short datagram (settle's pump, below about 193 bytes) could not meet their callees' requires: no
  `QuicServerG` body could have been written against the frozen trait. TLS's output is a second gap of the same kind:
  every `Send` event of `on_crypto` goes to `S::crypto_write` at `x_h3s_bytes(len)`, and no `TlsApi` clause bounded the
  bytes of one call (a certificate chain is up to 64 KiB, 68,729,016,320 for one write).
- **Escape**: `compose.rs::lemma_qs_cost_covers` (Task 23's catch for C23) prices each callee at unit data
  (`x_h3s_bytes(1, mem_h3s())`) times `QS_CALLS`. It never names a callee whose requires carries a fixed data term
  (`B_PUMP`, a TLS flight), so the composition held on paper while the methods' real call lists did not fit.
- **Class**: C23 CONTRACT CONSTANT DOES NOT COMPOSE.
- **Fix** (coordinator ruling QSG-R2, 2026-12-09): `c_qs_unit` = 0x20_0000_0000 (2^37), which covers the `B_PUMP`
  terms and eight TLS calls; TLS's send bytes bounded per level (`tls_send_bytes <= if level is Initial
  { TLS_SEND_MAX } else { 0 }`, TLS-IMPL). 2^38 was the first proposal; it broke the shell's backlog unit
  (`x_qs_one(pump_bytes)` plus eight extras = 5.45e12 > `x_unit` = 2^42 = 4.40e12). At 2^37 the backlog unit is
  4.21e12 and the datagram unit 1.7e12, both within `x_unit`; shell/cost.rs's literal asserts restate the new value.
- **Catch**: a per-method cost ledger, proved: `quictls/src/qsg/cost.rs` has one lemma per `QuicServerApi` method
  (`lemma_ledger_transmit`, `_timeout`, `_reset`, `_respond`, `_body`, `_cids`, `_getters`) stating that the sum of
  the requires of the calls that method's body makes, at their envelopes, is within the trait's bound for it. Each body
  calls its ledger lemma to discharge its callees' requires, so a constant lowered below a callee's fixed term fails the
  proof of the method that makes the call, not a review. `lemma_qs_cost_covers` stays as the per-unit envelope.
