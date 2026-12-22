# The burst limit was never reset, so a connection sent 12,000 bytes and stopped (2026-12-22)

- **Defect** (fixed, carryover `rca-burst-never-reset`): `burst_sent` grows by every non-probe packet in flight and
  `window_room` leaves `BURST - burst_sent` (12,000 bytes, RFC 9002 §7.7). `RecoveryApi::burst_reset` was documented as
  "an input call (`on_datagram`, `on_timeout`) opens a new burst allowance", and nothing outside `recovery` called it. The
  limit meant for one burst was a limit on the connection's life. Once it was spent and all was acknowledged, nothing was
  in flight, so no PTO was armed and no probe (exempt from the limit) went out either: a longer response stopped part-way,
  and the client waited for the idle timeout.
- **Escape**: two statements were missing.
  1. No `ensures` of the composed step named the reset. `send_room_spec` stated the gate, `rec_step_burst_reset` the
     reset, and `conn_step_poll_transmit` allowed None when the window has no room; that the connection makes the call was
     a sentence in a doc comment.
  2. No liveness statement covered the gate. `next_timeout_ok` armed the timers of what is in flight, and nothing said
     that something is in flight when the burst limit is what holds data back.

  Nor did a gate or a test help: `tools/proof_callers.py` lists uncalled proof fns, not uncalled exec trait methods, and
  no test of the composed server sent more than one window (the helpers for it had no caller).
- **Class**: C9 COMPOSITION GAP: each contract proved, a step the caller owes left to prose.
- **Fix** (docs/design/burst-allowance.md): a recorded packet and a due timer each open a new allowance.
  `conn_step_on_datagram` states it exactly (`rx_burst_step`: 0 if a packet was recorded, else unchanged), and
  `conn_step_on_timeout` too (`burst_timed`: 0 if a timer was due, else unchanged), so a dropped call and a reset too many
  both fail the proof. The gate's liveness is an invariant of `ConnApi::wf` (`burst_live`: no room under the limit, so a
  record is in flight), and `next_timeout_ok` gives the armed timer (`burst_armed`).
- **Catch**: the two clauses and the invariant (proof); `response_longer_than_one_burst` and `response_of_one_mebibyte`
  (crates/quic/tests/h3_server_g.rs); for the class, `scripts/exec-callers.sh`.

## The class: exec trait methods with no caller

`python3 -I tools/exec_callers.py . --print` on this branch, over quic, quictls, h3, shell and the other crates. Before
the fix it also printed `quic::RecoveryApi::burst_reset`.

| method | file:line | owed? |
|---|---|---|
| `RecoveryApi::set_app_limited` | crates/quic/src/api/recovery.rs:1212 | yes, by quic::conn: the window grows while underutilized (RFC 9002 §7.8). Fixed (cl-ptoloss, owed-app-limited): `mark_limited_b` calls it when a poll sends nothing |
| `PathEvictApi::evict_for_new` | crates/quic/src/api/p10a.rs:148 | yes, by quic::conn. Row `sc-cf-path-evict` |
| `PollMeasureApi::poll_transmit_measured` | deleted (was crates/quic/src/api/p10a.rs) | no: `ConnApi::poll_transmit` states the measure's decrease (`conn_step_poll_transmit`) and `lemma_poll_bound` its bound, and the shell's loop reads both |
| `AdmissionApi::retry` | crates/quic/src/api/p10a.rs:111 | yes, by the shell. Row `bind-retry` |
| `Io::log` | crates/shell/src/io.rs:36 | yes, by the shell. Row `aud-prod` |
| `KeyPhaseApi::on_auth_failures` | crates/quic/src/api/p4d.rs:164 | no: quictls counts long-header failures in `failed_lh`, which outlives the key phase, and adds it to the limit (`rx_over`, RFC 9001 §6.6) |
| `ConnApi::on_tls_alert`, `H3ServerApi::on_tls_alert` | crates/quic/src/api/conn.rs:450, crates/quic/src/h3_server_api.rs:727 | no: quictls closes with the alert's code through `close` (`tls_failed`, RFC 9001 §4.8) |
| `RecoveryApi::on_discard` | crates/quic/src/api/recovery.rs:1267 | no: quic::conn discards through `RecSpaces::discard_b`, the same `rec_step_discard` |
| `RecoveryApi::drop_probe` | crates/quic/src/api/recovery.rs:1190 | no: an owed probe waits until it fits (`probes_out`), and a discard drops its space's |
| `RecoveryApi::ack_only_clear` | crates/quic/src/api/recovery.rs:1130 | no: quic::conn records no ACK-only packet, so the slot is never filled |
| `RecoveryApi::probe_ok`, `pto_period` | crates/quic/src/api/recovery.rs:1058, :1165 | no: queries |
| `ConnApi::client_scid_len`, `crypto_base`, `path_state` | crates/quic/src/api/conn.rs:698, :679, :730 | no: queries |
| `H3ServerApi::can_send`, `client_scid_len` | crates/quic/src/h3_server_api.rs:974, :924 | no: queries |

The gate reads names, not resolved calls, so a method that shares its name with a called one is missed; its docstring says
so. It fails on a new uncalled method and on a listed one that gained a caller.
