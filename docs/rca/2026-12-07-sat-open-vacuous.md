# ConnApi's satisfiability witness only at a Closing view (found 2026-12-07 by QT-2M; closed by SAT-OPEN)

- **Defect**:
  - `quic::api_spec::conn_vocab::sat` (`conn_sat`, `sat_ConnApi` in api/conn.rs) witnessed every `ConnApi` relation
    at one Closing view, holding each op still.
  - Every clause guarded by an Open phase was therefore vacuous at the witness:
    - `on_handshake_complete`'s `v_complete_close_ok` and `peer_tp_known`;
    - the streams steps (`conn_peer_step`, `conn_release_step`);
    - `backlog_step`'s recovery measure;
    - the Ok paths of `stream_write`, `stream_reset` and `stop_sending`.
  - A contradiction among those clauses would have passed `sat`. It would surface only when the `ConnApi` impl
    failed to verify, which happens after the interface is frozen and the fills run against it.
- **Escape**:
  - Task 20 asked for "a witness per trait" but not for a witness per phase.
  - Nothing checked which relations a witness covers, or from which states.
- **Class**: C28 (a satisfiability witness that leaves clauses vacuous).
- **Catch**:
  - SAT-OPEN adds `sat_ConnApi_open` / `conn_sat_open`. It is a trace from `accept` through `on_peer_params`,
    `on_handshake_complete` (h3), a 1-RTT datagram that opens peer stream 0, `stream_release`,
    `poll_stream_events`, `backlog_step` (the recovery pump, its measure strictly down), `stream_write`,
    `stream_reset` and `stop_sending`.
  - It also covers the three closes from Open states (wrong ALPN, `close`, `on_tls_alert`) and every in-place op at
    the Open view. Verus proves all of it, so the Open clauses are jointly satisfiable, Ok paths included.
  - `tools/sc_conn_view.py --check` runs in quick.sh, verify.sh and cheapgates. It now fails when a relation that
    a `ConnApi` method names has no witness in `conn_sat`, or none in the `conn_sat_open*` family.
  - The check exempts a method only when its requires excludes Open (`crypto_drop`, `drop_empty`).
  - gate-demos has three cases: no Open witness, no Closing witness, and a requires that no longer excludes Open.
- **Remaining**:
  - The check is textual (a relation name appears in a witness spec fn).
  - Verus proves the witness itself: `sat_ConnApi_open` ensures `conn_sat_open`.
  - The other traits' witnesses (H3ServerApi, QuicServerApi, the h3 and recovery traits) are not checked per phase.
