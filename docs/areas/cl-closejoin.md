# Landing errors and closes with the transport's histories (cl-closejoin)

One branch out of phase-cl-ptoland (5cefdaff6) and phase-cl-closes (f65ca24ed). docs/areas/cl-closes.md and cl-ptoland.md hold; what each
leaves open is still open, but for the two lines below.

| Where the two met | What holds now |
|---|---|
| `server_ok_run` (shell) | ptoland's clauses, and `closes_ok` with S1 to S4 and D1 (`closes_said`) |
| Each connection op's step (`conn_step_*`) | both sides' clauses. `conn_judges_kept` (closes) stands where `conn_limits_kept` (ptoland) did, and has it. A poll also ensures `conn_credits_sent`: a limit is raised only by the frame that says so |
| Loss recovery's record of a poll | ptoland's split (`add_built_b`, `data_datagram_b`, `lemma_nothing_added`), carrying closes' clauses: the NEW_CONNECTION_IDs sent are numbered, a poll that ends the connection has run out of packet numbers (`no_pn_for`) |
| A migration, a token keyed by its ID, a Stateless Reset | none records a close of its own. A path that no fresh ID is left for is not made active, and the connection goes on; a reset drains. The proof of `closes_said` goes over every unit, so a close they added would have to be given a reason there |

New here:

- **After a packet that ends the connection, none is taken** (`conn_ends_last`, quic rfc_conn.rs, an ensures of `conn_step_on_datagram`): a
  connection that is not Open logs no packet and keeps its close; a logged packet with a CONNECTION_CLOSE is the last one. It follows from
  closes' S2 (`conn_rx_logged`). Refused in the critic: `lemma_datagram_after_close_rejects`, `lemma_datagram_when_ended_rejects`.
- **MC-19 is closed**: ptoland's `conn_rec_kept` keeps each space's next packet number in every phase, so a datagram that rewinds one is
  refused (`lemma_datagram_renumbers_rejects`).

The landing's review found three statements too weak and closed them (docs/rca/2026-12-23-free-witness-closes.md): `accept_error_ok` held of
every datagram and connection; the state between two packets of a datagram was tied to nothing but what frames are judged by, so a
packet after the first could be dropped without a reason (`gate_follows`, frame_stop.rs, now says what the gate is); and a close
made by a transmit unit's own call was only stated from the next unit on (`sends_close`, shell closes.rs).

Still open, as before the branch: a packet dropped because its space's record counts it as a duplicate (`is_duplicate_spec`) is in no log, so
nothing says it was one: clause E4 of docs/master-theorem.md.

Left: clause D over the history (`broken`, `may_close`, `ending` in shell master/errors.rs), as docs/areas/cl-closes.md's "Next" has it, and the
lift of `conn_ends_last` to the acts of the lives (docs/areas/cl-received.md).
