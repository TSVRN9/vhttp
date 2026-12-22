# RFC quantities checked by Verus (replaces tools/rfc_quantity.py)

Carryovers `sc-rfcq-resolve` and `sc-rfcq-meaning`, class C8. Status: piloted on `allowed_ack_largest_err`, then
h3's input roots and quictls's superseded root; the script stays, unchanged, until the last root has moved.

## The problem

An `allowed_*err` predicate must state when the RFC permits an error, not when the code raises one. The script checks
this by reading names in text, and that fails in two ways:

- **Resolution.** It can follow the wrong body, or miss one, so an edit moves no digest (three known gaps,
  docs/rca/2026-11-16-rfcq-resolver-gaps.md).
- **Meaning.** At 2026-12-22 it holds 42 roots, 91 `name` and 58 `call` vouches and 40 inline `rfc-quantity` lines.
  Each says in prose that a read is an RFC quantity, and nothing checks the prose. For example, `next_pn` is vouched as
  "every number below it was sent or skipped"; that is a fact about the connection's invariant, not about the name.

## The design

State the refusal over the wire trace, in a crate that cannot name the connection, and make the entry point's `ensures`
say that every close has such a reason. Four parts:

1. **Quantities: `wire::rfcq`.** Each RFC quantity is a spec fn over `RfcTrace`, what this endpoint sent (and, as rules
   need it, received). `wire` depends on no protocol crate, so a rule here that names a connection's counter, mask or view
   is rejected when Verus compiles the crate (tried 2026-12-22 with `quic::sent_store::SentStore`: E0433). A plain
   `cargo check` erases spec code and does not notice. rustc resolves the names, so there is no walk, no digest and no
   allowlist.
2. **Trace: `quic::conn::wire_trace`.** The only map from the connection to an `RfcTrace`. Its argument is the ghost log
   `out_log`, which `ConnApi::on_datagram` keeps and `ConnApi::poll_transmit` extends by exactly the datagram it returns.
3. **Link lemma, one per old predicate.** It takes the old predicate and the invariant behind its reads, and ensures the
   RFC rule. This is the vouch's prose as a proof. A wrong read, or an invariant too weak for it, fails here.
4. **Ladder and entry clause.** `frame_refused(log, kind, frame, code)` has one arm per frame type. `packet_refused` and
   `datagram_refused` say that some frame has a reason (or that the packet pipeline reported the code). The `ensures` of
   `ConnApi::on_datagram` has `conn_close_refused`: if the call closes an open connection, the code it closes with has a
   reason. `frame_refused` takes no connection, so an arm cannot read its state either.

| The script's gap | What closes it |
|---|---|
| A method resolved by name to the wrong body; `View`/`DeepView` bodies never hashed | The rule has no methods on our types to resolve, and Verus unfolds what the link lemma uses |
| A vouch's meaning is prose | The link lemma, from the invariant |
| What a caller passes as the predicate's arguments | The entry clause: the arguments are the logged datagrams and the received frames |
| A root found by its name (a predicate named otherwise is not read) | The entry clause covers every close, whatever the predicate is called |

## The pilot: `allowed_ack_largest_err`

RFC 9000 §13.1: an acknowledgment for a packet the endpoint did not send is a PROTOCOL_VIOLATION.

- Rule: `rfc_ack_refused(trace, space, largest, code)` is `code == 0x0a && !rfc_was_sent(trace, space, largest)`.
- Link: `lemma_ack_largest_rfc`. From `parts::wf_pn` (every logged number is below the space's `next_pn`) and
  `largest >= next_pn`, the trace holds no packet `largest` in that space.
- Chain: `on_ack_frame_rs`, `on_frame_rec_b`, `on_frame_b`, `on_frames_b`, `on_packet_b`, `on_counted_one_b`,
  `on_counted_pkts_b`, `on_counted_open_b`, `on_counted_b`, `on_arrived_b`, `on_datagram_body_b`, `on_datagram_b`,
  `ConnApi::on_datagram`. The close code is tied to the error returned by `close_carried`, and the path and CID helpers now
  ensure that they leave the lifecycle alone or close silently.
- What the entry point now says: a datagram handed over with no pipeline error, whose frames are only PADDING, PING,
  PATH_RESPONSE, CONNECTION_CLOSE, and ACKs whose Largest Acknowledged was sent, never moves an open connection to closing.
- Mutants: `RFCQ-M1` (the old predicate off by one) fails the link lemma; `RFCQ-M2` (the RFC rule loses its "not sent"
  half) fails its non-vacuity lemma; `RFCQ-M3` (the close uses another code) fails `on_counted_one_b`.

The old predicate, its `ensures` and its lines in the allowlist are untouched.

## h3 and quictls (cl-rfcqmean)

Both rules live beside their API, not in `wire`: h3's needs QPACK and quictls's the CRYPTO kinds. Their argument is a
struct of bytes or offsets, so they still cannot name the connection.

- **h3, `api_spec::h3_refused`.** `RfcH3Trace` holds the request bytes, the unidirectional bytes and the GOAWAYs sent.
  `rfc_h3_close` and `rfc_h3_abort` say when RFC 9114 permits a connection close or a stream abort over them. The
  `ensures` of `H3Api::on_stream_data` has `h3_refused`, over every close and abort it returns, so no arm is pending. The
  invariant is `h3_seen_ok`, in `H3Conn`'s `wf`: a stream type is marked seen exactly when one tracked stream's own bytes
  open it. It covers the meaning of the line, section, header, request, rest, connect, uni and control roots.
- **quictls, `api_spec::qs_refused`.** `rfc_crypto_late` is RFC 9001 §4.1.3 over the CRYPTO offsets received before and
  after TLS left the level. `lemma_superseded_rfc` links `allowed_qs_superseded_err` to it (`init_end` is past every
  offset received by then, `qsg_init_ok`), and `qs_ensures_tls_step` carries it to `QuicServerApi::receive`.
- Mutants: `H3RF-M1`, `H3RF-M2`, `QSRF-M1`, `QSRF-M2`.

Left in these crates:

| Root | Why it is not tied |
|---|---|
| `allowed_qs_key_changes_err` | Needs "TLS's unread bytes are at most the bytes fed at that level" in `qsg_core_ok`, through `feed_tls`. Both are pinned under this root's digest, so the proof cannot land without a digest edit |
| `allowed_qs_tp_err` | The client's connection ID must come from its first Initial, which no trace holds yet; it belongs with `on_peer_params` in quic |
| `allowed_qs_aead_err` | Packets per key phase (table below) |
| `allowed_qs_complete_err` | Carryover `qt-complete-unreachable` |
| `allowed_qs_feed_err`, `allowed_qs_apply_err` | They compose the roots above |
| `allowed_h3_response_err`, `allowed_h3_body_err`, `allowed_qs_send_err`, `allowed_qs_body_err` | Refusals of our own caller: they leave C8 ("Refusals of our own caller" below) |

A tied root's lines stay in the allowlist: the script does not know of the proof, and fails on a read with no line.
Ruled (coordinator, 2026-12-22): they stay until every root is tied, then the script and its list go together. The script
gets no exemption for tied roots, which would only add unproved logic.

## Moving the other roots

One root per commit: write the rule in `wire::rfcq`, prove the link, replace the arm's `true`.

| Roots | What the trace needs |
|---|---|
| `recv_allowed_err`, `stream_check_allowed_err` | The STREAM and RESET_STREAM frames received; the MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS sent, which `out_log` holds. This also decides the six lines of rfc-quantity-open.txt (carryover `cat-C8`): `final_size` and `limit` need new invariants, not only a lemma |
| `crypto_allowed_err` | The CRYPTO frames received, per level |
| `allowed_key_update_err`, `allowed_open_1rtt_err`, `allowed_aead_limit_err`, `allowed_qs_aead_err` | The packets received per key phase and those that failed to open; ACKs sent under each phase. Clause on the packet pipeline, which also gives `datagram_refused`'s `err` its reason |
| tls, h3 request, uni and section roots, `allowed_tp_err`, loader roots | Nothing: they already take the input bytes. The rule is the RFC transcription they call; it moves only if it names state |
| `allowed_stream_write_err`, `allowed_h3s_*`, `allowed_qs_send_err`, `allowed_qs_body_err`, `allowed_h3_*`, `allowed_refuse_err` | Not peer errors but refusals of our own caller: they leave C8 ("Refusals of our own caller" below) |

A received-side trace is a ghost field on `Connection`, extended by the received packets in `on_datagram`, as `out_log` is
by `poll_transmit`. The other calls that close on an error (`on_peer_params`, `on_tls_alert`, `on_handshake_complete`)
get the same clause.

### Refusals of our own caller

Ruled (coordinator, 2026-12-22): a refusal that rejects our own caller is not an RFC quantity, so it leaves C8. It keeps
an acceptance clause of its own: a caller-fault predicate over the arguments of the call, with a witness lemma, so that
being stricter with the caller still fails the proof. Where the caller provably never makes such a call, prefer a
`requires` to a refusal.

**When the script goes.** When no arm of `frame_refused` is `true`, `err` has a reason, and each remaining root has moved
or left C8. The commit that does this deletes the script, its allowlist and open file, `rfcq_shadow.py` and `vir.py`, and
the two TRUSTED.md rows, and closes both carryovers.

## What this does not give

- **Not detection.** The clause says a close has a reason, not that every violation is closed. For this rule the RFC asks
  for detection only "if it is able to detect the condition". Numbers that were skipped are not detected.
- **Pending arms.** An arm that is `true` accepts any code for that frame type. It makes the gap visible in the spec and
  proves nothing about it. Verus does not count these arms; until they are gone the script still guards those roots.
- **The rule's own text.** `wire::rfcq` is a transcription, read against the RFC by a reviewer like every other one
  (TRUSTED.md, premise (v)). It replaces 149 allowlist vouches with short definitions that sit under their RFC quotes.
- **`wire_trace`'s faithfulness.** That the log is what went out rests on `poll_transmit`'s contract, and on the shell
  sending what it returns.
- **The dependency rule.** That `wire` depends on no protocol crate is a fact of its Cargo.toml. A dependency back on
  `quic` would be a cycle, which cargo refuses. Nothing stops someone defining a bookkeeping-shaped type inside `wire`.
