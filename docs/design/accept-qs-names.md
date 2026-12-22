# The allowed_qs_*_err roots: proposed rfc-quantity lines

Status: the lines ruled on at c45192b8 are in `tools/rfc-quantity-allow.txt`. Proving `qt-complete-unreachable` made eight
of them stale, so `scripts/rfc-quantity.sh` fails on this branch until the integrator applies "Changed since" below. The
branch itself edits neither the list nor `ALLOW_DIGEST`.

quictls's refusal predicates were `v_*_refusal`, names the acceptance and rfc-quantity gates do not read. They are now
`allowed_qs_{superseded,key_changes,tp,apply,feed}_err`. They are the view copies of the
deleted `QuicServer`'s `*_allowed_err` predicates, whose vouches the gate held until the cutover (56f10630 deleted them);
the lines below are those vouches re-read against today's text: `s.level` and `tls_fed`'s fields are now read through
`v_level_spec()` and `v_fed_spec(l)`, and the pins name today's functions.

## How to apply

1. In `tools/rfc-quantity-allow.txt`, delete every line whose second field is one of the six old roots (the five below and
   `quictls::allowed_qs_complete_err`), and append the `root`, `pin`, `call` and `name` lines below (tab-separated).
2. Set `ALLOW_DIGEST` from `python3 -I tools/rfc_quantity.py --print-digest allowlist`: `0629b94941854c467f9c0e4a1ad9b219b697cebcc4eb02f0a1b6ad8f0422e2ee` with
   the list at fd90d5af edited so.
3. A `root` digest covers the text of every fn the predicate reaches or pins, comments included. If a merge changed any of
   it, re-review and recompute with `--print-digest ROOT`.

Tried with `--allow` on a scratch copy of the list holding these lines: `rfc-quantity: ok (47 allowed predicates, 75 spec fns read, 253 allowlist lines, 0 open reads in 0 lines)`, exit 0.

## Changed since the lines ruled on at c45192b8

`qt-complete-unreachable` is proved, so `allowed_qs_complete_err` and `allowed_qs_apply_err`'s INTERNAL_ERROR disjunct are gone.

- **Go**: `root` of `allowed_qs_complete_err`; under `allowed_qs_apply_err`, the `call` to it and `name j`.
- **Change**: under `allowed_qs_apply_err`, the reason of `name code` (no INTERNAL_ERROR); the digests marked below.
- **Same pins**: `qsg_core_ok`'s clauses moved into `qsg_batch_ok`, which it calls; a pinned spec fn's callees are hashed too.

| Root | Digest ruled on | Digest now |
|---|---|---|
| `quictls::allowed_qs_superseded_err` | `69391993ee15` | `84417db4a218` |
| `quictls::allowed_qs_key_changes_err` | `30643aedb33c` | `41a86f60ae48` |
| `quictls::allowed_qs_tp_err` | `dd00017bf93d` | unchanged |
| `quictls::allowed_qs_apply_err` | `3a064f44115f` | `412a9a54cfc2` |
| `quictls::allowed_qs_feed_err` | `bdb4d00d4a8d` | `1b80daa56c7e` |

## The quoted sentences

Numbered as in the version ruled on; Q8 and Q10 were read only for `allowed_qs_complete_err`.

- **Q1**, RFC 9001 §4.1.3: "If the packet is from a previously installed encryption level, it MUST NOT contain data that extends past the end of previously received data in that flow. Implementations MUST treat any violations of this requirement as a connection error of type PROTOCOL_VIOLATION."
- **Q2**, RFC 9001 §4.1.3: "When TLS provides keys for a higher encryption level, if there is data from a previous encryption level that TLS has not consumed, this MUST be treated as a connection error of type PROTOCOL_VIOLATION."
- **Q3**, RFC 9000 §7.4: "An endpoint MUST treat receipt of a transport parameter with an invalid value as a connection error of type TRANSPORT_PARAMETER_ERROR."
- **Q4**, RFC 9000 §7.3: "An endpoint MUST treat the absence of the initial_source_connection_id transport parameter from either endpoint or the absence of the original_destination_connection_id transport parameter from the server as a connection error of type TRANSPORT_PARAMETER_ERROR."
- **Q5**, RFC 9000 §7.3: "a mismatch between values received from a peer in these transport parameters and the value sent in the corresponding Destination or Source Connection ID fields of Initial packets."
- **Q6**, RFC 9000 §18.2: "This is the value that the endpoint included in the Source Connection ID field of the first Initial packet it sends for the connection"
- **Q7**, RFC 9000 §17.2: "Endpoints that receive a version 1 long header with a value larger than 20 MUST drop the packet."
- **Q9**, RFC 9001 §8.2: "The quic_transport_parameters extension is carried in the ClientHello and the EncryptedExtensions messages during the handshake."
- **Q11**, RFC 9000 §20.1: "The endpoint encountered an internal error and cannot continue with the connection."
- **Q12**, RFC 9001 §4.8: "A TLS alert is converted into a QUIC connection error. The AlertDescription value is added to 0x0100 to produce a QUIC error code from the range reserved for CRYPTO_ERROR"
- **Q13**, RFC 9000 §20: "QUIC transport error codes and application error codes are 62-bit unsigned integers."
- **Q14**, RFC 8446 §6.2: "Upon transmission or receipt of a fatal alert message, both parties MUST immediately close the connection."
- **Q15**, RFC 8446 §4: "Protocol messages MUST be sent in the order defined in Section 4.4.1 and shown in the diagrams in Section 2. A peer which receives a handshake message in an unexpected order MUST abort the handshake with an "unexpected_message" alert."

## Method reads

The gate takes no `name` or `call` line for a method read, so these are vouched for by `// rfc-quantity:` comments on their
lines in `crates/quictls/src/api_spec/qs_ensures.rs` (two bodies are wrapped for it; no token changed):

| Predicate | Read | Quoted sentence |
|---|---|---|
| `allowed_qs_superseded_err` | `s.v_level_spec()`, `s.v_conn_spec()` | Q1 |
| `v_tls_unconsumed` (from `allowed_qs_key_changes_err`) | `s.v_conn_spec()`, `s.v_fed_spec(l)` | Q2 |
| `allowed_qs_tp_err` | `c.v_client_scid_spec()`, Err arm | Q7 |
| `allowed_qs_tp_err` | `c.v_client_scid_spec()`, Ok arm | Q5, Q6 |
| `allowed_qs_apply_err` | `s.v_conn_spec()`, for the parameters | Q5 |
| `allowed_qs_feed_err` | `..s` | Q2 |

## `quictls::allowed_qs_superseded_err`

PROTOCOL_VIOLATION for Initial data past what had been received when TLS left Initial (Q1).

```
root	quictls::allowed_qs_superseded_err	84417db4a218307012ef6283367986462c3b559662012f90c87a4c3bc1e14550
pin	quictls::allowed_qs_superseded_err	quictls::qsg_core_ok
pin	quictls::allowed_qs_superseded_err	quictls::QuicServerG::to_handshake
pin	quictls::allowed_qs_superseded_err	quictls::QuicServerG::on_complete
call	quictls::allowed_qs_superseded_err	quictls::allowed_qs_superseded_err	quictls::v_past_received	some position p >= end of level k's CRYPTO stream arrived in a CRYPTO frame: SpecConn::v_crypto_received is CryptoStream::received, rfc_received over hist, the frames inserted, so a record of inputs and not a running summary: data that extends past end in that flow (RFC 9001 §4.1.3)
name	quictls::allowed_qs_superseded_err	quictls::allowed_qs_superseded_err	s.init_end	the end of the Initial data received when TLS left Initial: to_handshake and on_complete (its only writers after accept's 0) set it from crypto_end(Initial) as the level leaves Initial, and qsg_init_ok keeps every Initial byte received by then below it, the byte before it received, and it equal to fed_i: the end of previously received data in that flow (RFC 9001 §4.1.3)
```

| Line | Quoted sentence |
|---|---|
| `pin` `quictls::qsg_core_ok` | Q1 |
| `pin` `quictls::QuicServerG::to_handshake` | Q1 |
| `pin` `quictls::QuicServerG::on_complete` | Q1 |
| `call` `quictls::v_past_received` in `quictls::allowed_qs_superseded_err` | Q1 |
| `name` `s.init_end` in `quictls::allowed_qs_superseded_err` | Q1 |

## `quictls::allowed_qs_key_changes_err`

PROTOCOL_VIOLATION for keys given over data TLS has not consumed (Q2).

```
root	quictls::allowed_qs_key_changes_err	41a86f60ae48cae47953fdf2ea81968ccbcb3ffa29c6508c821f83451d9a8cd0
pin	quictls::allowed_qs_key_changes_err	quictls::qsg_core_ok
pin	quictls::allowed_qs_key_changes_err	quictls::QuicServerG::feed_read
pin	quictls::allowed_qs_key_changes_err	quictls::QuicServerG::feed_tls
call	quictls::allowed_qs_key_changes_err	quictls::allowed_qs_key_changes_err	quictls::v_spec_key_events	whether ev, the events of one TLS call, gives Handshake keys (Secrets { Handshake }) and whether it gives 1-RTT keys (Complete): TLS providing keys for a higher encryption level (RFC 9001 §4.1.3)
call	quictls::allowed_qs_key_changes_err	quictls::v_tls_unconsumed	tls::spec_reader	TLS's reader at level l: the CRYPTO bytes TLS has been handed at l and has not yet taken as a whole handshake message: data TLS has not consumed (RFC 9001 §4.1.3)
call	quictls::allowed_qs_key_changes_err	quictls::v_tls_unconsumed	quictls::v_past_received	some position p >= end of level k's CRYPTO stream arrived in a CRYPTO frame: SpecConn::v_crypto_received is CryptoStream::received, rfc_received over hist, the frames inserted, so a record of inputs and not a running summary: data that extends past end in that flow (RFC 9001 §4.1.3)
name	quictls::allowed_qs_key_changes_err	quictls::v_tls_unconsumed	s.tls	TLS's handshake state, read only through spec_reader, TLS's reader at that level (RFC 9001 §4.1.3)
name	quictls::allowed_qs_key_changes_err	quictls::v_tls_unconsumed	l	the encryption level whose data is checked, Level::Initial or Level::Handshake as allowed_qs_key_changes_err passes it, naming the level v_fed_spec counts (RFC 9001 §4.1.3)
```

| Line | Quoted sentence |
|---|---|
| `pin` `quictls::qsg_core_ok` | Q2 |
| `pin` `quictls::QuicServerG::feed_read` | Q2 |
| `pin` `quictls::QuicServerG::feed_tls` | Q2 |
| `call` `quictls::v_spec_key_events` in `quictls::allowed_qs_key_changes_err` | Q2 |
| `call` `tls::spec_reader` in `quictls::v_tls_unconsumed` | Q2 |
| `call` `quictls::v_past_received` in `quictls::v_tls_unconsumed` | Q2 |
| `name` `s.tls` in `quictls::v_tls_unconsumed` | Q2 |
| `name` `l` in `quictls::v_tls_unconsumed` | Q2 |

## `quictls::allowed_qs_tp_err`

TRANSPORT_PARAMETER_ERROR for the client's transport parameters (Q3, Q4, Q5).

```
root	quictls::allowed_qs_tp_err	dd00017bf93d25e92ed2ff7323445487b15afb2b19c8cf392f949c517748f053
pin	quictls::allowed_qs_tp_err	quic::conn_step_accept
pin	quictls::allowed_qs_tp_err	quic::lemma_tp_err_allowed
call	quictls::allowed_qs_tp_err	quictls::allowed_qs_tp_err	quic::allowed_tp_err	allowed_tp_err is itself a root predicate, its reads vouched under root quic::allowed_tp_err: the client's transport parameters b do not parse, refusable with TRANSPORT_PARAMETER_ERROR (RFC 9000 §7.4, §18.2)
call	quictls::allowed_qs_tp_err	quictls::allowed_qs_tp_err	quic::rfc_transport_params	the client-direction parse of b (RFC 9000 §18). Its Err arm is conjoined with allowed_tp_err(b), so a wrong Err can make the predicate false (a proof failure), never true (lemma_tp_err_allowed proves Err <==> allowed_tp_err); on Ok the one read is the parsed initial_source_connection_id (RFC 9000 §18.2)
name	quictls::allowed_qs_tp_err	quictls::allowed_qs_tp_err	t.initial_source_connection_id	the value of the client's initial_source_connection_id transport parameter in b (RFC 9000 §18.2), None when absent, compared with the Source Connection ID of its first Initial (RFC 9000 §7.3)
```

| Line | Quoted sentence |
|---|---|
| `pin` `quic::conn_step_accept` | Q5, Q7 |
| `pin` `quic::lemma_tp_err_allowed` | Q3 |
| `call` `quic::allowed_tp_err` in `quictls::allowed_qs_tp_err` | Q3, Q4 |
| `call` `quic::rfc_transport_params` in `quictls::allowed_qs_tp_err` | Q3, Q4, Q6 |
| `name` `t.initial_source_connection_id` in `quictls::allowed_qs_tp_err` | Q4, Q5, Q6 |

## `quictls::allowed_qs_apply_err`

The refusals of one batch of TLS's events, each with its code.

```
root	quictls::allowed_qs_apply_err	412a9a54cfc21a62b3da62d7a9aa5ad5253556e1c239fc4145e675af04df4550
call	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	quictls::allowed_qs_key_changes_err	allowed_qs_key_changes_err is itself a root predicate, its reads vouched under its own root: TLS providing keys for a higher level over unconsumed data (RFC 9001 §4.1.3)
call	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	quictls::allowed_qs_tp_err	allowed_qs_tp_err is itself a root predicate, its reads vouched under its own root: the client's refusable transport parameters (RFC 9000 §7.3, §7.4)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	code	the code the connection closes with, compared with PROTOCOL_VIOLATION (RFC 9001 §4.1.3) and TRANSPORT_PARAMETER_ERROR (RFC 9000 §7.4)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	ev	TLS's batch of events from one call, in the order TLS delivers them (RFC 9001 §4.1.3, §8.2)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	i	a position in TLS's batch of events (RFC 9001 §4.1.3)
```

| Line | Quoted sentence |
|---|---|
| `call` `quictls::allowed_qs_key_changes_err` in `quictls::allowed_qs_apply_err` | Q2 |
| `call` `quictls::allowed_qs_tp_err` in `quictls::allowed_qs_apply_err` | Q3, Q4, Q5 |
| `name` `code` in `quictls::allowed_qs_apply_err` | Q2, Q3 |
| `name` `ev` in `quictls::allowed_qs_apply_err` | Q2, Q9 |
| `name` `i` in `quictls::allowed_qs_apply_err` | Q2 |

## `quictls::allowed_qs_feed_err`

TLS's own alert as a QUIC code (Q12, Q14), or the refusal of its events' application.

```
root	quictls::allowed_qs_feed_err	1b80daa56c7ef38ecd26d2a4e73d2867d4dad2fac1a91f8df21e5c65f81a28c0
call	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	tls::spec_on_crypto	the handshake's outcome for this input, the RFC 8446 §4 handshake as spec_on_crypto transcribes it (each alert cited at its site there; RFC 8446 §6.2)
call	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	tls::allowed_tls_err	allowed_tls_err is itself a root predicate, its reads vouched under root tls::allowed_tls_err: the alerts on_crypto may fail with (RFC 8446 §6.2)
call	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	quictls::allowed_qs_apply_err	allowed_qs_apply_err is itself a root predicate, its reads vouched under its own root: the refusals of the batch's application (RFC 9001 §4.1.3, RFC 9000 §7.4)
name	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	code	the code the connection closes with: v_report_code of TLS's alert, the QUIC error code of RFC 9001 §4.8, or a code of the batch's application (RFC 9000 §20.1)
name	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	step	TLS's step on the CRYPTO data, spec_on_crypto's (state, events or alert): the RFC 8446 §4 handshake as transcribed
name	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	h	TLS's handshake state after the step, required equal to the step's new state (RFC 8446 §4)
name	quictls::allowed_qs_feed_err	quictls::allowed_qs_feed_err	s.tls	TLS's state before the step, the handshake (hs) spec_on_crypto steps from (RFC 8446 §4)
name	quictls::allowed_qs_feed_err	quictls::v_report_code	code	TLS's alert as a QUIC error code (0x0100 plus the AlertDescription, RFC 9001 §4.8), kept when it is a 62-bit code (RFC 9000 §20), else INTERNAL_ERROR (RFC 9000 §20.1)
```

| Line | Quoted sentence |
|---|---|
| `call` `tls::spec_on_crypto` in `quictls::allowed_qs_feed_err` | Q14, Q15 |
| `call` `tls::allowed_tls_err` in `quictls::allowed_qs_feed_err` | Q14 |
| `call` `quictls::allowed_qs_apply_err` in `quictls::allowed_qs_feed_err` | Q2, Q3 |
| `name` `code` in `quictls::allowed_qs_feed_err` | Q12, Q11 |
| `name` `step` in `quictls::allowed_qs_feed_err` | Q15 |
| `name` `h` in `quictls::allowed_qs_feed_err` | Q15 |
| `name` `s.tls` in `quictls::allowed_qs_feed_err` | Q15 |
| `name` `code` in `quictls::v_report_code` | Q12, Q13 |

## What the wider gates newly flag

- **Acceptance** (`tools/acceptance.py`, the stop shape also read through `v_phase_spec()` and `v_close_spec()`): four stops
  are newly counted, `QuicServerG::{on_params, key_changes, superseded, apply}`, and all four carry their
  clause. Nothing is newly flagged and nothing was added to the baseline.
- **Still not seen by it**: a stop whose ensures give the phase only inside a named relation. In quictls these are the
  event steps of `qsg/events.rs` that return `ok` with `apply_stop`, and `feed`, `feed_tls` and their parts in
  `qsg/feed.rs`. Their relations (`apply_stop`, `feed_tls_post`, `qs_ensures_feed`) carry the predicate, but the gate reads
  only the ensures text, so dropping it from a relation would not fail the gate (a proof that uses it would).
- **rfc-quantity**: the five roots above and their reads, all covered by the lines and comments here.

## Decision for the reviewer: closed

The ruling on c45192b8 was to prove `on_complete`'s INTERNAL_ERROR close unreachable (carryover `qt-complete-unreachable`).
It is: `qsg_core_ok` carries `qsg_known_ok` (an open connection holds the client's transport parameters and its streams once
TLS is past its ClientHello phases), from TLS's own order (`qsg::hello::lemma_hello_order`) and quic's steps, whose ensures
now say so (`h3s_ensures_pump`, `h3s_ensures_send_response`, `h3s_step_send_body`). `on_complete` ensures the connection
stays open. quic's `Connection::on_handshake_complete` keeps its own branch: its contract makes no such assumption.

## Checks

On c362b025 (phase-cl-stage fd90d5af merged in), by exit code:

- **0**: deps-gate, escape-gate, cost-charge, conflict-markers, gates-wired, carryovers, requirements, proof-callers, stub-gate,
  check-quotes, acceptance, citations cite and closes, sc_conn_view, sc_rel, tls_twin, `mutants.sh check`, and
  `cargo check --workspace --all-targets --all-features`.
- **0**: lint-scripts, with ShellCheck 0.11.0 on `PATH`; 1 on the first run, where the container had none.
- **1**: rfc-quantity, by design until the lines above are applied; 0 with them on a scratch copy.
- **0**: `cargo test --locked` of quic, quictls and shell; `mutants.sh run` of QSG-M1..M10, QSG-V1, V2, V4..V6, QT2-M1, P4D-M6
  and SCM-h3s_wire (18 killed).

On a4b06934, which differs from c362b025 in this file alone:

- **0**: `quick.sh` of quictls, shell and quic; `rlimit-seeds.sh` with 5 seeds of quictls (at most 7,916,725,
  `feed_hs_levels`) and quic (at most 7,139,785, `rs_loss_pass`).

Not passing: `gate-demos.sh`, last run on c45192b8, exits 1 at ct-binary (three crypto symbols differ from the tracked digests; that
container has objdump 2.42, the digests name 2.47.20260726), so the demos after it did not run there.
