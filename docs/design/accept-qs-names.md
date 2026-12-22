# The allowed_qs_*_err roots: proposed rfc-quantity lines

Status: a proposal for the coordinator's review. `tools/rfc-quantity-allow.txt` and `ALLOW_DIGEST` are unchanged, so
`scripts/rfc-quantity.sh` fails on this branch until the reviewed lines are written: "no `root` line" for the six
predicates below, and one line per read nothing vouches for yet.

quictls's six refusal predicates were `v_*_refusal`, names the acceptance and rfc-quantity gates do not read. They are now
`allowed_qs_{superseded,key_changes,tp,complete,apply,feed}_err`, bodies unchanged. They are the view copies of the
deleted `QuicServer`'s `*_allowed_err` predicates, whose vouches the gate held until the cutover (56f10630 deleted them);
the lines below are those vouches re-read against today's text: `s.level` and `tls_fed`'s fields are now read through
`v_level_spec()` and `v_fed_spec(l)`, and the pins name today's functions.

## How to apply

1. Append the `root`, `pin`, `call` and `name` lines below (tab-separated) to `tools/rfc-quantity-allow.txt`.
2. Set `ALLOW_DIGEST` from `python3 -I tools/rfc_quantity.py --print-digest allowlist`. With exactly these lines added to
   the list as it is here: `a9bfc1896a89a36d414c60992c78e625ae029d30561c7fadd589e74332e5487e`.
3. A `root` digest covers the text of every fn the predicate reaches or pins, comments included. If a merge changed any of
   it, re-review and recompute with `--print-digest ROOT`.

Tried with `--allow` on a scratch copy of the list holding these lines: `rfc-quantity: ok (48 allowed predicates, 76 spec
fns read, 256 allowlist lines, 0 open reads in 0 lines)`, exit 0.

## The quoted sentences

- **Q1**, RFC 9001 §4.1.3: "If the packet is from a previously installed encryption level, it MUST NOT contain data that extends past the end of previously received data in that flow. Implementations MUST treat any violations of this requirement as a connection error of type PROTOCOL_VIOLATION."
- **Q2**, RFC 9001 §4.1.3: "When TLS provides keys for a higher encryption level, if there is data from a previous encryption level that TLS has not consumed, this MUST be treated as a connection error of type PROTOCOL_VIOLATION."
- **Q3**, RFC 9000 §7.4: "An endpoint MUST treat receipt of a transport parameter with an invalid value as a connection error of type TRANSPORT_PARAMETER_ERROR."
- **Q4**, RFC 9000 §7.3: "An endpoint MUST treat the absence of the initial_source_connection_id transport parameter from either endpoint or the absence of the original_destination_connection_id transport parameter from the server as a connection error of type TRANSPORT_PARAMETER_ERROR."
- **Q5**, RFC 9000 §7.3: "a mismatch between values received from a peer in these transport parameters and the value sent in the corresponding Destination or Source Connection ID fields of Initial packets."
- **Q6**, RFC 9000 §18.2: "This is the value that the endpoint included in the Source Connection ID field of the first Initial packet it sends for the connection"
- **Q7**, RFC 9000 §17.2: "Endpoints that receive a version 1 long header with a value larger than 20 MUST drop the packet."
- **Q8**, RFC 9001 §4.1.1: "the TLS handshake is considered complete when the TLS stack has reported that the handshake is complete."
- **Q9**, RFC 9001 §8.2: "The quic_transport_parameters extension is carried in the ClientHello and the EncryptedExtensions messages during the handshake."
- **Q10**, RFC 9000 §4.6: "Initial limits are set in the transport parameters"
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
| `allowed_qs_complete_err` | `c.v_live(PacketKind::OneRtt)` | Q8 |
| `allowed_qs_complete_err` | `c.v_peer_tp_known_spec()` | Q9 |
| `allowed_qs_complete_err` | `c.v_streams_known_spec()` | Q10 |
| `allowed_qs_apply_err` | `s.v_conn_spec()`, for the parameters and for completion | Q5, Q8 |
| `allowed_qs_feed_err` | `..s` | Q2 |

## `quictls::allowed_qs_superseded_err`

PROTOCOL_VIOLATION for Initial data past what had been received when TLS left Initial (Q1).

```
root	quictls::allowed_qs_superseded_err	69391993ee15fd79fad0fc79c19490978faa015f403a817ac8db572877693203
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
root	quictls::allowed_qs_key_changes_err	30643aedb33cbee4d92c30c6499355fb2e361f5239d7adc867f672d62892e0e6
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

## `quictls::allowed_qs_complete_err`

INTERNAL_ERROR when TLS completes a connection that lacks the client's parameters or the stream table (Q8, Q11): our own state, not the peer's input. Every read is a method, so the root needs no `call` or `name` line.

```
root	quictls::allowed_qs_complete_err	11ef6bc29c37c42d38f78a54302e827b6542c96d5c2c48a15a0b29f85b8f7f13
```

## `quictls::allowed_qs_apply_err`

The refusals of one batch of TLS's events, each with its code.

```
root	quictls::allowed_qs_apply_err	3a064f44115f6252872fde84a9e00605c092b58b23ba072fa5c3077f720451e3
call	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	quictls::allowed_qs_key_changes_err	allowed_qs_key_changes_err is itself a root predicate, its reads vouched under its own root: TLS providing keys for a higher level over unconsumed data (RFC 9001 §4.1.3)
call	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	quictls::allowed_qs_tp_err	allowed_qs_tp_err is itself a root predicate, its reads vouched under its own root: the client's refusable transport parameters (RFC 9000 §7.3, §7.4)
call	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	quictls::allowed_qs_complete_err	allowed_qs_complete_err is itself a root predicate, its reads vouched under its own root: TLS completing a connection without the client's transport parameters (RFC 9001 §4.1.1, §8.2)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	code	the code the connection closes with, compared with PROTOCOL_VIOLATION (RFC 9001 §4.1.3), TRANSPORT_PARAMETER_ERROR (RFC 9000 §7.4) and INTERNAL_ERROR (RFC 9000 §20.1)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	ev	TLS's batch of events from one call, in the order TLS delivers them (RFC 9001 §4.1.3, §8.2)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	i	a position in TLS's batch of events (RFC 9001 §4.1.3)
name	quictls::allowed_qs_apply_err	quictls::allowed_qs_apply_err	j	a position before i in TLS's batch of events (RFC 9001 §4.1.3)
```

| Line | Quoted sentence |
|---|---|
| `call` `quictls::allowed_qs_key_changes_err` in `quictls::allowed_qs_apply_err` | Q2 |
| `call` `quictls::allowed_qs_tp_err` in `quictls::allowed_qs_apply_err` | Q3, Q4, Q5 |
| `call` `quictls::allowed_qs_complete_err` in `quictls::allowed_qs_apply_err` | Q8, Q9, Q11 |
| `name` `code` in `quictls::allowed_qs_apply_err` | Q2, Q3, Q11 |
| `name` `ev` in `quictls::allowed_qs_apply_err` | Q2, Q9 |
| `name` `i` in `quictls::allowed_qs_apply_err` | Q2 |
| `name` `j` in `quictls::allowed_qs_apply_err` | Q2, Q9 |

## `quictls::allowed_qs_feed_err`

TLS's own alert as a QUIC code (Q12, Q14), or the refusal of its events' application.

```
root	quictls::allowed_qs_feed_err	bdb4d00d4a8d1d402f42c6673889759c894c170a15eed3ee4a151c20f740ff09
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

- **Acceptance** (`tools/acceptance.py`, the stop shape also read through `v_phase_spec()` and `v_close_spec()`): five stops
  are newly counted, `QuicServerG::{on_params, on_complete, key_changes, superseded, apply}`, and all five carry their
  clause. Nothing is newly flagged and nothing was added to the baseline.
- **Still not seen by it**: a stop whose ensures give the phase only inside a named relation. In quictls these are the
  event steps of `qsg/events.rs` that return `ok` with `apply_stop`, and `feed`, `feed_tls` and their parts in
  `qsg/feed.rs`. Their relations (`apply_stop`, `feed_tls_post`, `qs_ensures_feed`) carry the predicate, but the gate reads
  only the ensures text, so dropping it from a relation would not fail the gate (a proof that uses it would).
- **rfc-quantity**: the six roots above and their reads, all covered by the lines and comments here.

## Decision for the reviewer

`allowed_qs_complete_err` allows a close RFC 9000 permits (§20.1, Q11) but does not require; it is reachable only through
our own state. Vouching for it accepts that reading, as the deleted `complete_allowed_err` did.

Ruled on c45192b8: accepted for now, to be proved unreachable instead (carryover `qt-complete-unreachable`). That is
blocked: no `H3ServerApi` clause says `pump` keeps an Open connection's peer parameters and stream table. The disjunct stays,
so the lines and digests above are unchanged; new ones follow when it goes.
