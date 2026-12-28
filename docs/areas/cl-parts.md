# cl-parts: the parts of `life_ok` that need no other row

Brief R5 of cl-mplan.md. Each clause goes into `accounts_proved` (`crates/shellmodel/src/master.rs`) by its own name, so the shipped `ensures` has it of the
server's own lives.

| Clause | State | Proof |
|---|---|---|
| `tokens_ok`, `ids_drawn_for` | proved | `given.rs`: each ID and token is a draw of the call that made it |
| `goaways_ok` | proved | `parted.rs`, `early.rs`; see the ruling below |
| `taken_rest` (cl-received), as `acts_rested` | proved | quic `walk_gen.rs`, `conn_firsts`; quictls `qs_rest.rs`, `rest_run.rs`; shell `rested.rs` |

## Ruling: a GOAWAY of 0 (2026-12-25)

`goaways_ok` refused a GOAWAY of 0 sent to a client whose requests were none. RFC 9114 §5.2: "This identifier MAY be zero if no requests or pushes were
processed." The clause now takes the identifiers to be varints and accepts 0 in exactly that case: no request answered, none read before the stop. It
still refuses an identifier that is no request stream, and 0 once a request was processed. docs/rca/2026-12-25-goaway-zero-refused.md.

## "Read before the stop" (`early.rs`)

The merge with cl-fed gave the lives their `Act::Read`s, so this half of `goaways_ok` says something, and it is proved of them. Three facts carry it:

- **Until a connection sends a GOAWAY, each request read of it was accepted** (`taken_early`, from quic's `tops_ok` and `heard_read`), and the highest one
  accepted is kept whatever the phase: `quictls::told::h3s_told_kept` said so only of a connection still Open, and now of all.
- **A GOAWAY is sent only in a turn that read the clock after the stop**: `theorem::unit_turn` asks `stop_clocked` of a `Part`. The server's `part`
  reads the clock first, and `compose::lemma_stop_asked` finds the stop in the history of a server that is stopping.
- So what a life reads after a GOAWAY is read after a clock read after the stop (`lemma_tick_late`), and is not "before the stop".

## `taken_rest`

What a packet's log entry needs beyond its bytes: its ID is one of ours, an Initial came in 1200 bytes with the first Source Connection ID, and
generations rise with packet numbers. quic has them of the connection, `quictls::rest_run::rest_ok` of its log (`rest_logged`), `rested.rs` of the lives.
`acts_heard` and `acts_rested` together are the master's `opened_ok` and `refused_ok` (`critic/rested.rs::lemma_life_rested`); three critics there refuse a
foreign ID, a small Initial and keys that go back.
