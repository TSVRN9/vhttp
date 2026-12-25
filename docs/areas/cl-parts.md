# cl-parts: the parts of `life_ok` that need no other row

Brief R5 of cl-mplan.md. Each clause goes into `accounts_proved` (`crates/shell/src/master.rs`) by its own name, so the shipped `ensures` has it of the
server's own lives.

| Clause | State | Proof |
|---|---|---|
| `tokens_ok`, `ids_drawn_for` | proved | `given.rs`: each ID and token is a draw of the call that made it |
| `goaways_ok` | proved | `parted.rs`; see the ruling and the limit below |
| `taken_rest` (cl-received) | in work | quic `walk_gen.rs`, `conn_firsts`; quictls `qs_rest.rs` |

## Ruling: a GOAWAY of 0 (2026-12-25)

`goaways_ok` refused a GOAWAY of 0 sent to a client whose requests were none. RFC 9114 §5.2: "This identifier MAY be zero if no requests or pushes were
processed." The clause now takes the identifiers to be varints and accepts 0 in exactly that case: no request answered, none read before the stop. It
still refuses an identifier that is no request stream, and 0 once a request was processed. docs/rca/2026-12-25-goaway-zero-refused.md.

## Limit: "read before the stop" says nothing yet

A life has no `Act::Read` on this branch, so `read_before_stop` is false of every life and that half of `goaways_ok` holds of the server's lives emptily
(`parted::lemma_unread_unit`). phase-cl-fed adds the acts; when it lands, that lemma no longer holds, and the half has to be proved from
`goaway::goaways_ok`'s `past_read`. The half "answered" is proved in full.
