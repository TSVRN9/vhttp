# Conventions

## Names

A name says what kind of claim it makes, so a reader knows what to compare it with.

| Name | What it is | Read it against |
|---|---|---|
| `rfc_x` | spec fn transcribing an RFC rule (a parser, a table, a validity rule), in the RFC's terms | the RFC section its citation names |
| `spec_x` | spec fn we define: the bytes a serializer writes (`spec_varint`), or the value an exec fn computes | the `rfc_x` or theorem that relates it to the RFC |
| `allowed_x_err` | spec fn: the inputs on which `x` may fail, and with which code; built from `rfc_*` | the RFC's error rules; gated by `acceptance.sh`, `rfc-quantity.sh` and `citations.py` |
| `x_spec` | the spec twin of an exec getter `x` (`close` and `close_spec`) | the getter's ensures |
| `theorem_x` | a result meant to be read: a round trip between `spec_x` and `rfc_x`, or a crate's headline claim | nothing; it is the claim |
| `lemma_x` | a proof step for other proofs; `bv_x` is one closed by `by (bit_vector)`, `lemma_x_rejects` is the non-vacuity witness of `x` | nothing |
| `sat_x` | a witness that an interface's clauses can be met together (elsewhere, as `sat_add`, saturating arithmetic) | the interface |
| `c_x`, `x_x` | a cost: a constant in budget units, and a bound built from those constants | the `requires`/`ensures` on the budget |
| `v_x` | a view-level copy of an exec state's field or predicate | the exec type's `View` |
| `wf`, `wf_x` | a type's invariant and its parts | the type's fields |
| `SpecX` | the spec-side type: the `View` of exec type `X`, or a spec-only value | `X` |

Rules for new names:

- One rule, one `rfc_x`. A predicate on a fn's errors is `allowed_x_err`, over that `rfc_x`, never over our own parser.
- A spec-side type is `SpecX`, with the prefix. Never `XSpec`.
- A `spec_x` that is only a definition of ours is not named `rfc_x`: the prefix is a claim that the text was transcribed.

Older names that break these rules stay until their file is next reworked; do not copy them: the types `PrefixIntSpec` (h3),
`RsaKeySpec` (crypto) and `VSpec` (ctmir), and the predicates written `x_allowed_err` instead of `allowed_x_err`
(`crypto_`, `line_`, `ch2_`, `control_header_`, `connect_`, `request_`, `stream_check_`, `recv_`, `pick_`, `flight_kx_`).
The gates accept both predicate forms.
