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

## Planned mutations

A plan or a ruling that wants a mutation in the registry names it in a tracked file as mutant: and its id with no space between, the id
being the phase's roadmap id, `-` and a name (cl-gatebits-M1). While it is not registered, an open row of `docs/carryovers.tsv`, owned by the
phase that owes it, names it the same way. `carryovers.sh` fails when neither the registry nor an open row has the id, and when that row
closes before the registry has it. An untracked ledger names nothing: copy the ruling's ids into the row.

## RFC annotations

A citation sits beside the spec fn, ensures or branch that carries the requirement: the section's URL, then the RFC's own words.
`check-quotes.sh` checks the words, and refuses a quote that stops before its clause ends or has under 5 words (whole lines of code or a
table apart). Quote the whole sentence that holds the MUST.

It also refuses a MUST quoted without the words that limit it (C20): the start of its own sentence, an earlier `For X25519 and X448,`
of its paragraph, the condition in the sentence that leads its list in, or a bare `In that case,`. Quote those words too, or say
right under the quote why they hold where the code is:

    // scope: For secp256r1: the only group this server negotiates.

Where a digest of `tools/rfc-quantity-allow.txt` pins the text, the reason goes into `tools/quote-scopes.tsv` instead.

    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
    //# An
    //# endpoint that does not support this feature MUST disable it, as
    //# defined below.

A MUST that cannot bind this server takes a duvet exception: the type, then a reason, both between the URL and the quote. This is
the one exception style; do not write a citation followed by a `// vacuous:` comment. (Seven are left in tls's `ext.rs` and `server.rs`,
pinned in `tools/duvet_open.py`: they sit in text whose `rfc-quantity` digest a reviewer must renew.)

    //= https://www.rfc-editor.org/rfc/rfc9000#section-17.4
    //= type=exception
    //= reason=Vacuous: the spin bit is never enabled, so it is already disabled everywhere.
    //# Even when the spin bit is not disabled by
    //# ...

The reason says which of these holds, and why:

- the rule binds another role: a client, an intermediary, or the author of a specification;
- it belongs to an optional feature we decline (`docs/requirements.md`, "Declined");
- another layer replaces it (QUIC's packet protection for the TLS record layer);
- vacuous: its premise never holds in this server, and the reason names what rules it out.

A MUST that binds this server and is not proved gets no exception. It stays unannotated and is reported as open.
Exceptions older than this rule that break it: those in `crates/os/src/lib.rs` and the ECN ones in `crates/quic/src/ack_track.rs`
rest on the unverified shell and the kernel (TRUSTED.md; carryover `sc-cf-shell-exceptions` closes them).

`scripts/duvet.sh` (run by `quick.sh` and `verify.sh`) fails on a MUST with neither a citation nor an exception, unless
`tools/duvet-open.txt` lists it. That list only shrinks; `scripts/duvet.sh list` prints it with each MUST's text.
