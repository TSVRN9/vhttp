# An RFC requirement quoted outside its scope (C20)

The TLS server aborted a handshake whose P-256 shared secret was all zero, citing a MUST that RFC 8446 states for X25519
and X448 only. Found by the scaffold Task 4 Step 0 re-review (2026-11-23), after fix round 1 had turned the check into
an acceptance clause.

## Defect

- Since f416f3e (2026-10-28, phase 4b), `tls::flight` checked the ECDHE result for the all-zero value and returned
  illegal_parameter:
  - `spec_flight` had a `z == zeros32()` branch;
  - `lemma_flight_kx_err` had the matching conjunct;
  - the exec code called `is_zero(&z)`.
- Each site cited RFC 8446 §7.4.2: "Implementations MUST check whether the computed Diffie-Hellman shared secret is the
  all-zero value and abort if so".
- That sentence is about X25519 and X448 only. Its paragraph opens "For X25519 and X448", and the sentence before it
  begins "For these curves". The secp256r1 paragraph, ECKAS-DH1 with the x-coordinate as the secret, has no such check.
- P-256's b is a quadratic residue mod p, so the points (0, ±√b) exist, and a zero x-coordinate is a valid secret,
  reached with probability about 2^-256. The server therefore refused a handshake the RFC accepts, stricter than the
  RFC (rule 5). It also named the abort illegal_parameter, although no field of the handshake is wrong.
- Fix round 1 of Task 4 Step 0 made it worse. It wrote `flight_kx_allowed_err` with a disjunct accepting the zero-secret
  rejection and the same §7.4.2 quote, so an acceptance clause now asserted an RFC requirement that does not exist.
- docs/requirements.md row 7.4.2 (req) already said the check applies to X25519/X448 and was declined. It recorded the
  P-256 rejection as extra behaviour, not as a violation.

## Escape

- The quotes gate (`scripts/check-quotes.sh`) and duvet check that a `//#` quote is RFC text, word for word. They do
  not check that the quoted requirement applies to the code's case: curve, role, version or packet type.
- The citations gate checks that an acceptance predicate cites something. The rfc-quantity gate (C8) checks that the
  predicate reads RFC quantities, not the code's bookkeeping. Neither asks whether the cited rule's scope covers the
  case.
- The acceptance clause was written from the code's behaviour plus a quote. Nothing modelled the rule with its scope,
  so a proof that the code meets the clause showed only that the code meets itself.
- Review read the quote's text, not its surrounding paragraph. The quote was correct; its context was not quoted.

## Class

C20 RFC SCOPE: an RFC requirement quoted or encoded outside the scope its text gives it, whether curve, role
(client/server), protocol version, packet type or extension. The usual result is an error path or a behaviour stricter
than the RFC, or one the RFC does not require.

## Catch

- **Verifier-enforced, at this site.**
  - §7.4.2's rule is transcribed as a model with its scope in the definition:
    `tls::flight::rfc_dh_zero_abort(group, z)`, true only for X25519 and X448 and an all-zero z.
  - `flight_kx_allowed_err(group, ..)` allows a zero-secret rejection only as `rfc_dh_zero_abort(group, z)`, with `group`
    the client KeyShareEntry's own NamedGroup. `flight_kx` requires that group to be secp256r1, so the scope comes from
    the data, not from a literal. Any secp256r1 rejection of a valid secret fails `flight_kx`'s acceptance ensures.
  - The model's `//=` annotation is `type=exception` with reason "X25519/X448 not offered". This is how declined
    requirements are recorded, and it agrees with requirements.md's 7.4.2 (req) row (declined).
  - Mutant SC4-V2 shows this: it re-adds a check that rejects a secret whose first and last octets are zero, and the
    proof of `flight_kx` fails at its ensures, at the mutant's exit (the Err clause is `flight_kx_allowed_err`).
  - `lemma_flight_kx_allowed_err_rejects` (mutant SC4-V1) shows the clause is not vacuous, with concrete accepted and
    refused cases.
- **Behaviour.** The zero check is gone from `spec_flight`, `lemma_flight_kx_err`, `lemma_flight_sig_err`,
  `lemma_flight_ok` and the exec code. The exec site carries a comment naming the scope.
- **Elsewhere: review, plus a pattern the remaining acceptance work must follow.**
  - Rule: a new acceptance clause is stated over a transcribed RFC model whose scope is part of its definition, as h3's
    `rfc_*` models and quic's `tp` models are. Then an out-of-scope rejection is a proof failure, not a review finding.
  - The general obligation is carryover `rca-rfc-scope`, owner 9c: TLS's remaining clauses (`allowed_tls_err`,
    mem-tls-close) and a scope check for duvet quotes.
- **Survey of existing quotes, 2026-11-23.** I scanned every non-exception `//=` block in crates/*/src for a MUST
  scoped by curve, role, version or 0-RTT/PSK/renegotiation. Apart from this one, none is applied outside its scope:
  - tls/server.rs:160 (§4.1.4): the server half applies, and the client abort is marked N/A.
  - tls/server.rs:116 (§4.1.2, a client MUST that the server enforces): RFC 8446 §6 backs the rejection ("semantically
    invalid ... illegal_parameter").
  - tls/negotiate.rs:274 (§9.1, secp256r1 MUST): in scope.
  - The quic and h3 role-scoped quotes (tp.rs:971, stateless.rs:11, quictls server.rs:673): each also contains the
    server's half, which is what the code implements.
  - The other hits matched only on "prior to" or "version 1".

## Limits

- The verifier catches this class only where a clause goes through a scoped model. A new clause written straight from
  a quote can repeat the defect, so the class stays open (`rca-rfc-scope`).
- The survey was a pattern scan plus reading. It is not a gate, and it covers quotes, not uncommented checks.

## Follow-up: the TLS alerts (cl-tlsscope, 2026-12-22)

- `crates/tls/src/rfc_scope.rs` transcribes each rule that lets the server abort as an `rfc_*` model whose name carries
  its scope. `theorem_tls_err_in_scope` proves that every alert `allowed_tls_err` admits is one `rfc_server_abort` allows, and
  `TlsApi::on_crypto` ensures it. `allowed_tls_err` keeps its exact definition.
- Four stricter handshake checks (mutants TLSSC-M1 to M4) fail the proof. The witness lemmas (`*_rejects`) show a case
  inside and a case outside each scope they cover, and that the bytes of `witness_ch` are accepted.
- One reading to note: RFC 8446 Appendix D.5 orders the receiver to abort on legacy_version 0x0300 alone, and forbids a
  client to send "0x0300 or less". The server refuses all of the latter. The model allows it, citing both sentences.
- The wire grammars the models share with the spec
  (`rfc_ch_fields`, ch_ext.rs) are outside this catch.

## Follow-up: the quotes (cl-halfrtt, 2026-12-22)

- `tools/check_quotes.py` (`scopes`) finds the words that limit a quoted rule and that the quote leaves out: an earlier
  `For <group>,` of the same paragraph, the start of the rule's own sentence, the condition in the sentence that leads its list in, and
  an opening `In that case,`. The quote then takes those words in, or a line `// scope: <those words>: <why they hold here>` follows it.
- The incident's quote ("Implementations MUST check whether ... all-zero value", after "For these curves,") fails it. That case, a
  marker without a reason and a marker for another scope are demos in `scripts/gate-demos.sh`.
- 29 of the 1397 citations left such words out. None was applied outside its scope: 18 now quote more or carry a marker, and 11
  are items of RFC 9001 §4.1.3's and RFC 9002 §5.3's lists, marked.
- Not seen by the gate: a scope given only by a section's title or by an earlier paragraph, and whether a marker's reason is true.
  Both are for review.
