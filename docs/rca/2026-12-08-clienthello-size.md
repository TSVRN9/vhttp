# The server refuses a legal ClientHello above 64 KiB (found 2026-12-07 by the comment audit)

- **Defect**:
  - `crates/tls/src/codes.rs` `MAX_HS_BODY = 1 << 16`: a handshake message body above 64 KiB is refused. A legal
    ClientHello can reach about 131 KiB (RFC 8446 §4.2 extension lists; the message length field is 24 bits).
  - `crates/quic/src/crypto_stream.rs` `MAX_CRYPTO_BUFFER = 16384` bounds the out-of-order CRYPTO bytes held; RFC 9000 §7.5
    requires only 4096, so a fragmented ClientHello above 16 KiB cannot be reassembled when its pieces arrive out of order.
  - The comment justified the limit by observation ("every observed client is < 2 KiB (curl 1532 B with an ML-KEM
    share); raise if a client needs more") and no row tracked it. The constant feeds `MEM_TOTAL`, so every memory bound
    is derived from it.
- **Escape**:
  - No rule or gate asks that a size limit be at least the RFC's maximum. The memory accounting (rule 7's "proved
    capacities") makes a small constant attractive, and the proofs verify any constant.
  - An acceptance clause covers the refusal path (`allowed_err` names the size limit), so Verus accepts the stricter
    behaviour when the clause cites the limit; the clause's vouch that the limit is RFC-sized is a reviewer's reading.
  - The observation-based note had no tracker (docs/rca/2026-12-08-comment-deferral-template.md).
- **Class**: C29 (a limit stated in prose, justified by observation), and a conformance gap of rule 5's kind (a stricter
  server than the RFC allows).
- **Catch**: now tracked as carryover `sc-cf-clienthello-size`, and the comments at both constants cite it
  (tools/comment_gate.py fails a limit comment that carries `ponytail:`/`shortcut:`/`raise if` and no open row). The
  constant is not changed here because it feeds `MEM_TOTAL`.
- **Close condition** (carryover `sc-cf-clienthello-size`): every legal ClientHello size is accepted within a proved
  memory bound: the reader and the CRYPTO reassembly hold a message of up to the RFC's maximum in capacity-checked
  buffers, `MEM_TOTAL` is recomputed from the new bound, and a ClientHello above the bound is refused with an acceptance
  clause that cites the RFC text that allows it.
- **Evidence**: grep of crates/tls/src/codes.rs and crates/quic/src/crypto_stream.rs at the fix commit shows the cites.

## Resolution (CONN-CF, ruling CCF-R5)

The limits stay (64 KiB handshake body, 16 KiB CRYPTO bytes held, so the memory bound and `MEM_TOTAL` are unchanged), and
their refusal is now stated in the RFC's measure: RFC 9000 §7.5 requires every endpoint to buffer 4096 bytes and says an
endpoint that does not expand its buffer MUST close with CRYPTO_BUFFER_EXCEEDED, which is exactly the refusal made.
`tls::handshake::theorem_hs_floor` proves a message whose encoding is within 4096 bytes is never refused, and
`const _: () = assert!(MAX_HS_BODY + 4 >= 4096)` fails if the constant drops below the floor; `quic::lemma_crypto_floor` and
`const _: () = assert!(MAX_CRYPTO_BUFFER >= 4096)` are the CRYPTO side. A stricter-than-RFC limit therefore fails the proof.
