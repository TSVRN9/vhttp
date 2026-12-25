# The master theorem refused a GOAWAY of 0 (cl-parts, 2026-12-25)

- **Defect**: `goaways_ok` (`crates/shell/src/master/http.rs`) read the control stream as every list of GOAWAY identifiers that has its bytes, numbers past `VARINT_MAX` too. `spec_varint` writes such a
  number as the byte 00, which is also 0. History: a client connects and asks for nothing, the operator stops the server, and the server sends GOAWAY 0, as RFC 9114 §5.2 allows ("This identifier MAY be zero
  if no requests or pushes were processed"). The clause read the same bytes as a GOAWAY of `VARINT_MAX + 2`, no request stream, and refused the server. The server was right; the statement was wrong. Found when
  the clause could not be proved of the server's own lives.
- **Escape**: nothing had proved the clause of the server's own lives, and no accepting history of the critic is asked to stop.
- **Class**: C12, semantics unfaithful: an encoder applied outside its domain, under a `forall`.
- **Fix** (ruling, 2026-12-25): the identifiers are varints (`varints(gs)`). On numbers a varint holds the encoding is injective (`parted::lemma_same_goaways`), so the bytes name one list. 0 passes exactly when no request
  was answered and none was read before the stop; an identifier that is no request stream is still refused.
- **Catch**: `goaways_ok` is a conjunct of `accounts_proved`, an `ensures` of the server: a clause that refuses its GOAWAYs no longer verifies.
- **Evidence**: `critic/goaway.rs`: `lemma_goaway_zero_ok` accepts it; `lemma_goaway_processed_rejects` refuses 0, or any other identifier, at or below a request answered or read before the stop, and
  `lemma_any_goaway_rejects` one that is no request stream; `lemma_goaway_not_past_rejects` has both of `accounts_proved`. `lemma_goaway_zero_refused`, which showed the defect, held up to commit 3c580cdad.
- **Looked for elsewhere**: not yet; the other clauses that quantify over what was encoded are `answered` (`nonincreasing(gs)`, an `exists`, which only accepts more) and those of the headers.
