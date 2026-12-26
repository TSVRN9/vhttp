# Closes and waits of a lawful server that the statement refused (MM-170, MM-86, MM-91, MM-93, cl-redteam, 2026-12-26)

- **Defect**: `master.rs` refused a server that does what an RFC allows, in four places.
  1. MM-170. A short idle timeout is stretched to three times the current PTO (RFC 9000 §10.1), which doubles with each PTO that expired. The wait had to end by three PTOs without that.
  2. MM-86, MM-91, MM-93. Replacing the client's IDs at once by Retire Prior To (§5.1.1), the close with INVALID_TOKEN (§8.1.2), and no amplification limit for an address that returned our Retry's token (§8.1.2).
- **Escape**: rows of docs/carryovers.tsv said each of them, and waited for a ruling. The proved clauses (`closes_known`, `gone_waited`) had the right form, so no proof failed; the full statement, `life_ok`, is not proved yet and nothing showed
  that it was narrower than the proved clause.
- **Class**: C6. An unproved clause that asks for more than the RFC, next to a proved one that does not.
- **Fix**: each clause from the RFC's text, cited there: `idle_at(.., true)`, `retire_prior_to` in `frame_ok`, `token_from`, INVALID_TOKEN in `may_close`.
- **Catch**: `critic/closes_lawful.rs` has for each the lawful case accepted, and for the closes and the token the nearest breach refused.
- **Narrowed at the landing**: INVALID_TOKEN had its ground until the handshake was complete, where §8.1.2 says "immediately"; now only while nothing but that close went out (`lemma_token_blamed_late_rejects`).
- **Evidence**: `critic::closes_lawful`; `blind_rest::lemma_may_token`, `attributed::lemma_kept_for` carry the clauses that are proved of the server's lives.
- **Left**: the server itself still answers a stale token with nothing (row `mm-stale-token`).
