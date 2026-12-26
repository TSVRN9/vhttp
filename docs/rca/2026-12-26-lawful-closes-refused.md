# Closes and waits of a lawful server that the statement refused (MM-167 to MM-170, MM-86, MM-91, MM-93, cl-redteam, 2026-12-26)

- **Defect**: `master.rs` refused a server that does what an RFC allows, in seven places.
  1. MM-167. It closes for a frame, as RFC 9000 lets it, and stops there; a frame behind that one in the same packet breaks a rule. `reason_ok` asked for that rule's code.
  2. MM-168. It closes with KEY_UPDATE_ERROR before it reads the frames of the packet, or after it had dropped the packet that began the generation. `may_close` asked for a packet that parses and one that was opened.
  3. MM-169. Packets to an ID the client had retired were not counted as failed ones; and a server whose keys are worn could not close when the client acknowledged our newest keys and never used its own, though
     RFC 9001 §6.1 keeps the server from another update.
  4. MM-170. A short idle timeout is stretched to three times the current PTO (RFC 9000 §10.1), which doubles with each PTO that expired. The wait had to end by three PTOs without that.
  5. MM-86, MM-91, MM-93. Replacing the client's IDs at once by Retire Prior To (§5.1.1), the close with INVALID_TOKEN (§8.1.2), and no amplification limit for an address that returned our Retry's token (§8.1.2).
- **Escape**: rows of docs/carryovers.tsv said each of them, and waited for a ruling. The proved clauses (`closes_known`, `gone_waited`) had the right form, so no proof failed; the full statement, `life_ok`, is not proved yet and nothing showed
  that it was narrower than the proved clause.
- **Class**: C6. An unproved clause that asks for more than the RFC, next to a proved one that does not.
- **Fix**: each clause from the RFC's text, cited there: `stopped_short`, `keys_misused`, `packets_for` with `gen_got(a) < gen_sent(a)`, `idle_at(.., true)`, `retire_prior_to` in `frame_ok`, `token_from`, INVALID_TOKEN in `may_close`.
- **Catch**: `critic/closes_lawful.rs` has for each the lawful case accepted, and for the closes and the token the nearest breach refused.
- **Evidence**: `critic::closes_lawful`; `blind_codes::lemma_key_update`, `blind_rest::lemma_may_token`, `attributed::lemma_kept_for` carry the clauses that are proved of the server's lives.
- **Left**: the server itself still answers a stale token with nothing (row `mm-stale-token`), and what is not proved of its closes is in rows `mm-close-aead`, `mm-close-ids` and `mm-close-milder`.
