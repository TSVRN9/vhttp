# Area: a hostile client and the server's resources (cl-dos)

Rows bind-retry, bind-maxconns and mem-per-address of docs/carryovers.tsv. The rule: do what quiche and quinn do.

## What a client that has shown nothing gets

| Its Initial arrives when | The answer |
|---|---|
| fewer than 8 handshakes are in progress | a connection |
| 8 or more are, and it has no token of ours | a Retry; no signature is computed |
| the table holds 102, or (with a valid token) 64 handshakes are in progress, or the server is stopping | a CONNECTION_CLOSE with CONNECTION_REFUSED |
| its token is one of ours that has expired or was sent to another address | a CONNECTION_CLOSE with INVALID_TOKEN |

A close keeps no state, is one Initial packet under the client's Initial keys and is no longer than the datagram it answers, so it amplifies
nothing (`quic::refusal`, `shell::refusal`). quinn's `Endpoint::initial_close` does the same. The statement: `theorem::refused_sent` in the step,
`master::close_made` over the run. A server that closes with no reason is refused (`critic::caused::lemma_close_without_reason_rejects`).

## The token key and the secret-reach check

The key of the Retry token is not a source of that check (row bind-retry, open). Its marks for global pointers follow each fn once for all its
callers: a promoted constant in `quic::tp::put_server_end` goes through `Vec::<u8>::as_slice` into `sha256_cat` and `compress`, and the key's
one read and its message pass through the same calls. Changing what `sha256_work` passes does not help.

## Slots

A silent client is let go by its idle timeout, which has no probe backoff (row mm-idle-endless) and is at most ten minutes (`params_ok`). The
55.6 minutes that row bind-maxconns named came from the backoff. No slot is taken from a live connection for a new one: neither quinn nor quiche
evicts.

## Slots one address holds

No limit yet (row mem-per-address, open: our server is the application). quinn-proto 0.11.19 and quiche 0.30.2 have none in their endpoint and connection code. Both leave such a policy to the
application (quinn's `Incoming::refuse`). A client that completes handshakes can therefore hold all 102 slots, each until its idle timeout ends if
it stays silent, and longer if it keeps talking. Many clients behind one address look the same as one hostile host: h2load opens 100 connections
from one.

## Handover: what reads differently

| Item | Now | Why |
|---|---|---|
| `theorem::initial_ok` | a stopping server and a refusal send `refused_sent`'s close; nothing but a connection's own refusal is silent | RFC 9000 §5.2.2, §8.1.2 |
| `master::sent_for`, `retry_first`, `stateless_at`, `taken::sent_by`, `lifted::sent_how` | one more disjunct, the close (`close_made`, `close_bytes`, `refused_by`, `closed_how`) | the close is a datagram sent with no connection |
| `lifted::lemma_lift_sent`, `lemma_lift_first` | require `run_ok` | the close's proof reads the unit that sent it |
| `units_g::routes::lemma_od_fresh` | ensures `d.len() >= MIN_INITIAL_DATAGRAM` in place of the table's room | a new connection is routed though the table is full, to be refused |
| `quic::route` `opens_connection`, `opens_part` | no table room needed | the same |
| `units_g` `lemma_new_pre` | requires the room itself | the route no longer says it |
| critic `lemma_uncaused_rejects`, `lemma_retry_to_first_rejects`, `lemma_retry_unlawful_rejects` | require `!close_made` | a close is now a lawful cause; `lemma_close_without_reason_rejects` refuses one with none |
| critic `lemma_refused_unasked`, `unheard` | `!stop` in place of `!(Retry)` | a refusal is now owed a close |
| critic `lemma_no_load`, `untokened` | requires `initial_of(d) is Some`; a stale token is no longer untokened | it is owed a close |
