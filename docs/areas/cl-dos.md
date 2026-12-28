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

No limit, as decided: quinn-proto 0.11.19 and quiche 0.30.2 have none in their endpoint and connection code. Both leave such a policy to the
application (quinn's `Incoming::refuse`). A client that completes handshakes can therefore hold all 102 slots, each until its idle timeout ends if
it stays silent, and longer if it keeps talking. Many clients behind one address look the same as one hostile host: h2load opens 100 connections
from one.
