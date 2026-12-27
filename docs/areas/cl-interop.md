# cl-interop: the shipped server against real HTTP/3 clients

Branch `phase-cl-interop`, 2026-12-27. The server is the shipped binary (`os`, scripts/ct-lib.sh `shipped`), client and server on one machine of four cores, over loopback. Loss, reordering, duplicates,
corruption and changes of address come from a UDP proxy between the two.

## What was run

| Client | Runs that passed |
|---|---|
| quic-go | 1 to 5,000 requests, up to 100 at a time; bodies of 5 MB (405); loss 5% and 20%, reordering, duplicates, corruption; fields of 10 kB; fields of 60 kB and more get 431 |
| aioquic | 500 requests at once; ten key updates; cancelled requests; bodies up to 3 MB; every method; version negotiation from v2 to v1; the idle timeout; resumption declined and the full handshake done; 150 connections one after the other; Retry from eight half-open handshakes on |
| ngtcp2 | a key update every 5 ms; a change of address, with a new connection ID and without; 10% loss; small windows; uploads |
| quiche | loss, migration, POST |
| curl | 500 requests at once, PUT, HEAD |
| Chromium | 300 fetches at once, POST |
| h2load | 20,000 requests on one connection and on 50; 3,000 on 100 |
| h3spec 0.1.15 | 83 of 86; one pending (0-RTT); two judged below |

Shutdown under load: a GOAWAY, requests after it get H3_REQUEST_REJECTED, those accepted are answered, the process ends within 5 s; idle, within 10 ms.
Refused by design: clients that offer only AES-256 or ChaCha20, or only X25519.

The two of h3spec, neither a defect. A KeyUpdate glued behind the client's Finished: it expects 0x10a, we close with PROTOCOL_VIOLATION, since the bytes come in the Handshake level where RFC 9001 §4.1.3 has nothing left
to read. A GOAWAY of a declared length 2^30: it expects H3_EXCESSIVE_LOAD, we close with H3_FRAME_ERROR, since a GOAWAY holds one varint (RFC 9114 §7.1).

## What failed

| Failure | State | How the theorem missed it |
|---|---|---|
| P-256 and AES did 17 and 19 times the work needed: a crowd waits, the kernel drops its datagrams | fixed, docs/rca/2026-12-27-crypto-slow-as-proved.md; more in row clio-crypto-speed | a datagram the kernel drops is in no log; the cost bound was true and nobody held it against the job |
| A crowd's first flights overflow the socket's default buffer | fixed (SO_RCVBUF), the same RCA | the same |
| A client's fifth address is dropped for ever | 16 addresses now; the class is open, row sc-cf-path-evict; docs/rca/2026-12-27-rebound-client-shut-out.md | the clause was written from the table's size |
| A client that is refused (table full, 64 handshakes, stopping) hears nothing and waits for its own timeout | open, row bind-maxconns | the statement says that a refusal sends nothing; §5.2.2 is a SHOULD |
| Sixteen connection IDs in a connection's life | open, row clio-cid-lifetime | the statement gives the number issued as the code has it; §5.1.1 is a SHOULD |

## Measured

@@TABLE@@
