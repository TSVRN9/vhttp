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
| A client that is refused (table full, 64 handshakes, stopping) hears nothing and waits for its own timeout | fixed since (row bind-maxconns, cl-dos) | the statement said that a refusal sends nothing; §5.2.2 is a SHOULD |
| Sixteen connection IDs in a connection's life | open, row clio-cid-lifetime | the statement gives the number issued as the code has it; §5.1.1 is a SHOULD |

## Measured

Before: main at 2149674ea. After: b9b99dc3f. The same runs one after the other on the same machine, which the client shares; the server has one thread. Throughput is limited by the server's CPU in every row but the bursts.

| Run | Before | After |
|---|---|---|
| quic-go, one connection, 100 requests at a time | 1,740 requests/s, median 57 ms | 7,825 requests/s, median 13 ms |
| h2load, one connection, 50 at a time | 641 requests/s | 4,109 requests/s |
| h2load, 50 connections, 10 at a time each | 525 requests/s, 395 datagrams dropped by the kernel | 3,262 requests/s, none dropped |
| h2load, 100 connections at once, one request each | 5.5 s, 3,360 ms of CPU, 411 dropped | 1.2 s, 290 ms of CPU, none dropped |
| h2load, 100 connections, 30 requests each | 381 requests/s, 378 dropped | 2,144 requests/s, none dropped |
| ngtcp2, an upload of 10 MB (answered 405, read to its end) | 11.6 s | 1.75 s (5.7 MB/s) |

CPU for one handshake with a P-256 certificate and one request: 34 ms before, 2.9 ms after.
The second left in the burst is the clients above 64 handshakes in progress, who were refused in silence and sent their Initial again after a second; they now get CONNECTION_REFUSED (cl-dos), which these runs do not measure.

Memory (resident): 3.3 MB idle; 4 to 5 MB with one busy connection, an upload of 10 MB included; at most 29 MB with 50 connections and 41 MB with 100 (24 and 31 before: sixteen paths, and more requests in flight at a time). It levels off: ten rounds of 100
connections with 3,000 requests each, then 100,000 requests on one connection, stay at that peak of 41 MB, 33 MB resident at the end.

A client behind a NAT that takes a new port every 100 ms, 100 requests: before, 22 answered and the connection dead; after, 100 answered over 12 changes.

Everything at once (merged head 62ef05ca8's server): 48 quic-go connections of 400 requests, 8 at a time, through 3% loss each way, 10% held back 8 ms, 5% duplicated, 2% corrupted and a new port every 5 s: 19,200 of 19,200 answered in 8.4 s, 24 MB
at most. SIGTERM with 20 connections of 20 requests each under way: 13,975 answered, 188 refused with H3_REQUEST_REJECTED, the rest never sent after the GOAWAY; the process ended after 2.9 s.
Every scenario of the first table's proxied runs was repeated on that build; those that had failed for want of a path or of CPU (a new port every 400 ms, 130 connections at once) pass.

After the merge of cl-wake (897e215f6) every proxied run was repeated once more, with the same answers from each client; SIGTERM under 50 requests at a time ended the process after 0.4 s.

Where the time goes now (perf, a mixed load): GHASH 19%, `mont_mul` 15%, the AES S-box 9%, the rest of AES 7%, SHA-256 6%: row clio-crypto-speed.
Since then (cl-speed): GHASH and P-256 are sped up; the profile now is in docs/areas/cl-speed.md.
