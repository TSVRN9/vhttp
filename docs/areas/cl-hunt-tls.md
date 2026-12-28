# cl-hunt-tls: audit of TLS 1.3 and the certificate and key loader

Read at 6483048ca, as an attacker would, against RFC 8446, 9001 and 9000. No defect was reproduced, so there is no fix, RCA or new row.

## Read, and held
- ClientHello: field and extension grammars and their bounds, the check order, required extensions, the CH2 comparison.
- Negotiation: ALPN, chain and scheme choice, the secp256r1 share and HelloRetryRequest.
- Flight and Finished: point validation, the three random fields and how the shell fills them, the CertificateVerify content.
- Glue: CRYPTO left unconsumed at a key change, late Initial CRYPTO, 1-RTT CRYPTO behind Finished, alert and transport code spaces.
- Loader: the key file read, PEM, DER lengths and integers, the chain checks, keyUsage, the names and how an authority matches them.

## Not read
- crates/quictls beyond the TLS glue and the stash: key update, resets, connection IDs, accept, close.
- big, pratt, pkcs8, addr, args, the trie and most of x509 in the loader; crates/crypto.
- No Verus run, no fuzzing, no new test.

`cargo test -p tls -p quictls -p loader` passes at 6483048ca.
Already open and seen again: op-cert-validity, bind-retry.
