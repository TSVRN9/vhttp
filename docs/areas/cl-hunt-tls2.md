# cl-hunt-tls2: what cl-hunt-tls left unread in quictls, and the loader's RSA arithmetic

Read at e1c05bfa0, against RFC 9000, 9001 and 8017.

## Found and fixed
- The clause of `on_reset_candidate` did not ask a Closing connection to drain (docs/rca/2026-12-28-reset-while-closing.md). The code did.

## Read, and held
- Key update (`quic::key_phase`, `quictls` `seal`, `kp_timeout`): which keys a phase bit picks, each KEY_UPDATE_ERROR refusal (§6.2, §6.4), when we initiate (§6.1, §6.5, §6.6), when the previous keys go.
- Stateless reset: whose tokens are compared, the constant-time scan, the datagram path that gets there.
- `accept`: what it may refuse (`allowed_accept_err`: 1200 bytes, an 8 to 20 byte connection ID). `end`, `goaway`, `retire`.
- Loader RSA (`load::big`, `load::rsakey`): no trusted item; each operation's `ensures` is the exact integer result, `rsa_arith_ok` returns `rsa_arith` exactly, and `lemma_rsa_wf` gets `rsa_key_wf` from it and the certificate's primes.

## Not read
- `quictls::cids` and `quic::cid` (issue and retirement of connection IDs) past the reset tokens.
- `pratt`, `pkcs8`, `addr`, `args`, the trie and most of `x509` in the loader; `crates/crypto`.
