# cl-dq: conformance rows of the shipped server

Rows `dq-9846-legacy-version`, `dq-self-issued-anchor`, `dq-local-addr`, `dq-sni`. RCAs: docs/rca/2026-12-27-*.md.

## RFC 9846 against RFC 8446

Read 2026-12-27: every sentence of RFC 9846 with MUST, REQUIRED or SHALL whose words RFC 8446 does not have (53). Those that bind only a client, the author of an application profile, TLS 1.2, PSK, tickets, 0-RTT, client
certificates or TLS's own KeyUpdate and record layer (QUIC has neither, RFC 9001 §4, §6) are left out; the rest:

| RFC 9846 | Rule | Server |
|---|---|---|
| 4.2.2, E.5 | legacy_version other than 0x0303: protocol_version | `rfc_server_ch_legacy_version_abort` (fixed here) |
| 4.2.1 | no share for the group selected: HelloRetryRequest | as RFC 8446 §4.1.1 (`rfc_negotiate`) |
| 4.2.2 | compression exactly one zero byte | as RFC 8446 (`rfc_tls13_ch_compression_abort`) |
| 4.3 | data left after an extension's structure: decode_error | `ch_ext_body_bad`: each recognized body's grammar takes the whole of it |
| 4.3 | no extension response the client did not ask for | as RFC 8446 §4.2 (`rfc_answers`) |
| 4.3.7 | no duplicate in the named_group_list | the sender's rule; the server sends no supported_groups |
| 4.3.8 | no key share reused across connections | the share's key comes from the connection's own draw, and no draw is in two lives (`shell::fed_once`) |
| 4.3.8 | the peer's reuse is permitted | nothing compares shares across connections |
| 4.5.1.2 | digitalSignature, and a key that fits the scheme | as RFC 8446 (`load::spec_chain`, `rfc_cv_content`) |
| 4.5.1.2 | a chain signed as the client advertised, if there is one; no SHA-1 it did not | as RFC 8446 (`rfc_server_chain_sendable`) |
| 7.4.2 | the ECDH secret's leading zeros stay | 32 octets always, as RFC 8446 §7.4.2 |

The specification file stays RFC 8446 until the citations are moved in one step; RFC 9846 is quoted in plain comments.

## The local address (dq-local-addr)

A connection has one address of the server's, that of its first datagram. Down the crates: `path_for` finds no path for another (`path_astray`); the unit drops it (`theorem::elsewhere`, `shut_out`); the slot's addresses share it (`slot_paths::addrs_apart`);
path 0's is where the life began (`birthplace::homes`); so each datagram of the life leaves from there (`stays.rs`, `master::stays_home`). `takes_from` asks for no answer to one that came elsewhere (`at_home`).

## server_name (dq-sni)

Ruled: no use for it here. docs/rca/2026-12-27-server-name-has-no-use.md.
