# RFC 8446's MUSTs that bind a server, and where each one is met

The statement is `rfc8446_server(cfg, tp, w)` (`crates/tls/src/rfc8446.rs`) over the record `w` of the bytes received and sent, the
secrets, the random draw and the outcome. `QuicServerApi::lemma_wf` ensures it of every connection at every moment, together with

- `v_tls_fed`: the bytes received on the record are the CRYPTO bytes that arrived, per level, from the first on;
- `v_tls_sent`: every CRYPTO frame ever sent carries the record's sent bytes, at its own level and offset;
- `tp_told`: the connection's own transport parameters are what TLS sends, and the client's, those it goes by, are what the record's bytes say;
- `v_tls_failed`: the code TLS ended the handshake with is the one the connection closed with (and `lemma_close_dgram`: every datagram from then on carries it);
- `v_tls_going`, while the connection is open: no alert, all that TLS was given it has read, no CRYPTO byte arrived at a level past
  what TLS read when that level ended (`v_ended_at`), QUIC holds the whole flight, has the client's transport parameters from the flight
  on, and takes the handshake for complete exactly when TLS has verified the client's Finished;
- `v_keys_dropped`: the packet keys of a level that ended are gone.

What the invariant does not say, because it speaks of a moment and not of progress: that a CRYPTO byte that has arrived is given to TLS, or
that a byte QUIC holds leaves in a datagram. The first is in the steps (`receive_step`, `pump_step`: a feed reads what is there, and
`v_has_backlog_spec` stays true until nothing is left); the second in `transmit_step`: a transmit that sends nothing leaves no
CRYPTO byte lost or never sent that a packet may carry (`v_crypto_out`: §8.1's budget, the congestion window, §14.1's padding and the
cap on ranges are what may hold one back, the last only behind another byte in flight).

So "the statement" below speaks of the bytes on the connection, not of a state machine. This file lists every sentence of RFC 8446
(sections 1 to 11 and the appendices) and of RFC 9001 §4 and §8 with MUST, MUST NOT, SHALL or REQUIRED that could bind a server. A
sentence that names the client as the one bound is not listed; what the server does when a client breaks one is.

Names in the second column are spec fns of `rfc8446.rs`, `rfc_scope.rs` and `negotiate.rs`; the statement is built from them.

## This server's choices

Allowed by the RFC, and the reason why many sentences have nothing to bind:

| Choice | What it empties |
|---|---|
| TLS 1.3 only | everything "if negotiating TLS 1.2 or below" (§4.1.2, §4.1.3, §4.2.1, §4.2.3, §D.1 to §D.3): an older ClientHello gets protocol_version (`rfc_tls13_only_server_version_abort`) |
| No PSK, no tickets, no 0-RTT | §2.2, §4.2.9 to §4.2.11 where a PSK is selected, §4.5, §4.6.1, §8, §E.1, §E.5: the statement's ServerHello has exactly supported_versions and key_share, and nothing is sent at 1-RTT (`tx_1` is empty) |
| No client authentication | §4.2.5, §4.2.6, §4.3.2, §4.4.2.3, §4.4.2.4, §4.4.3's receiver, §4.6.2: no CertificateRequest is among the messages sent (`rfc_handshake_msgs`), and a client Certificate is a message out of order |
| One suite, one group, h3 | TLS_AES_128_GCM_SHA256, secp256r1, ALPN h3 |
| QUIC carries the messages | §5 (records), §6's alert records, §6.1, §4.6.3 (KeyUpdate), §D.4: RFC 9001 §4 replaces the record layer, §4.8 the alerts, §6 the key update; see the last table |

## RFC 8446

| § | What is asked | Where it is met |
|---|---|---|
| 2, 4.2.8 | the server's share is in the group of a client's share, listed in supported_groups | `rfc_server_hello_msg` (secp256r1, against `rfc_p256_offer`); `rfc_secp256r1_server_group_abort` refuses a client that does not list it |
| 2 | no application data before the server's Finished is sent | `wire_event`: the application secrets come after the whole Handshake-level flight, or `bad` |
| 2.1, 4.1.1 | nothing in common: handshake_failure | `rfc_aes128gcm_server_cipher_abort`, `rfc_secp256r1_server_group_abort`, `rfc_cert_server_no_chain_abort` |
| 4, 4.4 | messages sent in the order of §4.4.1 | `rfc_handshake_msgs`, `wire_event` |
| 4, 4.1.2 | a message out of order, a ClientHello at any other time: unexpected_message | `rfc_next_message`'s type check, `rfc_awaits_hello`, `rfc_client_finished`'s `stray`. Bytes new at a level that has ended are QUIC's to refuse, with PROTOCOL_VIOLATION (RFC 9001 §4.1.3) |
| 4 | (no limit named) a message longer than 65536 bytes | refused with CRYPTO_BUFFER_EXCEEDED, not an alert: RFC 9000 §7.5 lets an endpoint bound what it buffers, at 4096 bytes or more (`rfc_next_message`, `MAX_HS_BODY`) |
| 4.1.1 | no usable share but the group listed: HelloRetryRequest | `rfc_needs_retry`, `rfc_after_retry` |
| 4.1.2, 9.3 | unknown suites, extensions and other values are ignored | both directions of `rfc_hello_refused`: a ClientHello is refused only by a listed rule, and none reads an unknown value, but for one: the ClientHello after a HelloRetryRequest must repeat an unknown extension unchanged (§4.1.2 names all that may change; docs/rca/2026-12-09-ch2-projection.md) |
| 4.1.2 | compression other than null: illegal_parameter | `rfc_tls13_ch_compression_abort` |
| 4.1.3, 4.2.1 | legacy_version 0x0303, compression 0, supported_versions with 0x0304, nothing else but key_share | `rfc_hello_common` |
| 4.1.3 | the random is random, and independent of the client's | `h.random` is bytes 0 to 32 of the draw, which the caller makes before it parses anything; that the kernel's bytes are random is the shell's premise |
| 4.1.4 | HelloRetryRequest: supported_versions, only extensions the client offered, same suite and version in the ServerHello | `rfc_hello_retry`, `rfc_answers`, `rfc_hello_common` (both messages) |
| 4.2 | answers only to extensions asked for; one of each type | `rfc_answers` for ServerHello, HelloRetryRequest, EncryptedExtensions; no extension in Certificate |
| 4.2 | a recognized extension in the wrong message: illegal_parameter | `rfc_ch_oid_filters_abort` (the only one §4.2's table keeps out of a ClientHello) |
| 4.2 | an extension type twice | `rfc_any_version_ch_dup_ext_abort` |
| 4.2.1, D.2 | the version comes from supported_versions alone; absent, or without 0x0304: protocol_version | `rfc_tls13_only_server_version_abort` |
| 9846 4.2.2 | legacy_version other than 0x0303: protocol_version (RFC 9846 obsoletes 8446, which had it for 0x0300 alone) | `rfc_server_ch_legacy_version_abort`, the one reader of legacy_version |
| 4.2.3, 9.2 | no signature_algorithms: missing_extension | `rfc_tls13_cert_server_missing_ext_abort` |
| 4.2.3, 4.4.3 | RSA signs with RSASSA-PSS, salt as long as the hash; never SHA-1; a scheme the client offered, of the certificate's key | `rfc_cv_content`, `key_scheme`, `spec_cv_signature` (32-byte salt of the draw) |
| 4.2.3, 4.4.2.2 | a chain signed with offered schemes if there is one; SHA-1 only offered, and only when no other chain does | `rfc_chain_choice` |
| 4.2.3 | MD5, SHA-224 and DSA are not used | the CertificateVerify has one of two schemes; a chain with such a signature is refused when the server starts (`loader::load`, `LoadErr::CertSignature`: `scheme_of` gives it no scheme) |
| 4.2.3 | an RSA certificate's key is an rsaEncryption key for the rsae schemes | `loader::load`: the only RSA key type it takes; `key_scheme` signs with rsa_pss_rsae_sha256 alone |
| 4.2.9 | the server does not send psk_key_exchange_modes | `rfc_hello_common` (exactly supported_versions and key_share), `rfc_ee_content` (ALPN and the transport parameters) |
| 4.2.8.2 | the peer's point is on the curve, else illegal_parameter | `rfc_flight_refused` through `flight_kx_allowed_err`; `spec_p256_ecdh` is `None` for it |
| 4.2.9, 9.2 | pre_shared_key without psk_key_exchange_modes: abort | `rfc_tls13_cert_server_missing_ext_abort` |
| 4.2.10 | early_data: one of three answers | the first: it is ignored, the full handshake is made, and QUIC drops the 0-RTT packets (RFC 9001 §4.6.2) |
| 4.2.11 | pre_shared_key last, else illegal_parameter | `rfc_server_psk_not_last_abort` |
| 4.3.1 | EncryptedExtensions right after the ServerHello | `rfc_handshake_msgs`, the first at its level |
| 4.4.2 | a Certificate is sent, its context empty, its list not; the end-entity certificate first | `rfc_cert_content`; that the first certificate holds the signing key's public key: `loader::load` (`CertKeyMismatch`) |
| 4.4.2.1 | status_request_v2 is not acted on | as any unknown extension; no such extension is sent |
| 4.4.2.2 | X.509v3; the key allowed to sign | `loader::load` (`CertVersion`, `CertKeyUsage`) |
| 4.4.3 | CertificateVerify after Certificate, before Finished, over the transcript | `rfc_handshake_msgs`, `rfc_cv_content` |
| 4.4.4 | the client's Finished is verified: decrypt_error | `rfc_client_finished`, `rfc_sha256_client_finished_abort` |
| 4.4.1, 7.1 | transcript, `message_hash`, the secrets | `rfc_flight` (no MUST, but what the peer's check rests on) |
| 5.1 | messages before a key change end on a record boundary | `rfc_levels_read` for what TLS was given, `v_ended_at` for what arrived, on every open connection (`v_tls_going`) |
| 6 | cannot be parsed: decode_error; well formed but invalid: illegal_parameter | `rfc_ch_fields` is `None`, `ch_ext_body_bad`; `rfc_server_ch_fields_abort` |
| 6 | a failed connection's secrets and keys are forgotten | `tls_failed` (qsg/feed.rs) and the wipes on drop; what is not claimed of memory: TRUSTED.md, secret lifetime |
| 6.2 | after a fatal alert the connection closes, and nothing more is sent or received | the record stops at the alert (`wire_step`); `v_tls_failed`: the connection closed with that code |
| 7.4.2 | the shared secret keeps its leading zeros; the all-zero check | `spec_p256_ecdh` gives 32 bytes; the check is for X25519 and X448 |
| 9.1 | TLS_AES_128_GCM_SHA256, secp256r1, ecdsa_secp256r1_sha256, rsa_pss_rsae_sha256, rsa_pkcs1_sha256 in certificates | the choices above; both kinds of key load (`loader::load`) |
| 9.2 | supported_groups without key_share or the reverse, neither of them: missing_extension | `rfc_tls13_cert_server_missing_ext_abort` |
| 9.2 | the extensions that must be implemented, server_name among them | each is parsed (`ch_ext_body_bad`) and used where it applies. The server has one certificate, so server_name selects nothing, and EncryptedExtensions does not answer it: RFC 6066 §3 asks for the answer only of a server that used the name. No name refuses a handshake either: `negotiate::lemma_name_refused_rejects` |
| B | a value marked reserved is not sent, and one received is unknown | the messages sent are given whole by `rfc_handshake_msgs` and hold none; received: as 9.3 |
| B.3.1.4, D.5 | no obsolete group, no RC4, no weak cipher, no Truncated HMAC; legacy_version 0x0300: protocol_version | the choices above; `rfc_answers`; `rfc_server_ch_legacy_version_abort` |
| C.5 | no unauthenticated server | a Certificate and a CertificateVerify are in every flight |
| E.5 | the application can tell when the handshake is complete | `SpecTlsEvent::Complete`; h3 gets no request before it |

Sentences that bind a specification, a middlebox, a registry, an exporter or an application profile (§4.2.10 "future extensions", §5.1
"future content types", §7.5, §9.3's middlebox rules, §11, §E.1's exporters) bind nothing here: there is no exporter.

## RFC 9001 §4 and §8

| § | What is asked | Where it is met |
|---|---|---|
| 4, 4.9 | retransmitted CRYPTO data keeps its level and keys | `v_tls_sent`, first copy and retransmission alike |
| 4.1.2 | HANDSHAKE_DONE as soon as the handshake is complete | quic: `done_sent` in `on_handshake_complete`, `v_owed_clear` in `poll_transmit` |
| 4.1.3 | new data at a level that has ended, or data unread when the next level's keys come: PROTOCOL_VIOLATION | quictls: `qsg_init_ok` and `qsg_log_ok`'s `KeyChange { unread }`; `v_ended_at` in `v_tls_going`: a connection at which such a byte arrived is not open |
| 4.2 | no TLS older than 1.3 | §D.2 above |
| 4.4 | no post-handshake CertificateRequest | `tx_1` is empty |
| 4.6.1, 4.6.2, 4.9.3, 8.3 | 0-RTT | no ticket is sent, no 0-RTT key exists, and a 0-RTT packet is dropped unopened (`rfc_unprotect`), CRYPTO frame or not |
| 4.8 | every alert is fatal | `v_tls_failed`: the connection closed with 0x0100 + the alert |
| 4.9 | new data at the highest level | each message of the flight at its own level (`rfc_flight`); STREAM frames at 1-RTT only (quic) |
| 4.9.1 | Initial keys go with the first Handshake packet processed, and nothing is sent at Initial after | quic: `initial_ended`, `v_transmit_ok` (a packet is sealed at a live level only); the keys: `v_keys_dropped` |
| 4.9.2 | Handshake keys go when the handshake is confirmed, for a server when it is complete | quic: `live_h` ends in `on_handshake_complete`; the keys: `v_keys_dropped` |
| 8.1 | ALPN; without h3, 0x0178 | `rfc_quic_h3_server_alpn_abort`; `rfc_ee_content` |
| 8.1 | the protocol selected must work with the QUIC version in use | h3 (RFC 9114), and QUIC version 1 is the only one spoken (quic: version negotiation) |
| 8.2 | our transport parameters are sent; without the client's, 0x016d | `rfc_ee_content`, `tp_told`; `rfc_quic_ch_no_transport_params_abort`; a ClientHello without TLS 1.3 ends in protocol_version whether it has them or not, so none is accepted without (`rfc_quic_hello_ends`, in `lemma_hello_exact`) |
| 8.2 | the extension outside QUIC | this TLS runs under QUIC only |
| 8.4 | (SHOULD) a non-empty legacy_session_id: PROTOCOL_VIOLATION | `rfc_quic_server_session_id_abort` (a TLS 1.3 offer; an older one has protocol_version) |
