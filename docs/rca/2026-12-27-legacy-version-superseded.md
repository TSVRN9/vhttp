# A ClientHello with legacy_version 0x0301, 0x0302 or 0x0304 was accepted (dq-9846-legacy-version, 2026-12-27)

- **Defect**: fixed; in the server. `rfc_client_hello` (step 4), `ch_pick` and the two parsers refused legacy_version up to 0x0300 alone. RFC 9846 §4.2.2: "A server which receives a legacy_version value not equal to 0x0303
  MUST abort the handshake with a "protocol_version" alert."
- **Effect**: a client that breaks a sender's MUST was served. None that conforms is refused now: both RFCs have it send 0x0303.
- **Escape**: the spec was transcribed from RFC 8446, which has the rule for 0x0300 only (Appendix D.5) and allows a server to go on with the rest. RFC 9846 obsoletes it. The quotes gate and duvet compare the code with the text they are given;
  neither knows that the text has a successor.
- **Class**: C20 RFC SCOPE, the other way round: a rule taken from an RFC that no longer holds, so the result is laxer than the RFC in force.
- **Catch**: `rfc_scope::rfc_server_ch_legacy_version_abort` is `!= 0x0303`, and `lemma_rfc_server_ch_fields_abort_rejects` says it for every value: protocol_version alone for any other, no alert for 0x0303. The parsers are proved equal to
  `rfc_client_hello` and that to stay within the rules (`lemma_ch_fields_scope`), so a stricter or a laxer test fails a proof. For the class: every sentence of RFC 9846 with a MUST that RFC 8446 does not have was read against the
  server, docs/areas/cl-dq.md has the table. A gate cannot do this part: that an RFC has a successor is not in the repository.
- **Evidence**: `ch_errs` (crates/tls/tests/client_hello.rs) has 0, 0x0301, 0x0302, 0x0304 and 0xffff; with the old test those five parse.
