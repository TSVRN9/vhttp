# "MUST support server_name" was met by a remark (dq-sni, 2026-12-27)

- **Defect**: no wrong answer on the wire; a MUST with no reason that could be checked. RFC 8446 §9.2 has every implementation support server_name "with applications capable of using it". The server parses the name and does nothing more, and the citation said only "by construction".
- **Ruling**: the server supports the extension by taking and checking it, and has no use for the name in it. HTTP/3 clients do send one (RFC 9114 §3.2); what a server does with it is a MAY (RFC 6066 §3: "MAY use the information contained in the extension to guide its selection of an appropriate certificate"). Two reasons to leave it. A name can choose a certificate, and there is one (`loader::load::lemma_config_wf`). A name can stand for the origin asked, and HTTP/3 has a better word for that: one connection may carry requests for each name of
  the certificate (RFC 9114 §3.3), so every request is judged by its own `:authority` against those names and answered 421 when none covers it (`handler::spec_answer`). Handing the name to the handler would give it something it must not act on.
- **Escape**: the duvet citation counted as met by standing over a parser. A citation shows where a sentence was read, not that a statement has it.
- **Class**: C20 RFC SCOPE, as `2026-12-27-answers-from-a-new-address.md`: a sentence set aside for a reason that no proof keeps true.
- **Catch**: `tls::negotiate::lemma_name_refused_rejects`: the answer to a ClientHello is the same under any name or none, so a server that refuses a name its certificate has not (unrecognized_name), which RFC 6066 §3 permits but no RFC asks for and which would turn away good requests, fails the proof. A
  second certificate chain would break `lemma_config_wf`'s "one", and with it the ruling.
- **Evidence**: `a_name_refuses_no_handshake` (crates/shell/tests/respond_g.rs): a name of the certificate, another, and none.
