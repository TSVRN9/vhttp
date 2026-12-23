# A fallback chain with SHA-1 sent where one without it was configured

Defect: when no configured chain is signed only with schemes the client offered, `rfc_select_chain` took the first chain whose SHA-1
signatures were offered, in configuration order. With chain 0 signed by {rsa_pkcs1_sha1, rsa_pkcs1_sha384}, chain 1 by {rsa_pkcs1_sha512}
and a client offering only rsa_pkcs1_sha1 for certificates, the server sent chain 0. RFC 8446 §4.2.3: "TLS 1.3 servers MUST NOT offer a
SHA-1 signed certificate unless no valid certificate chain can be produced without it"; §4.4.2.2: the fallback chain "SHOULD NOT use the
deprecated SHA-1 hash algorithm in general".

Escape: the exec code was proved equal to `rfc_select_chain`, which is a search and not a rule: both RFC sentences were quoted on it, and
no statement said what the chain it finds must satisfy. The code and the spec had the same gap, and the test of §4.2.3 used a client whose
offer some chain fits.

Class: C7 (a MUST with no clause). Catch: `rfc_chain_choice` (crates/tls/src/negotiate.rs) states the MUSTs of the chosen chain against
every other chain, without the search, and `theorem_select_chain` proves them of `rfc_select_chain`, with the reverse: no chain is found
only when none may be sent.

Fix: a pass for chains with no SHA-1 at all, before the last resort of an offered SHA-1.

Evidence: `theorem_select_chain` fails to verify against the old three passes; test `chain_selection` has the case above.
