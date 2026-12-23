# Two host_names answered with decode_error

Defect: a server_name extension holding two host_names was refused with decode_error. The list parses: RFC 6066 §3's "MUST NOT contain more
than one name of the same name_type" is about its content, and RFC 8446 §6 asks illegal_parameter for a message "which is syntactically
correct but semantically invalid". The refusal was right and its alert was not.

Escape: `rfc_sn_list` was a parser that failed on the second host_name, so `rfc_server_name(d) is None` meant "does not parse, or names two
hosts". `ch_ext_body_bad`, and through it every `allowed_*err` and `rfc_server_abort`, read `None` as RFC 8446 §6's "cannot be parsed", and
the code was proved equal to that. A comment beside the parser quoted RFC 6066; no statement carried its alert.

Class: C7 (a MUST with no clause), in the form "a syntax spec that also judges meaning". Sweep: the other bodies' parsers (`rfc_groups`,
`rfc_sig_schemes`, `rfc_alpn`, `rfc_versions`, `rfc_key_shares`, `rfc_psk_modes`, `rfc_offered_psks`, the cookie and early_data checks) refuse on
lengths alone; duplicate key shares and duplicate extensions were already illegal_parameter.

Catch: `rfc_sn_list` returns every host_name of a list that parses, so syntax and meaning are two predicates: `rfc_server_name(d) is None` is
decode_error and `rfc_sn_twice(d)` is illegal_parameter (`rfc_any_version_ch_two_host_names_abort` in rfc_scope.rs, which
`rfc_server_ch_fields_abort` allows for that alert only).

Fix: both parsers (the whole-message one and the byte-at-a-time one) keep the first host_name and note a second. The alert follows the bodies'
syntax and precedes the version check, as for duplicate extensions.

Evidence: tests `server_name_bounds` and `ch_errors` ("two host_names" and its order rows).
