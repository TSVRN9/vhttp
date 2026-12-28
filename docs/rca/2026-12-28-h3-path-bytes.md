# A `:path` with spaces, controls or a fragment was delivered (cl-hunt-h3, 2026-12-28)

- **Defect**: `rfc_path_ok` checked only that `:path` was non-empty and began with "/" (or was "*" on OPTIONS), and the
  exec twins and the decoder's line summaries followed it. `:path` values "/a b", "/a\tb", "/a HTTP/1.1", "/x#frag",
  "/<a>" and bytes above 0x7E reached the application. RFC 9114 §4.3.1 makes `:path` the path and query of the target URI
  (RFC 3986), which holds none of them, and §4.1.2 makes a request with an invalid pseudo-header value malformed:
  H3_MESSAGE_ERROR. A server behind which these are forwarded as HTTP/1.1 can be made to read them as a second target or
  version.
- **Escape**: the statement was the machine's transcription of a partial check. Row `rfcgap-pseudo-values` asked for the
  leading "/" and was closed with `rfc_path_ok`; acceptance is equality with that function, so no proof saw the rest of
  the value. A test (`pseudo_values`) even required "/a b?*" to be accepted.
- **Class**: a value check narrower than the value's grammar, stated only in our own words.
- **Catch**: `rfc_path_ok` now requires `path_chars(path)` (every byte `path_char`), and `rfc_validate_request`, both
  `validate_request` twins and the line summary `pch` (proved equal to `path_chars` of the decoded value, per byte in the
  decoder and by compute for the static table) are stated against it.
- **Fix**: `path_char` is 0x21..0x7E except `"`, `#`, `<`, `>`. `lemma_request_allowed_err_rejects` refuses "/ " and
  "/#" and does not refuse "/|". `[ ] \ ^ ` { | }` and unchecked percent-encoding stay accepted, because browsers send
  them: open row `clhunt-path-bytes`.
- **Evidence**: tests `path_bytes` (request.rs, through the server's decoder, whole and byte by byte) and `pseudo_values`
  (message.rs). `path_bytes` fails on the tree before the fix.
