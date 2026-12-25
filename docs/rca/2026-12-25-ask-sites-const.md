# Fns the byte gate never read, as a `const` came next (2026-12-25, cl-m3)

- **Defect**: `tools/ask_sites.py` took the first brace group at the end of a fn's text for its body, and a fn whose text did
  not end in one for a declaration. The text of a fn runs to the next `fn`, `type`, `impl`, `use` or `mod`, so a `const` or
  `static` behind the body hid it. Ten exec fns were hidden, among them `stateless::version_negotiation`,
  `crypto::siphash24_16`, `serialize_ecdsa_der_cap` and the loader's `v6_key`. As `version_negotiation` counted as a fn that
  allocates nothing, `vn_part` could state that it asks for no bytes, while it makes a packet of at most 521 bytes and copies
  two IDs. That clause was on phase-cl-m3 only, for one day, and nothing rested on it.
- **Escape**: a declaration passes in silence, and the gate did not say how many exec fns with a body it had taken for one.
- **Class**: C1 (a statement beyond its evidence): a checker that passes over what it cannot read.
- **Catch**: the body is now the first brace group that no clause goes on after (a `,`, an operator, `ensures` and the like),
  whatever follows it. A group misread as the body leaves the rest of the signature in it, so a fn is never taken for a
  declaration because of what comes after it.
- **Evidence**: the ten are read; the gate then named `vn_part`, which now reports and states `m_vn()`. Demo "ask-sites: a
  buffer in a fn that a const follows" fails on the old script.

## The same class again, the same day: `else`

- **Defect**: the list of what goes on after a brace group had no `else`, so in a clause `x == if c { .. } else { .. }` the group behind the
  condition was taken for the body, and the innermost block around a step was sought from there. A step counted as reported by
  a report in another block. `record_packet` copied a connection ID and stated that it asks for nothing;
  `validate_hs_path_b` and `packet_recorded_b` above it stated too little. A path added by a datagram (`admit_count`, 64 bytes) was reported by nobody.
- **Catch**: `else` is in the list. Demo "ask-sites: a buffer in a fn whose clause has an if-else". Ten steps came up; all report now, and the clauses
  above them say it (`m_cid`, `m_pns`, `m_new_path`). No cap moved.
