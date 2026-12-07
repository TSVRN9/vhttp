# TRUSTED's CT check scope row did not list everything the key file's bytes reach (2026-12-07, CT-TAINT)

- **Defect**: the row lists, in prose, what runs on shell's secrets outside the ct-check roots: the DER parse on
  `der_shape`'s output, the PEM/base64 decode (sc-load-pem-ct), `key_x`'s branch on the verdict and `pkcs8`'s branch on
  the version bit. The new secret-reach check (carryover sc-ct-taint-reach), run over every shipped dump from the key file's
  bytes in `shell::load::keyfile_x`, found 152 reached fn paths (173 instances) outside the roots; the row named 14 of them (the 12
  PEM/base64 fns of sc-load-pem-ct, `key_x`, `pkcs8`) and not the other 138. None is a new
  constant-time violation; each one's reason is now an entry of tools/ct-driver/taint.txt. They are:
  - shell: `load`, `keyfile_x` (the PEM split), `label_is` and `der::bytes_eq` (the block labels), `pratt::key_cert`,
    `big::pad` (d padded to n's length: the lengths are the public shape);
  - tls: the config build, which holds the key beside the public chains (`build_config`, `mark_schemes`, `build_table`,
    `build_masks`, `one_masks`, `key_scheme_of`, `SchemeTable::mask_add`, `build_cert_msgs`; they read the key's type,
    which the certificate names, never its value) and `p256_signing_key` (the validity verdict of the root
    `p256_public_key`);
  - std: the allocator, drops, copies and element access on the secret buffers, whose work depends on lengths only.
  The check also needs nine reviewed `public` nodes to stop where a value derived from the key file is public: the DER
  shape in `pkcs8` and `key_cert`, the RSA modulus and exponent in `key_x`, the public key in `load`, `check_nodes`'s
  layout and the certificate chain in tls's Certificate serializer.
- **Escape**: the row was written from the roots' inputs backwards (SH-CT, SH-LOAD), and code that only moves, copies,
  allocates or frees secret buffers, or reads the key's type, did not read as "running on secrets". Nothing followed the
  bytes forward, and no gate read the row for completeness (the C1 class of docs/rca/2026-12-07-ct-scope-pem-unlisted.md).
- **Class**: C1 DOC-OVERCLAIM.
- **Catch**: caught now for the key file's bytes. scripts/ct-check.sh runs `ct-front taint=tools/ct-driver/taint.txt,...`
  over every shipped dump and fails unless every reached fn is a root, reached only at its declared-secret parameters, or
  an `exclude` entry with its reason, and unless no `source`, `public` or `exclude` entry is stale. The check is
  `ctmir::taint_vd::taint_pipeline`, proved in Verus: `Ok((_, true))` implies `taint::taint_sound`, a closed reach over each
  dump's calls, drops, assignments and writes through non-free locals whose every reached fn is allowed. Its fixtures
  (tools/ct-fixtures/taint) and gate demos (scripts/gate-demos.sh "taint: ..." cases) fail on an unlisted fn, a root's
  public parameter reached, a stale entry, a call through a fn pointer and a write into a static. The reach follows data
  flow only (ruling CTT-R2): a value an excluded fn computes under its own branches on a secret and passes on is covered by
  that exclusion's reason, not followed (the PEM/base64 entries say outright that they branch on secret characters); a
  root's branches are ct-check's. Three kinds of reviewed claim remain: the source's placement (CTT-R1: nothing before
  `keyfile_x` works on the key bytes beyond reading them), the 9 `public` nodes, and each exclusion's reason. The other
  secrets of the server (traffic secrets in tls, quictls and quic) are not yet sources: carryover sc-ct-taint-sources.
- **Evidence**: before this change, ct-check had no step that read the row. With every `exclude` line removed from
  tools/ct-driver/taint.txt, the shipped taint run (11 dumps) exits 3 with 173 `fail unlisted` lines, 152 distinct paths,
  exactly the 152 `exclude` entries (run 2026-12-07 on 5ba556dc).
