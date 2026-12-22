# ct-binary failed on LLVM's module-hash suffix

- **Defect**: `scripts/ct-binary.sh` listed an anonymous constant that one of crypto's units imports from another by its
  symbol name, `anon.<hash>.<n>.llvm.<number>`. The gate went red three times (2026-12-09 TLS-CF, 2026-12-22 batches 1 and
  3) with no change in crypto's code or constants, and each time the file was re-pinned by hand. The audit's 2026-12-11 COST
  and 2026-12-22 batch 4 records re-pin the suffix alone too. The failure of 6e462298 against the file of 40ba40d9 was
  reproduced here: every function digest is equal and so is the content of both constants.
  The parts of the name:
  - `anon.<hash>.<n>`: LLVM names a nameless private constant so before ThinLTO. By LLVM's NameAnonGlobals pass `<hash>` is
    an MD5 of the names the unit exports and `<n>` a counter. Neither moved in the experiments below. They do move when the
    unit gains an exported fn or a constant (cl-cryptotr: 172 became 177); the digests of functions that use an
    `anon.<n>` move with the counter.
  - `.llvm.<number>`: crate-local ThinLTO promotes a private symbol that another unit now uses, and makes its name unique
    with the first 64 bits of the defining unit's module hash, a hash of that unit's whole bitcode. **This part is unstable.**
    The bitcode holds the line and column of every panic site in the unit, so any edit that moves a line of crypto's source,
    a ghost lemma or a comment included, changes the number for every constant the unit exports.
  - Measured (the shipped flags, crypto alone, `-C save-temps`): between 40ba40d9 and 6e462298 the defining unit's bitcode
    differs only in the line numbers of panic locations, and the number changed. One comment line added at the top of
    `mont.rs` changes it. A comment line added to every file of byteq, and a new `pub fn` in byteq, do not: the bitcode is
    then equal. So the trigger is crypto's own source text, not other crates'. That the number is the module hash is from
    LLVM's naming scheme and these runs; it was not recomputed from the bitcode.
- **Escape**: the function digests already dropped `.llvm.<number>` (the normalisation in `splitfns`), but the `I` lines,
  added on 2026-11-17, took `nm`'s names raw. The 2026-12-09 record put the diff down to the suffix and re-pinned instead
  of fixing the gate. No gate demo rebuilt with only the suffix changed.
- **Class**: C13 (a gate matches by a name that is not the thing's identity). The harm is a red gate that means nothing,
  which teaches people to re-pin without reading.
- **Catch**: `tools/ct_anon.py`. The `I` line keeps `anon.<hash>.<n>` and replaces `.llvm.<number>` with the constant's
  section, size and a sha256 over its bytes, relocations and the data they point to, read from the object that defines it.
  It is a script because it reads object files, which no proof sees; the gate stays an unproved script and an open item in
  TRUSTED.md.
- **No difference lost but the suffix**: the old line was the label `anon.<hash>.<n>` and the suffix. The new line holds the
  same label, so two builds whose old lines differ in anything but the suffix differ in their new lines too, and two
  imports that differ only in the suffix fail the gate instead of merging. Every other line is written as before. New
  failures: a changed byte, size, section or relocation, and a constant with no definition or two.
- **Limits**:
  - The suffix was also an accidental signal that something in the defining unit's bitcode changed, such as a data table
    whose bytes no digest covers (the audit's "Data" limit). It fired only when a unit's constant was imported, and could not
    be told from a moved comment. That signal is gone; hashing crypto's data sections would replace it.
  - An imported panic location in crypto's own source would change content when its line moves, and the gate would fail.
    Both of today's are in vstd.
  - The path strings hold `CARGO_HOME`, so the two lines depend on it, as three function digests already did.
- **Evidence**: gate demos "ct-binary: only the .llvm suffixes change" (passes), "an imported constant's content changes
  (byte)" and "(string)", and "an imported constant is defined nowhere" (fail) in scripts/gate-demos.sh; the old script on
  6e462298 failed on the two `I anon` lines only (docs/crypto-binary-audit.md, record of 2026-12-22).
