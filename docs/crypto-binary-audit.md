# Binary constant-time audit of crates/crypto (main at 8519022)

**Status at ccd5a8f.** The body below is the audit of 8519022, unedited. Since then the shim is deleted (F2 and G1 are obsolete; the "Phase 5" deployment line it quotes is superseded by TRUSTED's RSA row). F1 is closed by `#[inline(never)]` on `scalar_in_range`. The shipped rlib was then 2 units (1 since 2026-11-16, see Gate records); 7 of the 30 functions changed and were re-read, the other 23 have the same opcodes. The RSA read is the next section. Where the bodies below say verify.sh re-checks none of this, they predate the gate in the next section. Where they say no timing was measured, they predate "Timing tests" below.

## Gate (Phase 7a)

`scripts/ct-binary.sh`, run by `verify.sh`, which prints `binary ok (<n> fns)`. It detects change in the object code read here, not leaks: a passing gate means the shipped code is the code read, not that the code is constant time. Nothing mechanical ties `--update` to a read beyond the commit tripwire below: the read itself is on trust.

**What it checks.**

- It runs the shipped build (since Task 16, FD-6; before it, a plain workspace `cargo build --release --locked`): `scripts/ct-lib.sh`'s `shipped`, i.e. `RUSTC_BOOTSTRAP=1 cargo --config .cargo/shipped.toml build --release --locked -p server` under `tools/ct-driver` as the workspace wrapper (built into `target/ct-binary/driver`, named `ct-driver` through `PATH`; cargo hashes a wrapper's path into every crate's `-C metadata`, so a bare name keeps the digests independent of the checkout path), in `target/ct-binary` (fixed, not configurable). It reads `release/deps/libcrypto-*.rlib` and each other workspace crate's rlib there, exactly one each. The dir is kept warm behind a content stamp: a sha256 over every non-test file under `crates/` (`crates/*/tests` and `crates/*/target` excluded), `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `.cargo/` (the shipped flags) and `tools/ct-driver/` (the dumper runs rustc in-process, and cargo does not fingerprint a wrapper's content). Any change to that content wipes the dir, so the build is fresh whenever a source changed, whatever its mtime (cargo alone trusts mtimes for path packages). Otherwise the build is warm, and cargo's fingerprints cover toolchain and profile changes.
- It refuses to run if `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, `CARGO_BUILD_*`, `CARGO_PROFILE_*`, `CARGO_TARGET_*_RUSTFLAGS`, `CARGO_UNSTABLE_*`, `CARGO_INCREMENTAL`, `RUSTC`, a `RUSTC_*WRAPPER` or a `CT_*` variable other than `CT_TARGET_DIR` and `CT_OUT` (the driver's inputs) is inherited. The repo's own `.cargo/config.toml` (`[env] RUSTC_BOOTSTRAP`) and `.cargo/shipped.toml` are in the stamp; it does not look at cargo config files outside the repo, `CARGO_HOME` or `RUSTUP_TOOLCHAIN` (none is in use today). In normal mode a build they change shows as a digest diff, but `--update` would record it as if it were the shipped build.
- The rlib holds only `lib.rmeta`, `lib.rmeta-link` and `.rcgu.o` units, and the unit count equals the `units` line of `docs/crypto-binary-digests.txt`, today 2 (1 from 2026-11-16 to 2026-12-07). The `objdump` line records `objdump --version`, because the digests hash objdump's text: a binutils update (a distro rebuild included, since the line carries the package release) can move every digest with no code change, and the message then points to update protocol step 7.
- It disassembles each unit with `objdump -dr --no-show-raw-insn -C`, splits the output per function symbol and normalises each function. It then diffs one `<sha256> <symbol>` line per function against `docs/crypto-binary-digests.txt`. That covers every function in the rlib's units: 144 in 1 unit since the merge with Task 16's shipped build (2026-12-02, 102 of them ghost stubs), 39 from 2026-11-17 (49 in 2 units at ccd5a8f's source, which included 9 `alloc`/`vstd` instantiations, read below, that are no longer in crypto's object).
- Normalisation:
  - drops the file-format and section headers, which carry paths and mangled crate hashes;
  - drops each line's offset column and objdump's `# ...` comments;
  - strips `.llvm.N` suffixes, the per-unit hash in `anon.<hash>.N` and `.Lanon.<hash>.N`, and the function ordinal in `.LCPI<k>_N`;
  - squeezes blanks.

  Opcodes, operands (function-relative jump and call targets included) and relocations stay. Section-symbol relocations (`.text._RNv...`) keep the mangled crate hash, and the `anon.N`/`.Lanon.N` counters stay: both fail closed.
- Dependents: every other workspace rlib in `target/ct-binary/release/` (its `.rcgu.o` units only) must define no symbol whose path contains `crypto::`, and its sorted `U crypto::` references are tracked as the `U <crate> <symbol>` block of the digests file (13 lines: 9 `tls`, 3 `quic` since Phase 3e, 1 `quictls` since Phase 4c). A reference that disappears means a call became inlined code.
- Imports (since 2026-11-17): every symbol crypto's units reference but do not define (`nm -C`, `U`) is listed as an `I <symbol>` line, so a new out-of-line callee anywhere shows as a digest diff. Since 2026-12-22 an imported anonymous constant, which LLVM names `anon.<hash>.<n>.llvm.<number>`, is listed as `I anon.<hash>.<n> <section> size=<bytes> sha256=<digest>` (`tools/ct_anon.py`): the digest covers the symbol's type, binding and visibility, its section's name, type, flags, entry size and alignment, its size, its bytes and its relocations, with the data they point to followed the same way. One with no definition or two in crypto's units fails the gate. The text hashed is left in `target/ct-binary/ct-binary/consts` (docs/rca/2026-12-22-llvm-suffix-digests.md). An import that a workspace rlib defines (`T` or `W`) is crypto's code living in that rlib's unit: it is split and normalised from that unit's dump like crypto's own functions and hashed as an `X <crate> <sha256> <symbol>` line. Today there is none: since 2026-12-01 crypto's buffers are `vec![0; n]` at their final length (scaffold Task 15 ruling 12), so its object code imports no byteq symbol (the last such line was byteq's `<byteq::capvec::CapVec<u8>>::push_slice`). If such a symbol is not exactly one function in its unit's dump, the gate fails.
- Structural checks run in every mode, `--update` included, which refuses to write the file if any fails:
  - the rules in `scripts/ct-structure.sh`, run on the split dump (RSA exponent rule, owner 2026-11-16 r2, in force since 2026-11-17). Relocations are `R_X86_64_PLT32` against the symbol or its `.text` section:
    - `ct_mask` is one out-of-line function with body `mov`/`neg`/`ret`, and is `straight`;
    - `scalar_in_range` is one out-of-line function (F1);
    - `eq` call counts: `rsasp1` (the fn holding the exponent loop since F-SHL; the signer calls it) calls `pow_step_ct` 8 times; `pow_step_ct` calls `mont_mul_n` twice and `select_n` once; `select_n` and `cond_sub` call `ct_mask` once each;
    - `ge` call counts: `scalar_in_range` at least once each from `p256_public_key` and `p256_ecdh`, and at least twice from `p256_ecdsa_sign`;
    - `straight pow_step_ct`: no conditional jump (any `j*` but `jmp`, and `loop*`), no indirect `jmp`, no `cmov*`, no `set*`. Every instruction of the exponent step runs on every call;
    - `callers` (dump-wide, so a dead copy can only add a caller and fail): `pow_step_ct` is called only by `rsasp1`, `select_n` only by `pow_step_ct`, `ct_mask` only by `cond_sub` and `select_n`, `scalar_in_range` only by the three P-256 entry points;
    - `nojcc-between rsasp1 pow_step_ct`: no conditional or indirect jump from `rsasp1`'s byte load (the last `movzbl` before its first call to `pow_step_ct`) to its last call to `pow_step_ct`. That span is the load of a byte of d, the extraction of its 8 bits and the 8 calls. It fails if there is no such call, or no `movzbl` before the first one. The outer loop's bound check on the public byte index comes before the load and is outside the span.

    - `out rsa_pss_sha256_sign`: the signer stays one out-of-line function, so it stays in the inline lint's list (it was named by the three rows above until 2026-12-07, when they moved to `rsasp1`).

    Until 2026-12-07 the `eq`, `callers` and `nojcc-between` rows named the signer, which held the exponent loop until F-SHL moved it into `rsasp1`. Until 2026-11-17 the signer's row was "at least 8 calls to `select_n`", which the dead `nl == 0` clone satisfied while the live loop called `select_n` once (docs/rca/2026-11-16-ct-binary-codegen-units.md, follow-up). Before 2026-11-16 it was `ct_mask` at least 8 times, which held only while the codegen-unit partition inlined `select_n` there;
  - before the build, `scripts/ct-inline-lint.sh`: every fn the rules name (`ct-structure.sh --outline`: `ct_mask`, `scalar_in_range`, `cond_sub`, `select_n`, `mont_mul_n`, `pow_step_ct`, `rsasp1`, `rsa_pss_sha256_sign`, `p256_public_key`, `p256_ecdh`, `p256_ecdsa_sign`) carries `#[inline(never)]` in its source, so the shape read is the source's. The list is derived from the rules, so a rule cannot name a fn the lint skips;
  - no dependent defines a `crypto::` symbol;
  - at least one dependent rlib was read, and the `U` block has `tls` lines, so `--update` cannot write a digests file without them.
- Commit tripwire: the last commit touching `docs/crypto-binary-digests.txt` also touches this doc, and an uncommitted change to the digests file comes with one to this doc.
- Once the build has run, every check is reported, not only the first failure, and each message names what to re-read. The pre-checks (tools, environment, build, rlib members, unit count zero, the digest count) stop at the first failure. A missing tool, a build failure or no `.rcgu.o` member fails the gate.

**What it does not check.**

- Leaks. A function whose digest is unchanged carries its earlier reading, nothing more. That reading has the limits stated in its section: tiers, loop-shape tracing, not dudect.
- Data. Only executable sections are hashed. A constant or table in `.rodata` or `.data.rel.ro` is covered only through the relocations that reference it, not by its contents. The exception, since 2026-12-22, is an anonymous constant one of crypto's units imports from another (`I anon` lines). Contents change values, not which addresses are touched or which branches run; jump tables and indexed lookups show in the hashed code.
- Other builds: LTO, `codegen-units`, `target-cpu`, other targets, and a linked binary (`crates/server`'s, since 3e).
- Toolchain code crypto calls: the `I` lines name each import, but the code behind them is not hashed. That includes liballoc's `<RawVec<u8>>::grow_one` (called by ecdsa's DER writer `serialize_ecdsa_der`, which pushes on a plain `Vec`; CapVec has no growth path since Task 15), `memcpy`, `memset`, the allocator shims and the panic paths. A toolchain change is expected to show as a digest change elsewhere. byteq's `push_slice` was hashed from 2026-11-17 (`X` line) until the 2026-12-01 record, since when there is no `X` line, and `__rust_alloc_zeroed` (an `I` line, toolchain code, not hashed) is what the buffers' allocation calls.
- Code inlined into a dependent from its first build. `nm` sees only out-of-line copies and the references that remain, so a new call to crypto that is inlined from the start leaves no trace. Protocol step 2 covers it.
- tls's own constant-time sites read above (`ct_eq32` inlined into `on_crypto`; the zero-share check read below is gone since scaffold Task 4 Step 0 fix round 2, RFC 8446 §7.4.2's check being X25519/X448-only) are not hashed: a change to them is not detected.
- Toolchain and profile are not checked separately. A change to either is expected to show as a digest change.

**Update protocol.**

1. When the gate fails on a digest, the diff lists the changed, added and removed symbols. The script leaves the full dump and the per-function text in `target/ct-binary/ct-binary/`.
2. Read every changed or added symbol per the Recipe (under "RSA object read"). Read it at least at the tier of its earlier reading, and whole if it is new or it calls `ct_mask` or `scalar_in_range`. Earlier tiers are recorded in four places: the Coverage table (the 30 non-RSA functions), "Jump classes, shipped rlib" (RSA and bignum), "Non-RSA symbols re-read" (the 7 re-read and `scalar_in_range`) and Gate records (the 9 instantiations, which need tier B, every jump and its flag producer, or a whole read). Tier C means re-running the criteria listed under Coverage; the script itself is not in the repo. A changed `units` line means every function is re-read. For a new or changed `pub fn` of crypto, confirm it appears as `U crypto::...` in its dependents' block. A changed or new `X` line: read that symbol in its rlib's dump (`target/ct-binary/ct-binary/xdep/`) whole. A changed `I anon` line is a constant whose content changed: compare `target/ct-binary/ct-binary/consts` with that of the last recorded build and say in the record which bytes moved. A new `I` line is a new out-of-line callee: read the callers' call sites, and if it is not toolchain code, why it is not an `X` line. A removed `U` line: confirm in the dependent's source that the call is gone; otherwise it was inlined, so read the inlined code in the dependent's caller per the Recipe and record it.
3. Record the read in this doc: date, commit, toolchain, the symbols and their verdicts.
4. Then run `scripts/ct-binary.sh --update`, and commit the digests file together with the read.

   4a. Optionally, as a sanity measurement with no guarantee and no part in the update, rerun the timing tests ("Timing tests") on a quiet machine and record the run under Timing records. No gate runs them and no step waits on them (TRUSTED.md's "Compiler and CPU preserve MIR-level CT" row).
5. A structural failure is not cleared by `--update`. Restore the barrier in the source, or change the check in the script in a reviewed commit that carries a fresh read.
6. A change to the normalisation alone (the script, not the code) may be re-digested without a fresh read, provided the recipe's whole-dump md5 is unchanged and the old rules applied to the new build reproduce the old digests, `X` lines included (each from its defining unit's dump, `target/ct-binary/ct-binary/dep/<crate>/`). Record both in this doc. This does not cover an `objdump` change: both conditions hash objdump's own text. Use step 7 for that.
7. `objdump` only (the gate reports a new `objdump` line). Identical `.text` bytes are not enough: in a relocatable object every call and data reference is a zero displacement plus a relocation entry.
   1. Build the commit that last wrote the digests file (`git log -1 --format=%H -- docs/crypto-binary-digests.txt`) in a scratch worktree, with the same toolchain, as the Recipe builds it.
   2. `cmp` each of its extracted `.rcgu.o` units against the same-named unit of the current build (`target/ct-binary/ct-binary/`). Whole objects, so the relocation tables are compared too. Do the same for the unit that defines each `X` line's symbol (none today; it would be in `target/ct-binary/ct-binary/dep/<crate>/`), against that crate's unit in the old build.
   3. If every unit is identical, crypto's and the `X` lines' units alike, the code is the code read: run `--update` with no read. Record in Gate records the new `objdump` line, the recipe's whole-dump md5 under the new objdump, and the commit compared against.
   4. Otherwise, read per step 2 every symbol whose digest changed, `X` lines included.

### Gate records

- **2026-11-03, 5663781 (crates/crypto source as at ccd5a8f), rustc 1.98.1, GNU objdump 2.46.1.** Normalisation-only re-digest (step 6): `.Lanon.<hash>.N` lost its unit hash, and the `objdump` line and the `U` block were added. The recipe's md5 on the gate's own units is still `a247bd0fc9216f57f9ba2fe5fc376e88`, and the previous rules applied to this build reproduce the previous 49 digest lines byte for byte.
- **2026-11-03, 5663781, same toolchain.** Whole read of the 9 `alloc`/`vstd` instantiations (each at most 52 instructions). Every conditional jump below is on a length, a capacity, an index or an allocator result. Under spec D7 and the MIR leakage model, lengths, capacities (allocation sizes), indices and subslice bounds are public, and allocation failure is a public abort. The indirect `call/jmp *0x0(%rip)` are GOT loads of fixed symbols. **Clean.**

  | Instantiation | Instructions | Jumps (conditional + `jmp`) | Each conditional jump and its flag producer |
  |---|---|---|---|
  | `vstd::slice::slice_subrange::<u8>` | 16 | 2 + 0 | `sub %rdx,%rdi; jb` end < start; `cmp %rsi,%rcx; ja` end > len. Both to `slice_index_fail` |
  | `RawVecInner::reserve::do_reserve_and_handle` | 32 | 2 + 0; 2 cmov | `add %rdx,%rsi; jb` len + additional overflows; `cmpl $0x1,(%rsp); je` `finish_grow` returned Err. `cmova`/`cmovae` are max(2 cap, required) and max(8, ...) |
  | `RawVecInner::finish_grow` | 42 | 5 + 3 | `test %rcx,%rcx; js` new size > isize::MAX; `test %rsi,%rsi; je` no old allocation (alloc vs realloc); `test %rax,%rax; jne` realloc result; `test %r14,%r14; je` size 0; `test %rax,%rax; jne` alloc result. The one indexed store `mov %r14,(%rbx,%rax,1)` has `%rax` = 8 or 16, set from constants on each path |
  | `RawVecInner::try_allocate_in` | 52 | 5 + 3 | `mul %rsi; seto; cmp; seta; or; je` capacity x element size overflows or exceeds isize::MAX - align; `test %r15,%r15; je` size 0; `test %bpl,%bpl; je` zeroed or not (the caller's init kind); `test %rax,%rax; je`, `test %rax,%rax; jne` allocator results. `mul` multiplies the capacity by the element size |
  | `Vec<u8>::reserve` | 7 | 1 + 0 | `cmp %rax,%rdx; ja` additional > cap - len, a tail jump to `do_reserve_and_handle` |
  | `VecAdditionalExecFns::set` | 11 | 1 + 0 | `cmp %rax,%rsi; jae` i >= len, to `panic_bounds_check`. The store `mov %dl,(%rax,%rsi,1)` is at index i, the caller's index (an index event in the MIR model) |
  | `RawVec<u8>::drop` | 7 | 1 + 1 | `test %rsi,%rsi; je` capacity 0, else a tail jump to `__rust_dealloc` |
  | `Vec<u8>::drop` | 1 | 0 | `ret` |
  | `drop_glue::<Vec<u8>>` | 7 | 1 + 1 | Same instructions as `RawVec<u8>::drop` |

- **2026-11-03, this commit on base cf48393, rustc 1.98.1, GNU objdump 2.46.1.** Dependent added: quic (Phase 3e Task 1, `quic::hp::hp_mask`), 1 `U` line (`U quic crypto::aes::aes128_encrypt_block`), no `D` line, digests unchanged. Protocol step 2: the line is `U`, a call (`nm -C libquic.rlib` shows no defined `crypto::` symbol, so nothing was inlined); no crypto symbol changed, so no symbol read is due.
- **2026-11-03, this commit on base cf48393, rustc 1.98.1, GNU objdump 2.46.1.** Dependent extended: quic (Phase 3e Task 2, `quic::aead::{seal_packet, open_packet}`), 2 `U` lines (`U quic crypto::gcm::aes128_gcm_open`, `U quic crypto::gcm::aes128_gcm_seal`), no `D` line, digests unchanged. Protocol step 2: both lines are `U`, calls (`nm -C libquic.rlib` shows no defined `crypto::` symbol, so nothing was inlined); no crypto symbol changed, so no symbol read is due.
- **2026-11-05, this commit on base bc037c9, rustc 1.98.1, GNU objdump 2.46.1.** Dependent added: quictls (Phase 4c Task 1, `quictls::keys::initial_keys`), 1 `U` line (`U quictls crypto::hkdf::hkdf_extract`), no `D` line, digests unchanged. Protocol step 2: the line is `U`, a call (the dependents' `D` check passes, so no `crypto::` symbol is defined in libquictls and nothing was inlined); no crypto symbol changed, so no symbol read is due.
- **2026-11-15, this commit on base 5522690, rustc 1.98.1, GNU objdump 2.46.1.** Symbol added: `crypto::sha256::sha256_block` (Phase 9b5 Task 3, owner ruling O1 of 2026-11-14), one new digest line `407ca5e0…ce92e`; the gate's diff before `--update` was that one added line, so the other 49 digests, the `units` line and the `U` block are byte-identical. Read whole (protocol step 2, new symbol), 3 instructions: `mov $0x40,%edx; xor %ecx,%ecx; jmp` with an `R_X86_64_PLT32` relocation to `crypto::sha256::compress`. **Clean**, and it meets tier C's criteria: 0 conditional jumps, 0 indirect jumps, 0 indexed memory operands, 0 div or bit scans. Why it is a tail call to the audited `compress`: `compress(h, src, off)` takes `h` in `%rdi`, the slice `src` as pointer `%rsi` and length `%rdx`, and `off` in `%rcx`. `sha256_block(h, block)` arrives with `h` in `%rdi` and `block`'s pointer in `%rsi`, so it only sets the slice length 64 and `off` = 0. It has no frame (no `push`, no `%rsp` change), and it ends in `jmp`, not `call`, so `compress` runs on `sha256_block`'s caller's frame and returns to that caller. Every instruction that touches data is the audited `compress` (digest unchanged, tier B above). Not a timed target, and no timed symbol changed (step 4a: no run due). No dependent calls it yet: the `U tls crypto::sha256::sha256_block` line arrives with its first caller (`tls::transcript`, 9b5 Task 4), which records its own entry.
- **2026-11-16, 8842929 on base c462ae9, rustc 1.98.1, GNU objdump 2.46.1.** Dependent extended: tls (Phase 9b5 Task 4, `tls::transcript::Sha256Stream`), 1 `U` line (`U tls crypto::sha256::sha256_block`), no `D` line, digests unchanged (the gate's diff before `--update` was that one line). Protocol step 2: the line is `U`, a call (the dependents' `D` check passes, so no `crypto::` symbol is defined in libtls and nothing was inlined); this is the new `pub fn`'s first dependent, closing the previous entry's open `U` check; no crypto symbol changed, so no symbol read is due.

- **2026-11-16, phase 9b4 Task 7a on base c27e98f, rustc 1.98.1, GNU objdump 2.46.1. Units 2 -> 1, structural rule changed, every function re-read.**

  What changed:

  - Task 7a moved crypto's input-path buffers onto `byteq::capvec::CapVec` (owner decision 2026-11-16). Crypto now
    depends on byteq.
  - The dependency alone moved 12 digests (the crate hash in section-symbol relocations) and kept 2 units.
  - The `gctr_append`, `aes128_gcm_seal` and `aes128_gcm_open` edits made rustc partition the crate into 1 codegen
    unit. In that build the structural checks failed: `select_n` was inlined, and the signer had 3 direct `ct_mask`
    calls where the audit read 8.
  - Owner rule (2026-11-16):
    - every fn the structural checks name carries `#[inline(never)]`. That added the attribute to `cond_sub`,
      `select_n`, `rsa_pss_sha256_sign`, `p256_public_key`, `p256_ecdh` and `p256_ecdsa_sign`;
      `scripts/ct-inline-lint.sh` checks it;
    - the signer's row becomes "at least 8 calls to `select_n`" (superseded 2026-11-17: the 8 were in a dead clone, see the next record);
    - `select_n` and `cond_sub` each keep exactly one `ct_mask` call.
  - RCA: docs/rca/2026-11-16-ct-binary-codegen-units.md. With the attributes, the 1-unit build passes every structural
    check unchanged in meaning.
  - Per protocol step 2, every function of the new build is read below: 38 symbols, the whole signer included.

  The symbol set:

  - 6 symbols are now inlined and gone as separate symbols: `add_mod`, `sub_mod` and `limbs_from_be` (into
    `point_add_ct`, `fe_from_be` and `scalar_in_range`), and `limbs_from_be_n`, `limbs_to_be_n` and `pow2_mod` (into
    the signer).
  - 4 are new: `push_der_uint_cap`, `serialize_ecdsa_der_cap`, `reduce_n` and `fe_from_be`.
  - The 9 `alloc`/`vstd` instantiations are no longer in crypto's object. `Vec`'s growth path is a GOT call to
    liballoc's `<RawVec<u8>>::grow_one`. CapVec's pushes are proved below capacity, so that call is unreachable, but it
    is present in the code: each push compares length to capacity first, a public value.
  - `<byteq::capvec::CapVec<u8>>::push_slice` is a GOT call into libbyteq: 14 GOT references (15 source calls; `pad_be`'s two merge into one; corrected from 13 on 2026-11-17), in seal, `hkdf_expand`,
    `pad_be` and the signer. It was read from `target/ct-binary/release/libbyteq.rlib` (below). The gate did not hash
    it then; it does since 2026-11-17 (`X` line).

  Method:

  - The digest dump (`target/ct-binary/ct-binary/`), split per function.
  - For every function: the instruction count, every conditional jump with the instruction that last set flags
    before it, every cmov and setcc, every indexed non-`lea` memory operand, and a scan for
    div/idiv/bsf/bsr/tzcnt/lzcnt/popcnt/rep and register-indirect calls.
  - The scan found none of those instructions. The 7 register-indirect calls are GOT-loaded `grow_one` and
    `push_slice`.
  - The rest of the `call *0x0(%rip)` sites are GOT calls to `panic_bounds_check`, `slice_index_fail`, `handle_error`,
    `memset`, `memcpy`, `__rust_alloc`, `__rust_dealloc` and `__rust_no_alloc_shim_is_unstable_v2`.
  - Read whole: the earlier tier-A functions (`encrypt_rk`, `expand_key`, `gctr_append`, `aes128_gcm_open`,
    `mont_pow`, `scalar_mult_ct`, `load_be64`), the new symbols, `select_n`, `cond_sub`, `ct_mask`, `pad_be`,
    `hkdf_expand`, `reduce_n`, `fe_from_be` and the signer. The rest were read at tier B: every jump with its flag
    producer, every cmov, every indexed operand.
  - `serialize_ecdsa_der_cap` and `push_der_uint_cap` are instruction-identical to `serialize_ecdsa_der` and
    `push_der_uint`, up to symbol names and anon-data labels (`CapVec::push` compiles to `Vec::push`).

  **Clean**: no branch, cmov selector or memory index on secret data, outside the `ct-declassify:` rows, which hold as
  before.

  | Function | Instr | Jcc | cmov | setcc | Read | Verdict and evidence |
  |---|---|---|---|---|---|---|
  | `aes::encrypt_rk` | 294 | 17 | 0 | 0 | whole | Clean. 16 block-length bounds (`cmp $k,%rcx`), 1 round counter (`cmp $0xa0,%r13`). MixColumns in SSE `pcmpgtb/pand/pxor`. The one indexed load `movdqu (%r14,%r13,1)` is the round-key offset |
  | `aes::expand_key` | 217 | 18 | 1 | 0 | whole | Clean. 16 key-length bounds, word counter `cmp $0x2d,%r12`, `test $0x3` on the word index; `cmovne` picks the rcon update on the index. All indices are `%r12`, the counter |
  | `aes::sbox_ct` | 775 | 0 | 7 | 0 | C | Clean. No table. 7 `cmovns` as in the 2026-11-02 read. No indexed operand |
  | `aes::sub_bytes_exec`, `aes::aes128_encrypt_block` | 57, 23 | 0 | 0 | 0 | whole | Clean. Calls only |
  | `gcm::gctr_append` | 208 | 17 | 1 | 0 | whole | Clean. 12 nonce bounds; `cmp %r15,%r12; jae` input length; `cmovae` min(16, rest); `cmp %r12,%r15`, `cmp %r13,%r14` counters. The inlined CapVec push is `cmp (%rbx),%r12; jne`, length vs capacity, then `call grow_one` (unreachable). The store index is the output length |
  | `gcm::gcm_tag_exec` | 342 | 13 | 5 | 0 | B | Clean. 1 bit counter (`add $-1,%rcx; jb`), 12 nonce bounds. The GF multiply selects through `test $0x40,%cl; cmovne` (public round counter) and `cmove`/`cmovne` on the H and data bits, as in the 2026-11-02 read |
  | `gcm::ghash_padded` | 435 | 27 | 13 | 0 | B | Clean. Jumps are data-length bounds (`cmp 0x8(%rsp),..`), block counters and the two bit loops. 13 cmovs in the same GF pattern; data loads at public offsets |
  | `gcm::aes128_gcm_open` | 82 | 5 | 0 | 0 | whole | Clean. Length (`cmp $0x10`), the declassified tag compare `pcmpeqb; pmovmskb; xor $0xffff; je` (`aes128_gcm_open#1` holds), allocation, drop paths. The output buffer is exactly `ct.len() - 16` |
  | `gcm::aes128_gcm_seal` | 73 | 3 | 0 | 0 | whole | Clean. `add $0x10; js` length overflow, allocation result, drop path. Allocates `pt.len() + 16`; the tag goes through `push_slice` |
  | `hkdf::hkdf_expand` | 185 | 13 | 2 | 0 | whole | Clean. Length overflow and zero (`test %r9`), allocation results, `info.len() + 33` overflow, capacity compares, `cmp $0x1e` on the buffer length, block counter; `cmovb`/`cmovae` are min(32, rest). Every store index is a counter |
  | `hkdf::hkdf_extract`, `hmac::hmac_sha256`, `sha256::sha256` | 6-10 | 0 | 0 | 0 | whole | Clean. Thin wrappers |
  | `hmac::hmac_sha256_core` | 111 | 7 | 0 | 0 | B | Clean. Key length (`cmp $0x40,%rdx`, public by D7), pad counters; indices are counters |
  | `sha256::sha256_cat` | 163 | 9 | 3 | 1 | B | Clean. Message length and padding (`cmp $0x40`, `cmp $0x38`); cmovs and setcc are min/max on lengths |
  | `sha256::compress` | 284 | 9 | 9 | 0 | B | Clean. `cmp $0x40,%rax` schedule, `cmp $0x100,%rax` rounds, source-length bounds; cmovs clamp offsets to the length; the K table is read by the round counter |
  | `mont::mont_mul` | 331 | 0 | 0 | 8 | B | Clean. Carries through `setb`; final subtraction mask `cmp; mov $1; sbb $0; lea -1; neg; and; and; or` kept |
  | `mont::mont_pow` | 216 | 9 | 0 | 0 | whole | Clean. 8 tests on the public exponent byte (`test $0x40,%r13b` etc.), exponent index counter `cmp $0x20,%r12` |
  | `mont::load_be64` | 73 | 8 | 0 | 0 | whole | Clean. Offset vs length bounds; loads at the offset |
  | `p256::fe_from_be` (new, out of line) | 67 | 1 | 0 | 1 | whole | Clean. The one jump `test $0x1,%dl; jne` is the coordinate range on public peer bytes (`fe_from_be#1` holds) |
  | `p256::point_add_ct` | 776 | 0 | 10 | 25 | B | Clean. No jump. `select4`, from the inlined `add_mod`/`sub_mod`, keeps `sbb/neg/and/or` masks. 10 `cmove`/`cmovne` select on the `or` of the infinity/zero flags; cmov is taken as data-independent, as in the 2026-11-02 read |
  | `p256::scalar_mult_ct` | 103 | 3 | 0 | 1 | whole | Clean. `bt %r14,%r12; setb; neg; dec` then `pand/por` and `and/or`; jumps are the bit counter `add $0xff,%r14b; jb`, the byte counter `cmp $0x20` and the k-length bound |
  | `p256::p256_public_key` | 277 | 1 | 0 | 0 | B | Clean. `call scalar_in_range; test %al,%al; je` (`#1`) |
  | `p256::scalar_in_range` | 60 | 0 | 0 | 2 | whole | Clean. `setne`/`sete`/`and`, no jump (F1 stays closed) |
  | `p256::p256_ecdh` | 308 | 10 | 0 | 8 | B | Clean. Range bit after `scalar_in_range` (`#1`); peer length `0x41` and tag 4; the two `fe_from_be` results (public peer); 4 on-curve limb compares (public peer, `sec1_decode_exec#1`); q.inf (`#2`) |
  | `ecdsa::p256_ecdsa_sign` | 1062 | 29 | 2 | 1 | B | Clean. `#1` and `#2` after the two `scalar_in_range` calls; `#3`/`#4` are the `or` of r and of s, then `je`. The rest are HMAC pad counters (`cmp $0x1f`/`$0x40` on `%rax`) and copy loops on d's public length (`cmp $0x10,%r13`, `cmp $0x20,%r9`); cmovs clamp to d's length |
  | `ecdsa::reduce_n` (new, out of line) | 46 | 0 | 0 | 0 | whole | Clean. `sbb/lea/neg/and/or` mask |
  | `ecdsa::serialize_ecdsa_der`, `push_der_uint`, `serialize_ecdsa_der_cap`, `push_der_uint_cap` | 389, 80 each | 125, 10 | 1, 0 | 0 | whole (cap) | Not secret: the input is the public signature. Zero-strip compares (`cmpb $0,k(%rdi)`), sig-length bounds, the top-bit `js`, capacity compares |
  | `bignum::mont_mul_n` | 130 | 11 | 2 | 2 | B | Clean. Counters and `nl` bounds; carries through `setb`/`adc`; cmovs clamp `nl` |
  | `bignum::pad_be` | 77 | 6 | 0 | 0 | whole | Clean. Lengths, allocation, the zero-push loop with its capacity compare, then `push_slice` |
  | `bignum::ct_mask` | 3 | 0 | 0 | 0 | whole | `mov/neg/ret` |
  | `bignum::cond_sub` | 120 | 8 | 2 | 1 | whole | Clean. Borrow `cmp %r13,(%r14,%rbx,8); sbb; inc; xor; call ct_mask`, no jump; the copy is `pand/por` and `and/or`; jumps and cmovs are on `nl` |
  | `bignum::select_n` | 77 | 5 | 2 | 0 | whole | Clean. `call ct_mask` on b, then the same masked copy; jumps and cmovs are on `nl` |
  | `rsa::rsa_pss_sha256_sign` | 1530 | 127 | 20 | 9 | whole | Clean (below) |

  The signer, read whole:

  - It opens with `modulus_bits` over public n: 18 cmovs on n's bits.
  - EMSA-PSS:
    - mp is 72 octets: `push_slice` of mHash and the salt;
    - db is `emLen - 33` octets: the PS zero loop and `0x01`, with capacity compares, then `push_slice` of the salt;
    - MGF1: `blocks * 32` plus a 36-octet input per block, the 4 counter octets pushed with capacity compares, then
      `push_slice` and the `len` result;
    - the masked xor loop bounds on lengths;
    - the top-bit clear `shl %cl; shr %cl`, with `%cl` from the public bit length;
    - `push_slice` of H, then `0xbc`.
  - `pad_be` three times; `load_be64` loops on the offset; `neg_inv64` as an `imul` chain with no jump.
  - `pow2_mod`: a counted add/adc loop, then `cond_sub`.
  - The exponent loop:
    - the byte of d is loaded at the public counter;
    - `bt %rax,%rcx; setb %dl` takes the bit;
    - two inlined Montgomery products (carries `setb`/`adc`, loops on `nl`, `cmp $0xc8,%rbx` a public bound), each
      ending in `call cond_sub`;
    - the bit goes only into `call select_n`;
    - an LLVM clone for `nl == 0`, dead under `rsasp1`'s `k >= 256`, unrolls the 8 bits as `shr $k; and $1; call
      select_n`. These are the 8 `select_n` sites the structural row counts; the live loop holds 1 more.
  - No jump reads the bit.
  - `limbs_to_be_n` inlined: a zero fill with capacity compares, then byte stores at public indices with bounds checks.
    The `k`-octet result goes through `push_slice`.
  - The tail is panic, `handle_error` and unwind-dealloc stubs.
  - The 2 cmovs besides `modulus_bits`' are `nl` clamps (`cmp $0x41`).
  - 9 setcc: carries and the bit.
  - Shared with the 2026-11-02 read's jump classes: `nl` and 0x40 bounds, counters, lengths, allocation, capacity,
    drop paths.

  `<byteq::capvec::CapVec<u8>>::push_slice`, read whole from libbyteq (not hashed by this gate):

  - `test %rdx,%rdx; je` (empty slice);
  - a loop over the slice length (`inc %r13; cmp %r13,%rbx; je`);
  - `movzbl (%r14,%r13,1)` loads at the counter;
  - `cmp (%r15),%r12; jne` compares length to capacity, then `call grow_one` (unreachable by CapVec's proof);
  - the store at the length.
  - **Clean.**

  Dependents' `U` block: unchanged in meaning. tls still calls `serialize_ecdsa_der`, which keeps its exec code. The
  new `ecdsa_der_len` has no out-of-line symbol: no crypto code calls it, and rustc emits a small `pub fn` only where it
  is used. A future tls caller that inlines it shows as a `D crypto::` line, and the gate fails on that.

- **2026-11-17, phase 9b4 Task 7a fix round 1 on 736a316, rustc 1.98.1, GNU objdump 2.46.1. RSA exponent rule r2,
  cross-crate callees hashed.**

  What changed:

  - The 2026-11-16 signer row ("at least 8 calls to `select_n`") counted the 8 calls in LLVM's dead `nl == 0` clone;
    the live loop called `select_n` once per bit (review I1). Owner rule 2026-11-16 r2: `#[inline(never)]` on
    `crypto::rsa::pow_step_ct` and `crypto::bignum::mont_mul_n`, and the structural rules in
    `scripts/ct-structure.sh` (Gate, "What it checks"): `eq` call counts, `straight`, `callers` and `nojcc-between`.
    RCA follow-up in docs/rca/2026-11-16-ct-binary-codegen-units.md.
  - `X` and `I` lines (review I2): `<byteq::capvec::CapVec<u8>>::push_slice` is hashed from libbyteq's unit, and
    crypto's 12 imports are listed.
  - Digest diff: `rsa_pss_sha256_sign` changed and `pow_step_ct` is new (39 functions). The other 37 digests are
    unchanged, `mont_mul_n`, `select_n`, `cond_sub` and `ct_mask` included: `mont_mul_n` already had an out-of-line
    copy, now its only form. The `U` block is unchanged. Of the timed targets only the signer moved.

  Method as on 2026-11-16, on the gate's split dump. Instruction counts are non-relocation lines.

  | Function | Instr | Jcc | cmov | setcc | Read | Verdict and evidence |
  |---|---|---|---|---|---|---|
  | `rsa::pow_step_ct` (new) | 41 | 0 | 0 | 0 | whole | Clean. Saves registers, `call mont_mul_n` (s = r·r), `call mont_mul_n` (t = s·x), `call select_n` (bit, t, s), returns. No indexed operand, no indirect call. `straight` holds |
  | `bignum::mont_mul_n` | 130 | 11 | 2 | 2 | whole | Clean. Jumps: `test %rbx,%rbx; je` (nl == 0), `cmp $0x40` and `cmp $0x42` index bounds to `panic_bounds_check`, the inner loops `cmp %rdi,%rbx` on nl, the 4-way limb shift `cmp $0x4,%rbx; jae` and its counters, the outer loop `cmp %rbx,%r10`. `cmovb` is min(nl, 0x41), `cmovne` the unroll remainder on nl; `setb`/`adc` are carries; `mulq` on limbs; every index is a counter or nl. Ends in `call cond_sub`. Digest unchanged since the 2026-11-16 tier-B read; read whole now as the exponent step's multiply |
  | `rsa::rsa_pss_sha256_sign` | 1198 | 96 | 18 | 4 | whole | Clean (below) |
  | `<byteq::capvec::CapVec<u8>>::push_slice` (`X` line) | 37 | 3 | 0 | 0 | whole | Clean. The same text as the 2026-11-16 read: empty-slice test, the loop on the slice length, the load at the counter, the length-versus-capacity compare before the GOT call to `grow_one`, the store at the length |

  The signer, read whole:

  - `modulus_bits` over public n: the 18 cmovs, on n's bits (`test $k,%dil`) and its length; the loop on the counter.
  - EMSA-PSS as on 2026-11-16: allocations of 72, `emLen - 33`, `blocks * 32`, 36 and `emLen` octets; `push_slice`;
    stores at the length behind length-versus-capacity compares; the masked xor loop on lengths; the top-bit clear
    `shl %cl; shr %cl` with `%cl` from the public bit length; `0xbc`.
  - `pad_be` three times; the `load_be64` limb loops on public lengths; `neg_inv64` as an `imul` chain with no jump;
    `call mont_mul_n` into Montgomery form; `pow2_mod` as an add/adc loop counted from nl with `cmp $0x40` bounds, its
    4 `setb` carries, then `call cond_sub`; two more `call mont_mul_n`.
  - The exponent loop:
    - the outer loop on the public byte counter (`cmp %rcx,%rbx; je` the bound to the panic path, `cmp %rcx,%r14; jne`
      the loop);
    - the byte of d loaded once at the counter, `movzbl (%rax,%rcx,1)`;
    - then 8 blocks, each `shr $k; and $1` (the first `shr $7`), `call pow_step_ct`, and a 512-octet `memcpy` of the
      result back into r through a GOT-loaded register (`call *%rax`, then `call *%r13`);
    - no jump of any kind between the first and the last `call pow_step_ct` (`nojcc-between`). The `nl == 0` clone is
      gone. The bit reaches only `pow_step_ct`'s `bit` argument.
  - `call mont_mul_n` out of Montgomery form; `limbs_to_be_n` inlined: a zero fill with capacity compares, byte stores
    at public indices behind 8 bounds checks, the `k`-octet result through `push_slice`.
  - The tail: drop paths (`test` of a capacity, `je`), panics, `handle_error` and unwind stubs.
  - Every one of the 96 conditional jumps compares a counter, a length, nl, a constant bound, a capacity or an
    allocation result. None reads d.
  - Register-indirect calls: 13 in the signer, 8 GOT-loaded `memcpy` (the copy after each step) and 5 GOT-loaded
    `grow_one` (`call *%r13` in the PS loop, `call *%rbx` for MGF1's 4 counter octets). Crypto-wide there are 15: the
    other two are `pad_be`'s `grow_one` and `hkdf_expand`'s `push_slice`. The 2026-11-16 record named only `grow_one`
    and `push_slice`.

  Structural rules on this build: all pass. `select_n`'s only caller is `pow_step_ct`; `ct_mask`'s callers are
  `cond_sub` and `select_n`; `scalar_in_range`'s are the three P-256 entry points. The demos are in
  `scripts/gate-demos.sh` (`ct-structure`, the `X` line under `ct-binary`, `pow_step_ct` under `ct-inline-lint`).

  **Clean.** Timing: the signer is a timed target, so the RSA timing test was re-run (Timing records, 2026-11-17).

- **2026-11-23, this commit on base 95358d5, rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Scaffold Task 4 Step 0: the RFC 6979 §3.2 step h retry in `p256_ecdsa_sign` is bounded by `ECDSA_SIGN_MAX_ATTEMPTS` = 32 (an exec `u32` counter; None after 32 failed attempts), and crypto lost its `global size_of usize == 8` (proof-only elsewhere: `MAX_INPUT_LEN` and `GCM_MAX_PT_LEN` became `u64` spec bounds, new `requires` on `aes128_gcm_seal` and `hkdf_expand`, no exec change). Only `p256_ecdsa_sign`'s digest changed; units 2, `U` block and the other 48 digests unchanged. Whole read of `p256_ecdsa_sign` (it calls `scalar_in_range`), diffed against the same symbol built from 95358d5 (`cargo build --release -p crypto`, 2 units; normalised by the gate's rules it hashes to the old pin `4d8fa835…`, so the diff is against the code that was read and gated): 1200 -> 1206 instructions, 29 -> 30 conditional jumps, 2 `cmov`, 2 `setb` (the `+ n` carries of `reduce_n`/`ecdsa_s_exec`, as before). The jump and flag-producer sequence is the old one plus one: `xor %ebx,%ebx` before the loop, then at the retry entry (0x820 after r = 0 or s = 0, which reloads `%rbx` from its stack slot; 0x830 after k out of range) `inc %ebx; cmp $0x20,%ebx; je 14ea`, and 0x14ea stores the None tag. `%ebx` counts failed attempts only, so this jump reveals the loop count, already public through rows `p256_ecdsa_sign#2`-`#4`. The other 29 are those read before: `test %al,%al; je` after each `scalar_in_range` call (`#1` at the top, `#2` in the loop), the `or` chains of r and s with `je` (`#3`, `#4`; the r chain now ends in `%rax` where it ended in `%r12`), the HMAC pad counters (`cmp $0x40`, `cmp $0x1f`) and the 32-byte copy and msg-length bounds. Indexed operands are the old set (loop counters on stack buffers and the 32-byte copies); `scalar_in_range` is still two `R_X86_64_PLT32` calls. The removed `movb $0x0,0x0(%rbp); jmp` was the old early-None store, now shared at 0x14f2. **Clean.** Timing: not re-run (sanity measurement only, step 4a).
- **2026-11-23, scaffold Task 4 Step 0 fix round 1, rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** `ECDSA_SIGN_MAX_ATTEMPTS` lowered from 32 to 4 (the controller's ruling: about 2^-128 per signature, worst case 4 scalar multiplications). Only `p256_ecdsa_sign`'s digest changed (aa6155a1… -> 7f62666d…); the proof-only splits of `expand_key` and `limbs_to_be_n` in the same round left their digests unchanged. Read: the gate's normalised text of the symbol, diffed against the gate's own normalised text of the pinned version (aa6155a1…, saved from the previous gate run): 1265 lines each, one line differs, `cmp $0x20,%ebx` -> `cmp $0x4,%ebx`, the attempt counter's bound before `je` to the None store. Jumps, indexed operands and the two `scalar_in_range` calls are unchanged. **Clean.** Timing: not re-run (sanity measurement only, step 4a).
- **2026-11-23, sc-fd5's merge of phase-9b4 at fffae7b (this commit), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** phase-sc (2 units, the bounded RFC 6979 retry above) meets phase-9b4 (1 unit since 2026-11-16, its CapVec buffers and `#[inline(never)]` attributes). Baseline: 9b4's digests file, the last read of the 1-unit build (fffae7b rebuilt by the Recipe in a scratch copy reproduces its pin `ac0483cb…` for the signer). Against it only `p256_ecdsa_sign` changed (ac0483cb… -> 2e03b62e…); units 1, the `objdump` line, the other 38 digests, the `X` line (byteq's `push_slice`), the `I` lines and the `U` block are unchanged, and every structural check passes. Whole read of the symbol (it calls `scalar_in_range`), diffed against 9b4's normalised text: 1108 -> 1116 lines. With stack offsets and jump targets canonicalised, the conditional jumps are 9b4's 29 plus one, `cmp $0x4,%ebx; je` to the None store (`movb $0x0,(%rax)` through the saved return pointer, then the epilogue); `%ebx` is zeroed by `xor %ebx,%ebx` before the loop, spilled across the attempt and incremented (`inc %ebx`) at the retry entry, so it counts failed attempts only and the jump reveals the loop count, already public through rows `p256_ecdsa_sign#2`-`#4`. The 3 cmov/setcc, the 35 calls (`scalar_in_range` still two `R_X86_64_PLT32` calls) and every indexed operand are 9b4's; the rest is register allocation and stack layout. The same delta as phase-sc's own two records above, now on the 1-unit build. **Clean.** Timing: not re-run (sanity measurement only, step 4a).
- **2026-11-23, sc-fd5's merge of phase-9b5 at a13de98 (this commit), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** phase-9b5 brings `crypto::sha256::sha256_block` (its 2026-11-15 and 2026-11-16 records above, read on 9b5's 2-unit build with no byteq dependency) onto sc-fd5's 1-unit build (crypto depends on byteq since 9b4 Task 7a). Baseline: the merged digests file (sc-fd5's 39 functions plus 9b5's `407ca5e0…` line and its `U tls crypto::sha256::sha256_block` line). Against it only `sha256_block` changed (407ca5e0… -> 8135808e…); units 1, the `objdump` line, the other 39 digests, the `X` line (byteq's `push_slice`), the `I` lines and the `U` block (with 9b5's new tls line) are unchanged, and every structural check passes. Whole read of the symbol (protocol step 2), 3 instructions as on 9b5: `mov $0x40,%edx; xor %ecx,%ecx; jmp` with one `R_X86_64_PLT32` relocation, now against the section symbol `.text._RNvNtCs29Nprzx5ber_6crypto6sha2568compress-0x4` (crypto's crate hash in the name, which changed with the byteq dependency, the same cause as the 12 relocation-only digest moves of 9b4 Task 7a's record). No branch, no indexed operand, the tail call into the audited `compress`. **Clean**, tier C as on 9b5. Timing: not a timed target.
- **2026-11-23, Task 16 (FD-6) lane C: the shipped build is the analysed build, rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** The gate now builds the shipped invocation (`.cargo/shipped.toml`: Verus's Erase mode, `-Zinline-mir=no`, under `tools/ct-driver`); crypto's source changed only from `#[cfg_attr(ct_check, ct::..)]` to `#[ct::..]` plus `#![register_tool(ct)]`, and a plain release build of the new source reproduces all 49 previous digests byte for byte, so every change below is the build's. `units` 2 -> 1, so every function was re-read (step 2), in five groups, each function at least at tier B against its previous text (`old`), whole where it calls `ct_mask` or `scalar_in_range` or is new; the `U` block is unchanged (13 lines). 136 functions:
  - **98 Erase-mode ghost stubs** (pub spec/proof fns kept by `verus!` as `panic!` stubs: `aes::sbox`, `rsa::spec_rsassa_pss_sign`, `<RsaPrivateKey as View>::view`, `<SpecPoint>::arrow_Affine_0`, ...): each is exactly `push %rax; lea .rodata; lea .data.rel.ro; mov $len,%esi; call *core::panicking::panic@GOTPCREL` (checked by template over the normalised text), no parameter read, no branch; no relocation of any non-stub function names one. Digested, not reachable.
  - **2 unchanged** modulo the crate hash in relocations: `ct_mask` (`mov %rdi,%rax; neg %rax; ret`), `sub_bytes_exec`.
  - **3 new out of line** (inlined before), read whole: `p256::fe_from_be` (1 jcc, the declassified `x >= p` test `fe_from_be#1` on a peer coordinate), `ecdsa::reduce_n` (0 jcc; `select4` as `lea -1; neg; and; and; or`), `ecdsa::der_start` (61 jcc on the public signature's leading zeros and its bounds).
  - **14 gone out of line**, now inlined: `select_n`, `pow2_mod`, `limbs_to_be_n`, `limbs_from_be_n` (into `rsa_pss_sha256_sign`), `mont::limbs_from_be`, `add_mod`, `sub_mod` (into `point_add_ct`, `p256_ecdsa_sign`, `p256_ecdh`, `fe_from_be`, `scalar_in_range`), and 7 alloc/vstd instantiations that had no caller in the old object either (their uses were already inlined); `do_reserve_and_handle` and `finish_grow` stay out of line (`finish_grow` lost its size-0 branch: its only caller passes cap >= 8).
  - **33 changed**, all **Clean**: no conditional jump, indirect jump or memory index on a secret; every masked select is still data flow. Per group: RSA/bignum (`rsa_pss_sha256_sign` 1460 instructions, 127 jcc, all public: modulus bits, allocation results, EMSA/MGF1 lengths, nl bounds and counters, the bit counter, drops; 22 cmov on the public n and nl; 11 setcc, carries and the exponent bit, read by no jump; `mont_mul_n`, `pad_be`, `cond_sub`, `load_be64`), ECDSA (`p256_ecdsa_sign` 30 jcc as before: `#1`-`#4`, the 4-attempt counter, HMAC pad counters, d's length; `#3`/`#4` are now a sign test of `acc | -acc`, one bit as before; two `scalar_in_range` calls at 0x2b and 0xb29; `serialize_ecdsa_der` 125 -> 4 jcc with `der_start` out of line; `push_der_uint` same opcodes), P-256 (`point_add_ct` read whole for the first time, 0 jcc; `mont_mul`, `mont_pow`, `scalar_mult_ct`, `p256_public_key`, `scalar_in_range` with 0 jcc and one result bit, F1 stays closed, `p256_ecdh` 11 -> 7 jcc, all public peer data or declassified), AES/GCM (`sbox_ct` now 0 jcc/cmov/setcc and no memory operand but push/pop, its 7 `cmovns` became `sar $7` masks; `encrypt_rk`, `expand_key`, `aes128_encrypt_block`, `gctr_append`, `gcm_tag_exec`, `ghash_padded` with the same secret-flag `cmov`s of `gf128_mul_exec` as before, `aes128_gcm_open` identical text, `aes128_gcm_seal`), SHA-256/HMAC/HKDF (`compress`: Ch is now `(e & f) + (~e & g)`, branch-free; `sha256_cat`, `sha256`, `hmac_sha256_core`, `hmac_sha256`, `hkdf_extract` identical text; `hkdf_expand` +3 jcc on public lengths).
  - **`ct_mask` accounting, `rsa_pss_sha256_sign` 8 -> 3 call sites.** Source uses: `cond_sub` (bignum.rs:583) and `select_n` (bignum.rs:694); `cond_sub` is called by `mont_mul_n` (bignum.rs:670) and `pow2_mod` (:1159), `select_n` by `pow_step_ct` (rsa.rs:493), and `mont_mul_n` on this path at rsa.rs:480, 485, 737, 746, 747, 754. Mapping: rsa.rs:480 `mont_mul_n(r, r)` -> inlined `cond_sub` -> PLT32 **0xec0** (en from `cmp %r14,t[nl]; sbb; inc; xor $1`); rsa.rs:485 `mont_mul_n(s, x)` -> inlined `cond_sub` -> **0x1209**; rsa.rs:493 `select_n` -> **0x1314**, its argument the exponent bit from `bt` at 0xc5b, `setb 0x8(%rsp)`, reloaded by `movzbl` into `%dil`; `pow2_mod` (inlined) -> out-of-line `cond_sub` at 0xaa6 -> `cond_sub`'s own site; rsa.rs:737/746/747/754 -> out-of-line `mont_mul_n` (0x921, 0xaf7, 0xb24, 0x144c) -> `cond_sub`. The 8 became 3 because the exponent-bit loop is no longer unrolled (counter `%r15b`, `cmp $0x8`) and its two Montgomery products are inlined with their final subtractions: 2 `ct_mask(en)` plus 1 `ct_mask(bit)` per iteration, where the old build had 8 unrolled `ct_mask(bit)` and 16 out-of-line `mont_mul_n` calls. Every mask reaches only `not`, `movq`/`pshufd`, `and`/`pand` and `or`/`por`; no jcc, cmov or setcc reads one; the function's only `neg` is the public `-min(n.len(), 512)` at 0x61, and its `sbb reg,reg` sites form `en` (ct_mask's 0/1 argument) or the `sub_n` borrow chain, so no mask is computed inline in place of a call. Under `nl == 0` (excluded by `requires 1 <= nl`) LLVM skips the dead second product and select: public, but it shows a dead mask's `ct_mask` call can be deleted.
  - **Shape note (N1, not a finding):** in `point_add_ct` three masked selects became `cmov` on a secret flag where the old code used and/or masks: the two `select4(eqx, ..)` (8 `cmovns` at 0x6ca-0x729 on the sign of `acc | -acc` of `a.x ^ b.x`) and the fused `fe_add(a.y, b.y)`/`fe_is_zero` select (0x176). A `cmov` is data flow, the kind the old read accepted at the old 0x4b0 and in `ghash_padded`; none became a branch. This is the drift "what stays fragile" anticipates.
  - Doc drift left for the body (historical, unedited): Function table section 3 says `p256_ecdsa_sign` holds an inlined `reduce_n`; it now holds `add_mod` and `limbs_from_be` and calls `reduce_n` three times. The Scaffold Task 4 record's "2 `setb` (the `+ n` carries of `reduce_n`/`ecdsa_s_exec`)" are now inside the out-of-line `reduce_n` as `sbb`; the one `setb` left in the signer is the inlined `add_mod` carry.
  - Structural checks changed in this commit (step 5's second branch, with this read): `ct_mask` at least 3 sites in `rsa_pss_sha256_sign` (was 8) and 1 in `cond_sub`; the `select_n` row removed (it is inlined, its call is the 0x1314 site); the `scalar_in_range` rows hold unchanged. A second checkout of the same commit at another path gives the same digests (`ok (136 fns)`): the driver is named by its bare name on `PATH`, since cargo hashes a wrapper's path into `-C metadata`. Timing: not re-run (step 4a).
- **2026-12-01, sc-fd5 Task 15 stage F (this commit), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Crypto's buffers are `vec![0; n]` at their final length, written in place by `copy_at` and `Vec::set` at public cursors (stage C2a, 19b248b; ruling 12), where 9b4 Task 7a had `CapVec` (its `new(n)` fill count is data in a secret local to the CT checker), and byteq's `CapVec` lost its growth path to a fixed-length buffer in stage B (a4d9c5d on). Baseline: the digests of ab33b5e (the last read), rebuilt by the Recipe from `git archive ab33b5e` in a scratch tree: its dump hashes to every pinned line (the gate's diff against the tracked file was empty). Against it, 22 symbols moved (one of them renamed) and the byteq lines went; units 1, the `objdump` line, the other 17 digests and the `U` block are unchanged, and every structural check passes. Read per the update protocol, by diffing each symbol's normalised text against the same symbol's text from the baseline build and reading whole the ones whose code changed.
  - **14 moved with identical code.** `cond_sub`, `mont_mul_n`, `select_n`, `p256_ecdsa_sign`, `push_der_uint`, `serialize_ecdsa_der`, `load_be64`, `fe_from_be`, `p256_ecdh`, `p256_public_key`, `point_add_ct`, `scalar_mult_ct`, `compress`, `sha256_cat`. Same instruction count, same jumps, cmovs, setcc and indexed operands (the counts above agree, for each, between the two builds), and the two normalised texts are equal once `Lanon.<n>` is blanked. The only differing lines are the `R_X86_64_PC32 .Lanon.<n>` / `.data.rel.ro..Lanon.<n>` relocations, each lowered by exactly 4: crypto's object has 4 fewer anonymous constants (panic locations of the deleted `CapVec` and loop sites) ahead of theirs, so the later constants renumber. The constants' contents are data (not hashed), as the Gate section says. No read of these beyond the equality is due, as at the 2026-11-02 and 2026-11-16 re-digests.
  - **8 symbols with changed code, each read whole** (instr / conditional jumps / cmov / setcc / indexed non-`lea` operands by this read's count, baseline -> now):
    - `bignum::pad_be` 84/6/0/0/1 -> 105/8/3/0/5. The `Vec` of `d` is `__rust_alloc_zeroed(n)` and the bytes are copied in (`n` is public: D7). Jumps: `n == 0`, the allocation result, `len >= n` (to a `memcpy` tail), `len == 0`, the vectoriser's threshold (`cmp $0x11`), the 16-byte loop's `jne` on its counter, and the byte loop's `cmp n, idx; jae` bounds check against the public cursor. The 3 cmov are `max`/`min` of lengths for the vector trip count. The byte load is `movzbl (%r12)` with a pointer that is incremented, the store is at the public index `%rdi`. The old register-indirect `call *` (the `grow_one` GOT call) is gone.
    - `ecdsa::push_der_uint_cap` 88/10/0/0/6 -> 120/12/5/0/9. Same `js` on the first byte of r or s as `push_der_uint` (r and s are the signature, public output), now with the fixed-buffer cursor: `cmp cap, len; jae panic_bounds_check` before each store, a 4-byte vector copy with a trip-count cmov chain (lengths), and the byte loop on a public counter. No secret operand reaches an address.
    - `ecdsa::serialize_ecdsa_der_cap` 399/125/1/0/4 -> 392/125/1/0/4. The 125 jumps are the unrolled leading-zero scans of r and s (`cmpb $0x0,k(%rdi); jne`, one per octet, as in `serialize_ecdsa_der`, which has the same text as before), the signature's public bytes. It differs from `serialize_ecdsa_der` in the frame, the cursor stores and the callee (`push_der_uint_cap`).
    - `gcm::aes128_gcm_seal` 82/3/0/0/0 -> 79/2/0/0/1. `add $0x10; js` (length overflow), the allocation result; `gctr_write` and `gcm_tag_exec` are PLT32 calls; the tag is written with one `movups` at `r12 + pt.len`, an address from public lengths.
    - `gcm::aes128_gcm_open` 90/5/0/0/1 -> 91/5/0/0/1. The tag compare is the baseline's: `pcmpeqb; pmovmskb; xor $0xffff; je`, the declassified `diff != 0` of row `aes128_gcm_open#1` (the same expression as at 673db1a; the row's line moved to gcm.rs:974 and TRUSTED.md follows it). Other jumps: `len < 16`, `n == 0`, the allocation result.
    - `gcm::gctr_write` (renamed from `gctr_append`) 234/17/1/0/4 -> 291/25/4/0/13. The 12 unrolled `test`/`cmp $k,%rdx; je` are the bounds checks of the nonce's 12 octet loads against its length, the loop is on `pos < x.len()` (`cmp %r14,%rbp; jb`), the vectorised XOR and copy loops test counters and `cmp n, idx; jae` bounds, the 4 cmov are `min(16, x.len - pos)` and a trip-count clamp. The counter block is built from the nonce, the 32-bit block counter and `encrypt_rk` (a call), and stored at `rsp + 0x10..0x1f`; the plaintext is only XORed (`xorps`, `xor (%rcx,%rsi,1),%edi`) at the public cursor. No address or branch depends on a key or data byte.
    - `hkdf::hkdf_expand` 205/13/2/0/3 -> 271/22/10/0/18. `buf` and `out` are both `__rust_alloc_zeroed`. Jumps: `len < 0` (`js`), `len == 0`, the two allocation results, `info.len` bounds and vector trip counts, the block loop `cmp $0x1; jne`, `cmp r12, rbp; je` on the block counter, the copy loops' counters. The 10 cmov are `min`/`max` of lengths. The PRK and the info reach `hmac_sha256_core` through its PLT32 call; no byte of either is branched on or used as an index.
    - `rsa::rsa_pss_sha256_sign` 1307/96/18/4/46 -> 1428/136/20/4/91. Same structure as the 2026-11-17 read: the d bit-length scan at the top is the cmov chain on the top bits of d's last 512 octets (`test $k,%dil; cmovne`, 16 cmov in the loop body, no branch); the exponent loop loads one byte of d at the public index (`movzbl (%rax,%rcx,1)` at 866), takes its bits by `shr; and`, and makes the 8 `pow_step_ct` calls with no conditional or indirect jump between that load and the last call (the `nojcc-between` rule passes on this build); the only `jne` after them is the byte counter's. The +40 jumps are: the unrolled `cmp $k,%r13; je` copies of the salt into the mp and db buffers (about 64: salt length, public), the vectoriser's thresholds and trip-count compares, and `cmp n, idx; jae` bounds checks on the public cursors of the new final-length buffers; nothing tests a byte of d, the salt or the message. The two buffer-xor loops (`movups` pairs) and the signature's byte serialisation (`shr $0x38 ... rol $0x8,%si`, the new `rol` and `movabs` of the copy loops) run over output and public lengths. The masked-DB xor is one vector loop over `emLen - 33` with a byte remainder, behind one runtime overlap test on the buffers' addresses (`sub %r13,%rdx; cmp $0x1f; jbe`) and a trip-count test, so it reveals only public pointers and lengths. The `imul` run (10, as at the baseline) takes only public operands. Its 8 `__rust_alloc_zeroed` calls take public sizes (72, 36, and lengths from n, the salt length and the hash blocks).
  - **Removed and renamed.** The `X` line `<byteq::capvec::CapVec<u8>>::push_slice` and its `I` line are gone: no symbol of crypto's units calls byteq code any more, so no read of byteq's text is due. `gctr_append` became `gctr_write`. The `I` line `__rustc::__rust_alloc` became `__rustc::__rust_alloc_zeroed` (liballoc's zeroing allocator shim, toolchain code, not hashed: its size argument is a public length at every call site: `pad_be` 1, open 1, seal 1, `hkdf_expand` 2, the signer 8). The `I` lines `grow_one` (from ecdsa's `Vec` writer), `memcpy`, `memset`, the panic and unwind symbols are as before.
  - **Clean**: no branch, cmov selector, setcc or memory index on secret data outside the `ct-declassify:` rows, which hold as before. Timing: the signer and `p256_ecdsa_sign` are timed targets (`p256_ecdsa_sign`'s code is unchanged, the signer's changed); the signer's timing test was not re-run (sanity measurement only, step 4a).
- **2026-12-02, sc-fd5 Task 15 M3: merge of phase-sc at 52687ea (Task 16: the shipped build is the analysed build) into phase-sc-fd5 at 9a93686 (this commit), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** fd5's crypto (ruling 12's `vec![0; n]` buffers, `copy_at`, `gctr_write`, the `_cap` DER writers, `pow_step_ct` and the `#[inline(never)]` set of the RSA exponent rule) meets Task 16's shipped build (Erase mode, `-Zinline-mir=no`, `.cargo/shipped.toml`); crypto's source is fd5's with Task 16's unconditional `#[ct::secret]`/`#[ct::public]` spelling. 1 unit, 144 functions (102 of them `verus!` ghost stubs, never called). Each symbol was compared with both parents' builds of this gate (scratch worktrees of 52687ea and 9a93686, each reproducing its own tracked file: `ok (136 fns)`, `ok (40 fns)`), on the normalised text with the crate disambiguator (`Cs..._`) and the `anon.N` counters masked:
  - **45 unchanged** against 52687ea's digests.
  - **59 ghost stubs** equal to 52687ea's but for the `anon.N` counter of their panic location, and **4 new ghost stubs** of the same 8-instruction shape (`push %rax; lea .rodata; lea .data.rel.ro; mov $0xe; call core::panicking::panic`): `ecdsa::lemma_ecdsa_der_len`, `ecdsa::spec_ecdsa_der_len`, `sha256::lemma_pad_block`, `sha256::lemma_pad_tail`. Never called.
  - **24 equal to 52687ea's text modulo the crate hash and `anon.N`** (Task 16 lane C's read, 2026-11-23, carries): `aes::aes128_encrypt_block`, `aes::encrypt_rk`, `aes::expand_key`, `aes::sub_bytes_exec`, `bignum::cond_sub`, `bignum::mont_mul_n`, `ecdsa::der_start`, `ecdsa::p256_ecdsa_sign`, `ecdsa::serialize_ecdsa_der`, `gcm::gcm_tag_exec`, `hkdf::hkdf_extract`, `hmac::hmac_sha256`, `hmac::hmac_sha256_core`, `mont::load_be64`, `mont::mont_pow`, `p256::fe_from_be`, `p256::p256_ecdh`, `p256::p256_public_key`, `p256::point_add_ct`, `p256::scalar_in_range`, `p256::scalar_mult_ct`, `sha256::compress`, `sha256::sha256`, `sha256::sha256_cat`.
  - **9 equal to 9a93686's text modulo the crate hash and `anon.N`** (fd5 stage F's read, 2026-12-01, and the 9b4 Task 7a reads carry; `#[inline(never)]` or ruling 12 keeps these out of line, so `-Zinline-mir=no` does not move them): `bignum::pad_be`, `bignum::select_n`, `ecdsa::push_der_uint_cap`, `gcm::aes128_gcm_open`, `gcm::aes128_gcm_seal`, `gcm::gctr_write`, `hkdf::hkdf_expand`, `rsa::pow_step_ct`, `sha256::sha256_block`.
  - **3 read whole** (instr / conditional jumps / cmov / setcc / indexed non-`lea` operands):
    - `ecdsa::ecdsa_der_len` (new out of line; 39/2/0/0/2): two PLT32 calls to `der_start` (the leading-zero scans of r and s, out of line since Task 16), two bounds checks `cmp; jae panic_bounds_check` of those offsets against `rs.len()`, two byte loads at them (`movzbl (%r15,%rbx,1)`), whose top bits are added into the DER length. r and s are the signature, public output.
    - `ecdsa::serialize_ecdsa_der_cap` (9a93686: 380/125/1/0/4 -> 80/4/0/0/4): the 125 unrolled leading-zero jumps are now `der_start`'s (two PLT32 calls; lane C read it); the 4 jumps are the two bounds checks of `der_start`'s results and the fixed-buffer cursor's `cmp cap, len; jae` twice; then the SEQUENCE tag and length stored at the public cursor and two tail calls to `push_der_uint_cap`. All on the public signature.
    - `rsa::rsa_pss_sha256_sign` (9a93686: 1331/136/20/4/91 -> 1334/136/20/4/91; 52687ea: 1460/127/22/11/135): against fd5's text, the same instruction mix and branch structure: two stack slots swapped (`0x10(%rsp)`/`0x18(%rsp)`), a register renamed in the limb-to-bytes stores (`%rsi` -> `%rdx`), the two pointer operands of the masked-DB xor loop swapped (a public-length loop over `db` and `dbMask`), one `panic_bounds_check` tail placed differently, and every jump target shifted with them. The exponent loop is `pow_step_ct`'s (out of line, `straight`, text unchanged), so the signer's per-bit block is the 8 PLT32 calls ct-structure.sh checks. 52687ea's text inlined `select_n` and the exponent step; fd5's `#[inline(never)]` set keeps them out of line here.
  - **3 gone** against 52687ea: `gctr_append` (renamed `gctr_write`, fd5) and the two `RawVecInner` reserve paths (crypto no longer grows a `Vec`, ruling 12). **11 new**: `select_n`, `pow_step_ct`, `gctr_write`, `push_der_uint_cap`, `serialize_ecdsa_der_cap`, `ecdsa_der_len`, `sha256_block` and the 4 stubs above, each in a class above.
  - `U`/`I` lines: `U tls crypto::sha256::sha256_block` (9b5, as at 9a93686); the `I` block is fd5's (52687ea's gate had none) plus `I core::panicking::panic`, the ghost stubs' callee. No `X` line.
  - Structural checks (scripts/ct-structure.sh, fd5's RSA exponent rule) all pass on this build, `--update` included. Task 16's edit of the old inline checks (`ct_mask` 3 sites in the signer, the `select_n` row dropped) described a tree where `select_n` and the exponent step were inlined; with fd5's `#[inline(never)]` set they stay out of line under `-Zinline-mir=no`, so the merged gate keeps fd5's rules unchanged.

  **Clean.** Timing: the signer's code moved only by register and stack-slot allocation; no timing re-run.

- **2026-12-07, CT-BIN on phase-sc at 86c5d66 (F-CT, F-SHL, the siphash and L-QB merges; this commit adds only `#[inline(never)]` on `rsasp1`, and the build's digests are those of 86c5d66 without it), rustc 1.98.1, GNU objdump 2.46.1-1.fc44. Read done; digests written by this record's commit after the F-E9R merge (`--update`, sha256 `606c77978a9c62a6c7b1c643d3351eca703abcfe6ce5d2bee99af24d99881f31`; the `D` check item below).** Baseline: the digests of 7321404 (the last write), rebuilt by the Recipe from `git archive 7321404` in a scratch tree: `ct-binary: ok (144 fns)`, so the comparison is against the code that was read. Each symbol of this build compared with the baseline's on the normalised text, crate disambiguators (`Cs..._`) and `anon.N` counters masked. Units 1 and the `objdump` line unchanged; 172 functions (144 + 28 new, none gone).
  - **5 byte-identical, 135 equal modulo the crate hash and `anon.N`.** crypto's crate hash moved with its build inputs (new modules, F-CT's `[profile.release.package.crypto]` entry) and new anonymous constants renumber the later ones; the constants' contents are data (not hashed). Their readings carry, as at the 2026-12-01 and 2026-12-02 records. `serialize_ecdsa_der_cap` (F-CT's "der_cap" drift) is in this class.
  - **19 new ghost stubs**, each the 8-line Erase-mode template (`push %rax; lea .rodata; lea .data.rel.ro; mov $0xe,%esi; call *core::panicking::panic@GOTPCREL`, one md5 over the 19 with the anon counter masked): `gcm_sel::{lemma_gctr_prefix, zeros, masks_ok}`, `siphash::{sip_absorb, token_key_spec, siphash24_16_spec, lemma_token_key_inj, le64, add64, rotl64, sip_round}`, `p256_group::nt::{lemma_lucas, lucas_fs_ok, lemma_powmod, npow, powmod, lucas_ok, prod_pow, prod_from}`. No relocation of any function names one (symbol or `.text` section), so they are never called.
  - **2 changed in the label of one call only.** `aes128_gcm_seal`: the normalised texts differ in one line, `call 113 <.Lanon.107+0x13>` against `<.Lanon.192+0x3>`, objdump's name for the unwind call site's own address (the call is the `_Unwind_Resume` PLT32 relocation, the same in both); 71 instructions, 2 jcc, as read on 2026-12-01. Read whole: the same text.
  - **Read whole** (instr / conditional jumps / cmov / setcc / indexed non-`lea` operands; secrets as declared by each fn's `#[ct::secret]`):
    - `gcm::tag_ne` (new, 61/16/0/1/1; secret `t`, `ct`, public `n`): 16 unrolled `lea k(%rcx); cmp %rdx; jae` bounds checks of `n + k` against `ct.len()` (public), then `movdqu (%rsi,%rcx,1)` (ct at the public offset n) and `movdqu (%rdi)` (t), `pcmpeqb; pmovmskb; xor $0xffff; setne %al; ret`. All 16 bytes compared, no branch on any byte: the verdict leaves as a bit. **The one declassify site** (`ct-declassify: crypto::gcm::tag_ne#1`, gcm.rs:900, `declassify(diff != 0)`) is this returned bit; each caller branches on it exactly once, `call tag_ne; test %al,%al; je` (`aes128_gcm_open` 0x7e, `aes128_gcm_open_sel` 0x228).
    - `gcm::aes128_gcm_open` (82/5/0/0/0, was 83/5/0/0/1): the inline `movdqu; pcmpeqb; pmovmskb; xor $0xffff; je` became `call tag_ne; test %al,%al; je`; the rest is the old text with registers renamed. Jumps: `ct.len() < 16`, the verdict, `ct.len() - 16 == 0`, the allocation result, an unwind drop on the capacity.
    - `bytes::copy_at` (new, 47/5/3/0/3; secret `dst`, `src`, public `at`): `src.len() == 0`; the vector threshold `cmp $0x10` on min(dst.len() - at, src.len() - 1) + 1; the 16-byte loop counter; the byte loop's `cmp dst.len(), at + j; jae panic_bounds_check` and its counter. cmovs are that min and the trip-count remainder (lengths). Loads at `src + j`, stores at `dst + at + j`: public cursors.
    - `gcm_sel::sel_block` (new, 33/0/0/0/0; secret `m`, `t0..t3`): the four 16-byte tags and the four mask bytes at fixed offsets; each mask byte is broadcast (`punpcklbw; pshuflw; pshufd`) and applied with `pand`, the four results `por`ed. No branch, no index.
    - `gcm_sel::shift_sel` (new, 152/16/0/0/6; secret `w`, `m`, public `lo`, `end`): `n = end - lo - 1` by `not; add`, `js` (capacity overflow) and `je` (n == 0) on it; the allocation result; in the loop, `cmp i, n - 1|n - 2|n - 3` (public counter against public n) choose which of the four bytes `w[lo + 1 + k + i]` are loaded, each behind `cmp w.len(), lo + 1 + k + i; jae panic_bounds_check`; the push's `cmp cap, i; jne` before the unreachable `grow_one`; the loop end on i == n; the unwind drop on the capacity. The four mask bytes are loaded once at fixed offsets and enter only `and`/`or`. Loads at `w + lo + 4 + i - k`, the store at `x + i`. The selector `d` (RFC 9001 §9.5's packet-number length) reaches no branch, index or count.
    - `gcm_sel::aes128_gcm_open_sel` (new, 315/21/3/0/2; secret `key`, `nonce`, `w`, `d`, public `lo`): `masks(d)` inline as arithmetic (`lea 0xff(%rbx); shr $8; add $0xff` and the `xor $c` variants, packed into one 32-bit word), no branch on d. The 21 jumps: slice bounds `lo + k` against `w.len()` and `w.len() - 16` (7, k = 1..4), `w.len() < 16`, the **tag verdict** (0x228, above), `n = e - lo - 1` sign and zero (`js`, `je`), two allocation results, `n == 0` before `keep_sel`'s buffer, the keep loop's end and capacity compare, and 5 drop paths on capacities. The 3 `cmovb` are `keep_sel`'s `i < n - k` (public counter against public n) choosing `y[i]` or 0; the mask bytes enter only `and`/`or`. Indices: `y + i` load and `p + i` store at the counter. `expand_key`, four `gcm_tag_exec`, `sel_block`, `tag_ne`, `shift_sel` and `gctr_write` are PLT32 calls; every length passed is from `lo`, `w.len()` and constants.
    - `gcm_sel::aes128_gcm_seal_sel` (new, 566/46/0/2/18; secrets as open_sel): `masks(d)` as in open_sel. The 46 jumps, each with its flag producer: `n` sign and zero (`add`; `js`, `je`), the allocation results (`test %rax`; 2), slice bounds `lo + k` against `w.len()` and `n - k` underflow (`cmp`/`seta`/`sete` on lengths; 7), `e + 16` overflow (`js`), the output loop's end on the counter, `cmp lo + k, i` (`jae`/`jb`, 7: which of `w[i]` and `ys[i - lo - k]` is loaded, public counter against public lo), `cmp n, i - lo - k; jae panic_bounds_check` (4), the push capacity compares (`jne`, 3) and the 15 unrolled tag pushes' `cmp $k` of capacity minus length, and 4 drop paths. The 2 setcc are `sete` (n == 0) and `seta` (lo + 2 > w.len()), or'ed into one slice-bounds jump. The tag's 16 bytes are read at fixed stack offsets 0x3c-0x4b and stored at the public cursor. No branch, cmov or index reads d, a mask byte, a key, nonce or data byte.
    - `bignum::pad_be` (104/9/3/0/5, was 97/8/3/0/5): one new jump, `test n; js` (the `vec![0; n]` capacity check, n public), and the frame (`push %rbp; push %rax`); the rest is the 2026-12-01 text: `n == 0`, the allocation result, `len >= n` to the `memcpy` tail, `len == 0`, the vector threshold, loop counters, `cmp n, idx; jae` bounds. d's bytes are copied at public offsets.
    - `rsa::rsasp1` (new out of line, the exponent loop's fn; 630/46/0/4/39; secret `n`, `d`, `em`, public `k`): three PLT32 `pad_be` calls (8·nl, k, 8·nl, public); `limbs_from_be_n` for m and a as two `load_be64` loops behind `cmp $0x40` bounds and counters on nl; `neg_inv64` as the `imul` chain, no jump; `mont_mul_n` into Montgomery form; `pow2_mod` inline: the counter on 128·nl, the add/adc loops on nl with `cmp $0x40` bounds, the 4 `setb` carries, one PLT32 `cond_sub` per round; two more `mont_mul_n`. **The exponent loop:** the bounds check `cmp %rcx,%r14; je panic` of j against d's padded length (k, public), the byte load `movzbl (%rax,%rcx,1)` at 0x4d9 (d_be's pointer from 0x98(%rsp), `pad_be(d, k)`'s result, at the public counter j), then 8 blocks: `shr $k; and $1` (the first `shr $7`; bits 2 and 1 through `%al` and `movzbl %al,%ecx`), the bit into `%ecx` (`pow_step_ct`'s `bit`), PLT32 `pow_step_ct`, and the 512-octet copy back through a GOT-loaded `memcpy` (`call *%rax`, then `call *%r12`). No jump of any kind from 0x4d9 to the eighth call (0x667); the loop end is `cmp %rcx,k; jne` after it. Then `mont_mul_n` out of Montgomery form, `limbs_to_be_n` inline (the `cmp $-0x200` limb bound, 4 byte-store bounds checks on 8·nl, byte stores at public offsets), the k-octet result (`js`/`je` on k, the allocation, `8·nl - k` bounds, the vector copy's thresholds and counters) and drop paths on capacities. All 46 jumps compare nl, k, a counter, a constant bound, a capacity or an allocation result. The 39 indexed operands are limb arrays at counters (`0x4b8(%rsp,%r13,8)` etc.), d's byte at j and the output cursor. The 8 register-indirect calls are the GOT-loaded `memcpy`.
    - `rsa::rsa_pss_sha256_sign` (718/91/20/0/55, was 1331/136/20/4/91): the exponent machinery left for `rsasp1`, called once through `call *crypto::rsa::rsasp1@GOTPCREL` (0x9f7) with (n, d, em, k). Left: `modulus_bits` over n's last 512 octets (the 18 `cmovs`/`cmovne` on n's bits and 2 `cmovb` on n's length; n is public); `sha256_cat` (PLT32, 3); the 72-, `emLen - 33`-, `blocks·32`-, 36- and `emLen`-octet `__rust_alloc_zeroed` buffers (public sizes); the salt copied into mp and db behind 64 unrolled `cmp $k,%r14; je` bounds checks on the salt's length (32, public), its bytes only stored; the MGF1 loop on the block counter with its 4 counter octets; the masked-DB xor as a 32-byte vector loop and a byte loop on lengths, behind the overlap test `sub %r15,%rdx; cmp $0x1f; jbe` on buffer addresses; the top-bit clear `shl %cl; shr %cl` with `%cl` from the public bit length; H and `0xbc` at fixed offsets from the end; drop paths, one on the flag `0xc(%rsp)` (whether a zero-length buffer was allocated). Every jump compares n's length, a counter, a length, a capacity or an allocation result; none reads d (only passed on), the salt or the message.
    - `siphash::siphash24_16` (new, 161/0/0/0/0; secret `key`, `m`): the key and message words loaded at fixed offsets (`(%rdi)`, `0x8(%rdi)`, `(%rsi)`, `0x8(%rsi)`), then only `add`, `xor`, `rol` and `movabs` constants. No branch, no index, no call.
    - `siphash::token_key` (new, 36/0/0/0/0; secret `key`, `t`): three calls to `siphash24_16` through one GOT-loaded register (`call *%rbp`), with the two constant inputs (`.Lanon.192`, `.Lanon.193`) and t, then `xor (%rbx)`, `xor 0x8(%rbx)` with t's words. No branch, no index.
  - `U` lines: `U tls crypto::ecdsa::serialize_ecdsa_der` is gone and `U tls crypto::ecdsa::serialize_ecdsa_der_cap` and `U tls crypto::ecdsa::ecdsa_der_len` are new: tls's source no longer calls `serialize_ecdsa_der` (tls/src/sign.rs:91-92 calls `ecdsa_der_len` and `serialize_ecdsa_der_cap`), so the line went with the call, not into inlined code. New: `U tls crypto::bytes::copy_at` (tls/src/hkdf_label.rs), `U quic crypto::gcm_sel::aes128_gcm_open_sel`, `U quic crypto::gcm_sel::aes128_gcm_seal_sel` (quic/src/pkt_ct.rs), `U quic crypto::siphash::token_key` (quic/src/route/table.rs). New `pub fn`s with no `U` line: `siphash24_16` (no caller outside crypto) and `rsasp1`, whose other caller is `crates/shell/src/load/pratt.rs` (the RSA key's primality certificates, whose nodes hold the secret primes p and q and primes of p - 1 and q - 1), outside the pre-F-E9R shipped `-p server` build. Since F-E9R (cb9b44e) the shipped build is `-p server -p shell -p os` and `U shell crypto::rsa::rsasp1` is in the built block: a GOTPCREL call from `shell::load::pratt::check_nodes` (+0x4c7, +0x584; `modpow_is_one` inlined) with n = the node's prime, d = q - 1 or (q - 1)/f, em = the witness and k = the prime's octet length, rsasp1's read contract if the certificate's shape (node count, prime lengths, factor counts) is public. The caller is not constant time: the inlined `big::is_one` returns at the first nonzero byte of the result, `listed_in` at the first match and `eqv` short-circuits, on values derived from p and q, and the factor loop runs once per prime factor of each node's q - 1. `big::sub_w` (behind `lt`) read whole: branch-free on the octets in this build (the borrow is `shr $0xf` of the 16-bit difference; its jumps are on w, the allocation, `w - 1` against y's length and the loop counter; loads and stores at the counter), though its source borrow is an `if` on the octets, which LLVM need not keep branch-free. Reading (rulings CT-BIN-R1/R2, 2026-12-07): `rsasp1` itself meets its contract at this call; the caller's non-constant-time handling is shell's code, in CT scope and open as carryover sc-load-ct (fill SH-CT: load's key checks as ct-check roots, the certificate's shape public, p, q and d secret); it does not hold the digests.
  - `I` lines: one new, `__rustc::__rust_alloc` (liballoc's allocator shim, toolchain code, not hashed). Its callers are `shift_sel` (`with_capacity(n)`, n = end - lo - 1), `aes128_gcm_open_sel` (`keep_sel`'s `with_capacity(n)`, inlined) and `aes128_gcm_seal_sel` (`with_capacity(w.len() + 16)`): public sizes. `grow_one` (already an `I` line) is called from their pushes, unreachable below the proved capacity, behind a length-versus-capacity compare.
  - Structural checks: with this commit's rules (Gate, "What it checks": the `eq`, `callers` and `nojcc-between` rows moved from the signer to `rsasp1`, `out rsa_pss_sha256_sign` added, `#[inline(never)]` on `rsasp1` for the inline lint) all pass on this build. Before the move they failed on phase-sc since F-SHL (the signer had 0 calls to `pow_step_ct`; its only caller was `rsasp1`). The rows keep their strength: exactly 8 PLT32 calls, the caller set `{rsasp1}` exactly, the straight span from the byte load of d to the eighth call. `nojcc-between`'s `movzbl` is d's byte load at 0x4d9 above, not a byte of `pad_be`'s or `load_be64`'s loops (those are PLT32 calls out of `rsasp1`).
  - **The dependents' `D` check, cleared at the source.** On 86c5d66 tls defined `verus_builtin::get_variant_field::<tls::config::SigningKey, crypto::rsa::RsaPrivateKey>` and `<tls::config::SpecSigningKey, crypto::rsa::RsaKeySpec>` (since the L-QB merge 7e8b451, found by bisecting phase-sc's first-parent history from 7321404): the shipped-build bodies of the spec accessors `verus!` synthesizes for every enum variant field, which became definitions of their own once tls grew from two codegen units to four. Read whole: the second is the 8-line stub template above; the first is the same with its owned `SigningKey` argument saved (`push %r14; push %rbx; push %rax; mov %rsi,%rbx`) and a landing pad that calls only `core::ptr::drop_glue::<tls::config::SigningKey>` and `_Unwind_Resume`; no relocation in any dependent names either. The gate is unchanged: the variants now hold tls structs (`RsaKey(pub RsaPrivateKey)`, `SpecRsaKey(pub RsaKeySpec)`), so the stubs are `get_variant_field::<.., tls::config::RsaKey>` and `<.., tls::config::SpecRsaKey>`, tls's units define no `crypto::` symbol, and ct-binary.sh prints no `D` line (docs/rca/2026-12-07-ct-binary-red-across-merges.md). The crypto digests built after the change equal those read here (sha256 `a03e13e79ad25becfbe733a9016b13268cf56c9339cebd7a11634129472b2988`). After the F-E9R merge (b18bb40) the build's inputs moved crypto's crate hash: of the 172 functions, 138 are byte-identical to that build and 34 equal modulo the crate hash and `anon.N`, and against 7321404 the classification is the one read above. The built file is then sha256 `606c77978a9c62a6c7b1c643d3351eca703abcfe6ce5d2bee99af24d99881f31`, with `U shell crypto::rsa::rsasp1` (above) as its one new `U` line.

  **Clean**: no branch, cmov selector, setcc or memory index on a secret (key, nonce, plaintext, `d`, the packet-number selector, tag bytes before the verdict, salt, message) outside `tag_ne#1`'s verdict bit, branched on once per open. Timing: the signer's code moved (the exponent loop out of line into `rsasp1`, whose per-bit code is `pow_step_ct`'s, unchanged); `aes128_gcm_open`'s compare moved into `tag_ne`; no timing re-run (sanity measurement only, step 4a).
- **2026-12-07, phase-sc-int at the SH-LOAD merge (base 82ea1e82), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Dependent extended: quic (VN-B, 618bdaff, sc-vn-builder: `quic::stateless::version_negotiation` writes its reply into a buffer created at its final length), 1 `U` line (`U quic crypto::bytes::copy_at`, quic/src/stateless.rs:104 and :106), no `D` line, digests unchanged. Protocol step 2: the line is `U`, a call (the dependents' `D` check passes, so no `crypto::` symbol is defined in libquic and nothing was inlined); no crypto symbol changed, so no symbol read is due. Its arguments are public (the version-negotiation reply's CIDs, sent in clear). The line went unrecorded through four phase-sc merges because quick.sh did not run ct-binary for a dependent's change (docs/rca/2026-12-07-quick-binary-dependents.md).

- **2026-12-07, SH-COST goal 1 on phase-sc-shcost at e12974cf (base 2f1b335b), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** The loader's crypto callees state their work as a `Ghost<nat>` return (one unit per loop iteration): `pow_step_ct`, `mod_pow_ct`, `rsasp1`, `mont_mul_n`, `cond_sub`, `select_n`, `sub_n`, `pad_be`, `limbs_*_be_n`, `pow2_mod`, `neg_inv64`, `mont_pow`, `fe_inv`, `point_add_ct`, `scalar_mult_ct`, `sec1_encode_affine`, `p256_public_key` and `copy_at` return `(T, Ghost<nat>)` or `Ghost<nat>`; ghost counters and new spec and proof fns. No executable statement changed. Baseline: the digests of 2f1b335b, whose build's normalised per-function text was taken from a phase-sc worktree whose `digests` equals 2f1b335b's file byte for byte (`ct-binary: ok` on that tree). Each symbol compared on the normalised text with crate disambiguators (`Cs..._`) and `anon.N` counters masked. Units 1, the `objdump` line, every `U` and `I` line unchanged; 178 functions (172 + 6 new, none gone). Structural checks all pass on this build (8 PLT32 calls from `rsasp1` to `pow_step_ct`, the caller sets, `nojcc-between`, `straight pow_step_ct`).
  - **17 byte-identical, 149 equal modulo the crate hash and `anon.N`.** Their readings carry. `pow_step_ct`, `mont_mul_n`, `mont_pow`, `pad_be`, `p256_public_key`, `copy_at` and `ct_mask` are in this class: the `Ghost` element is zero-sized and their return ABI did not move. `mod_pow_ct`, `fe_inv`, `sub_n`, `neg_inv64`, `pow2_mod`, `sec1_encode_affine` and `limbs_*_be_n` have no symbol of their own (inlined into the fns read here, as before).
  - **6 new ghost stubs**, each the 8-line Erase-mode template (one md5 over the 6, the anon counter masked): `p256::{c_p256_public_key, c_scalar_mult}`, `rsa::{c_mod_pow, c_pow_step, c_rsasp1, lemma_c_rsasp1_cubic}`. No relocation names one, so they are never called.
  - **6 changed, read whole** (instr / conditional jumps / cmov / setcc / indexed non-`lea` operands; secrets as declared by each fn's `#[ct::secret]`):
    - `bignum::cond_sub` (124/8/2/1/16, was 120/8/2/1/16): the result is built in a stack temporary at 0x200(%rsp) (frame 0x600, was 0x400) and copied to the out pointer by one 0x200-octet GOT `memcpy` before the return; register renaming otherwise. Jumps, the `sbb` borrow, the mask and its `and`/`or` select are the 2026-12-01 text: counters on nl, the `cmp $0x40` limb bounds, `nl == 0`, the vector threshold `nl > 4`. The memcpy's size and addresses are constant.
    - `bignum::select_n` (83/5/2/0/10, was 77/5/2/0/11): the same temporary (frame 0x200) and one 0x200-octet `memcpy` to the out pointer; one `ct_mask` PLT32 call as before; the masked `pand`/`por` vector loop and byte loop on the counter, its `cmp $0x40` bound and `nl` compares. No new jump. The indexed operand that went is the stores' base moving from the out pointer to `%rsp`.
    - `p256::point_add_ct` (782/0/10/24/0, unchanged counts): frame 0x1e8 (was 0x1c8), `fe_inv`'s result read from 0x1c8(%rsp) (was 0x60); call offsets shifted by 3. The 10 cmov and 24 setcc are the 2026-12-01 text (the masked selects on the complete-formula flags).
    - `p256::scalar_mult_ct` (103/3/0/1/2, unchanged counts and opcode multiset): the inlined masked point select is rescheduled (the same 8 `pand`, 4 `por`, 2 `pshufd` on the same two masks, interleaved differently); the 3 jumps are the window counter and the bounds, as before.
    - `rsa::rsa_pss_sha256_sign` (722/91/20/0/55, was 718/91/20/0/55): `rsasp1`'s `(Vec<u8>, Ghost)` result is moved out of a stack temporary (one `movups` pair and a `mov` into the caller's slot); stack offsets of two temporaries move by 0x20 and jump targets by 0x1d. The 91 jumps, 20 cmov and the `rsasp1` GOT call are the 2026-12-07 record's.
    - `rsa::rsasp1` (708/46/0/4/36, was 632/46/0/4/39): register allocation and spills redone: the three `pad_be` results are each written to one reused temporary at 0x78(%rsp) and their (cap, ptr, len) words spilled; `limbs_from_be_n`'s two `load_be64` loops write a temporary then one 0x200 `memcpy`; each of the 8 `pow_step_ct` calls per byte is followed by two 0x200-octet `memcpy`s through the GOT-loaded `%rbp` (result to a temporary, temporary to the accumulator; the baseline had one). The 46 jumps, each with its flag producer: nl == 0 (`test %r15`), the two load loops' `cmp $0x40` bounds and counters, `pow2_mod`'s 128·nl counter and its two add/adc loops' bounds and nl compares, k == 0 (`cmpq $0x0,0x14c8(%rsp)`, k on the stack), the exponent loop's `cmp %rcx,0x60(%rsp); je panic` (j against d's padded length, `pad_be(d, k)`'s len word) and its end `cmp %rcx,0x14c8(%rsp); jne`, `limbs_to_be_n`'s `cmp $-0x200` bound and its 4 byte-store bounds `cmp %r13` on 8·nl, k's sign and zero, two allocation results, `8·nl - k` (`sub; jb`), the copy's vector thresholds and counters on k, and drop paths on capacities (`test` of a saved cap). The 4 `setb` are `pow2_mod`'s carries. The 36 indexed operands are at counters (`%rbp`, `%r13`, `%rax`, `%rcx`, `%rdx`, `%rsi`, `%rdi`) or nl (`%r15`). **The exponent loop:** d's byte load `movzbl (%rax,%rcx,1),%ebx` with `%rax` = `pad_be(d, k)`'s pointer (spilled at 0x38(%rsp)) at the public counter j, then 8 blocks `shr $k; and $1` (bits 2 and 1 through `%al` and `movzbl %al,%ecx`, bit 0 by `and $0x1,%ebx`), PLT32 `pow_step_ct`, two `call *%rbp` (`memcpy`, size 0x200). No jump of any kind from the load to the eighth call.

  **Clean**: no branch, cmov selector, setcc or memory index on a secret. The only codegen change is fixed-size copies of a result through a stack temporary at constant addresses. Cost: one more 512-octet copy per exponent bit in `rsasp1` and one per `select_n` and `cond_sub` call, against `pow_step_ct`'s two `mont_mul_n` (O(nl^2) limb products). No timing re-run (sanity measurement only, step 4a).

- **2026-12-08, KX-COST on phase-sc-kxcost (base 9e441af4), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** `p256_ecdh`, `p256_ecdsa_sign`, `rsa_pss_sha256_sign` and their helpers (`mgf1_exec`, `emsa_pss_encode_exec`, `modulus_bits`, `rfc6979_*`, `ecdsa_r_exec`, `ecdsa_s_exec`, `cat33/64/97`) return `(T, Ghost<nat>)`; new spec fns `c_p256_ecdh`, `c_p256_ecdsa_sign`, `c_ecdsa_init/attempt`, `c_rsa_sign*`, `c_emsa`, `c_mgf1`, `c_modulus_bits`. No executable statement changed beyond the tuple construction. **Units 1 -> 2**: the partition is size-driven: a scratch build of the base with 40 extra dead spec fns stays 1 unit and with 70 it splits to 2, and this change adds 46 mono items (432 -> 478), so it crosses the threshold; no single change causes it. cgu.0 holds aes, sha256, hkdf, hmac, siphash, rsa, ecdsa, bytes, mont, p256_group; cgu.1 holds p256, gcm, gcm_sel, bignum. Cross-unit calls are named relocations where they were `.text._RNv...` section symbols. Baseline: a scratch worktree at 9e441af4 built by the same gate (`ct-binary: ok`, 178 fns); both builds' per-function text compared with `.Lanon.N` masked.
  - **148 equal** to the base's text modulo `anon.N` renumbering (46 more constants shift later counters). Their readings carry.
  - **Changed by relocation naming only** (same opcodes and jcc/cmov/setcc multiset; the differing lines are `.text._RNv...` section-symbol relocations that became named symbols across the unit split, or `anon.N`): `aes::aes128_encrypt_block`, `aes::encrypt_rk`, `aes::expand_key` (+1 `mov`), `rsa::pow_step_ct` (calls to `select_n` and `mont_mul_n` now named; its structural rows still hold), `mont::mont_pow`, `bytes::copy_at`, `gcm::gcm_tag_exec`, `gcm::aes128_gcm_open`, `ecdsa::push_der_uint_cap`, `ecdsa::serialize_ecdsa_der_cap`, `<SpecPoint>::arrow_Affine_0` (panic call replaced by the `is_variant` ghost stub).
  - **Changed in inlining or polarity**, jcc/cmov/setcc multiset compared with the base; all conditions are public or declassified, secret flags are data flow only, with no branch, indexed operand or cmov selector on a secret:
    - `hkdf_expand`, `gcm::aes128_gcm_seal`, `gcm_sel::{aes128_gcm_open_sel, aes128_gcm_seal_sel, shift_sel}`, `gctr_write`, `pad_be`: `js`/`jns` and `jb`/`jbe` polarity or block-order swaps on public lengths and counters.
    - `mont::mont_mul` (8 `setb`, 0 jcc, +2 `mov`), `bignum::{mont_mul_n, select_n}` (+1-2 `mov`, identical jcc/cmov/setcc).
    - `p256::point_add_ct` (793 -> 351 lines): 0 jcc; the field-op code is now out of line in the new symbols below, leaving 1 `setns` and 1 `cmovns` on the secret-flag data path.
    - `p256::scalar_mult_ct`: 3 jumps (window counter `jae`, byte counter `je`, k-length bound `je`), `bt;setb;neg;dec` mask then `pand/por`; `jb` became `jae` on the same counter.
    - `p256::scalar_in_range`: 0 jcc, 3 `setb`, `setne`, `sete`: one result bit; `load_be64` is called 8 times where 4 were inlined.
    - `p256::p256_ecdh` (7 jcc as before): they test `scalar_in_range`'s declassified bit, peer length 0x41, peer tag 4, the on-curve bit of the public peer and the declassified infinity bit.
    - `rsa::rsasp1` (766 -> 443): setup (`pow2_mod`, `limbs_from_be_n`, `neg_inv64`, `limbs_to_be_n`) is out of line; the exponent loop is as before (8 PLT32 calls to `pow_step_ct`; `nojcc-between` and `straight pow_step_ct` pass).
    - `rsa::rsa_pss_sha256_sign`: jcc counts 78 `je`, 7 `jne`, 3 `jae`, 1 each `ja/jb/jbe`, 3 `cmovb`, 16 `cmovne`, 1 `cmovs`, on public lengths (modulus bits, EMSA/MGF1 lengths, allocation results); the tuple result moves through the caller's slot.
    - `ecdsa::p256_ecdsa_sign` (1125 -> 1062): the same jcc/cmov/setcc multiset as the base; two `scalar_in_range` calls.
  - **32 new symbols**: `mont::{select4, eq4, is_zero4, sub4, add_mod, sub_mod, limbs_from_be}` and `bignum::neg_inv64`, `p256::fe_to_be` (field-op helpers that were inlined: 0 jcc and 0 cmov, one `setb` borrow in `sub4`, `add_mod`, `sub_mod`); `bignum::{pow2_mod, limbs_from_be_n, limbs_to_be_n}` (jcc only on the public modulus length, limb counters, bounds and allocation results); `alloc`/`vstd` instantiations (`from_elem::<u8>`, `RawVecInner::try_allocate_in`, `RawVec<u8>::drop`, `Vec<u8>::drop`, `drop_glue`, `VecAdditionalExecFns::set`, `slice_subrange::<u8>`) with allocator-result and length conditions only (the 2026-11-03 class); `verus_builtin::{is_variant, get_variant_field, recommends}` and 10 spec/proof ghost stubs (8-line template). `p256::fe_from_be` is gone.
  **Clean.** The read is the instruction-class and relocation comparison against the base plus the jump-context listing of the secret-handling fns and whole reads of the new executable symbols, at tier B; it is not a whole-text re-read of every function.
- **2026-12-08, SIGN-COST on phase-sc-signcost (base e9a2f55a), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** `sha256_cat`, `compress`, `schedule`, `words_be` (crypto's SHA-256), `hmac_sha256_core` and `ecdsa`'s `der_start`, `push_der_uint_cap`, `ecdsa_der_len`, `serialize_ecdsa_der_cap` return their work as `Ghost<nat>` (`rfc6979_*`, `mgf1_exec` and `emsa_pss_encode_exec` carry it up); new exec `sha256::sha256_work` (the work-returning `sha256`, which is now `sha256_work(msg).0`) and 10 new dead spec/proof stubs (`c_compress`, `c_sha256`, `c_sha256_cat`, `c_hmac`, `c_rfc6979_next`, `c_der_len`, `c_der_serialize`, `c_mgf1_block`, `rsa_sign_max_msg`, `lemma_c_sha256_le`). No executable statement changed beyond the tuple construction. Units 2 -> 2. Baseline: a scratch worktree at e9a2f55a built by the same gate (`ct-binary: ok`, 209 fns); both builds' per-function text compared with `anon.N` and section-symbol relocations masked: **194 equal**, 15 changed, 11 new.
  - **Changed by call naming or return-slot moves only** (same opcodes, jcc/cmov/setcc multiset and flag producers; the differing lines are `.text._RNv...` section symbols that became named `sha256_cat`/`encrypt_rk` relocations, or a 32-octet result copied through a stack temporary): `aes::aes128_encrypt_block`, `aes::encrypt_rk` (one dead `mov %rbx,%rax` less), `gcm::gcm_tag_exec`, `hmac::hmac_sha256_core` (3 calls to `sha256_cat`), `ecdsa::p256_ecdsa_sign` (7 calls to `sha256_cat`; the `sha256_cat` result copied through a temporary), `hkdf::hkdf_expand` (one 32-octet temporary copy), `sha256::sha256` and `sha256::sha256_work` (3 `mov`s then `jmp sha256_cat`; the call became a tail call).
  - **Changed in inlining, register allocation or polarity**; jcc/cmov/setcc multisets compared, and the flag producer of every jump compared with stack offsets and registers masked. All conditions are public (lengths, loop counters, allocation results); no branch, cmov selector or indexed operand on a secret:
    - `sha256::compress` (295 -> 302 lines, same jcc/cmov): `schedule`'s fixed 64-word loop bounds and the round loop as before; the one-block `src[off..off+64]` index arithmetic is scheduled differently.
    - `sha256::sha256_cat` (171 -> 220, same jcc/cmov): `words_be` inlined as byte stores (`shr`; `mov %cl`; `mov %ah`; `mov %al`) where it was `bswap` + store; no jump.
    - `gcm::aes128_gcm_open`, `gcm::aes128_gcm_seal`: the calls to `gcm_tag_exec`, `tag_ne` and `gctr_write` are cross-unit calls now (named relocations, new `I crypto::gcm::{gcm_tag_exec,gctr_write,tag_ne}` and `I crypto::sha256::sha256_cat` lines, and `I crypto::aes::encrypt_rk` gone), `gctr_write` called with a different argument shape (the constant `$0x2` in `%ecx` and a three-word stack struct); the jump set and flag producers are the base's.
    - `gcm::gctr_write` (293 -> 289, `jae` 4 -> 3, `jb` 0 -> 2): the 0xf-octet tail copy and the block loop are lowered with 16-octet vector stores (`cmp $0x11,%rcx; jb`, `and $0xf`) where the base used 8-octet stores (`cmp $0x8,%rcx; jbe`, `and $0x7`); flag producers are the length and counter compares as before.
    - `gcm_sel::aes128_gcm_open_sel`, `gcm_sel::aes128_gcm_seal_sel` (342 -> 357, 598 -> 595; `jns`, `ja`, `je`, `jb` counts move by one or two): the nonce-length checks `cmp M,R; ja/jb` and the 16 `cmp $k; jne` index tests of the mask selects read their operand from the stack where the base had it in `(R)`; the 3 `cmovb` per byte select on `index < length` (public), and the added `test; je` are allocation results of `vec![0; n]`.
    - `rsa::rsa_pss_sha256_sign` (769 -> 945): `sha256` is `sha256_work`, so the message hash and `M'` hash are `call sha256_cat` where `sha256`'s inlined body was; the 8 `jne` (was 7) and 77 `je` (was 78) differ by one `test R,R` on an allocation result and the 0x1f `copy_at` bound of mHash/salt; the 16 `cmovne`, 3 `cmovb` and the `cmovs` are the base's on public lengths.
  - **New symbols**: `sha256::sha256_work` (the 5 instructions above) and 10 dead spec stubs (the 8-line template). No `U` line changes for dependents (`sha256_work` is `pub(crate)`).
  **Clean.** The read is the comparison against the base plus whole reads of `sha256_work` and the jump-context listing (flag producer of each jcc/cmov/setcc, stack offsets and registers masked) of every changed function that handles a secret; it is not a whole-text re-read of every function, tier B as in the KX-COST record. Timing: not re-run (sanity measurement only, step 4a).
- **2026-12-09, TLS-CF on phase-sc-tlscf (base 45e5f450), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** `hkdf.rs` gains a private proof lemma (`lemma_hkdf_extract_absent_salt`) and an `hkdf_extract` ensures; no exec text changed. All 220 function digests are equal to the base's (byte-identical normalised text); the only change is the LLVM hash suffix of the two imported `anon.430d02f1...{6,157}` constants (`I` lines), a name the import's defining unit derives from its module hash. No `U` line changed. **Clean.** The read is the digest comparison; there was no changed function to re-read. (The lemma is private so that, unlike a `pub` proof fn, it emits no dead stub symbol.)

- **2026-12-09, AEAD-COST on phase-sc-aeadcost (base 02ff7cf0), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** AES, GCM, GCM-sel, HMAC and HKDF state their work as `Ghost<nat>` (`sub_bytes_exec`, `expand_key`, `encrypt_rk`, `gctr_write`, `gcm_tag_exec`, `tag_ne`, `shift_sel`, `keep_sel`, `sel_block`, `aes128_gcm_seal_sel`, `aes128_gcm_open_sel` return or carry it); new exec twins `aes::aes128_encrypt_block_work`, `hkdf::hkdf_extract_work`, `hkdf::hkdf_expand_work` (`hkdf_expand` is now `hkdf_expand_work(..).0`); and the fix of docs/rca/2026-12-09-scalar-bit-branch.md: `p256::sel_pt` is `#[inline(never)]` and takes its mask from `bignum::ct_mask`, `scalar_mult_ct` and `point_add_ct` are `#[inline(never)]`, and ct-structure gains rules for them. Units 2 -> 2. Baseline: a scratch tree from `git archive 02ff7cf0` built by the same gate (`ct-binary: ok`, 220 fns). Compared per function with `anon.N`, `.Lanon.N` and `.text.*` section relocations masked: **189 equal**, 15 equal but for relocation targets and jump offsets (`Vec::set`, `SpecPoint::arrow_Affine_0`, `aes128_encrypt_block`, `limbs_from_be_n`, `limbs_to_be_n`, `mont_mul_n`, `pad_be`, `pow2_mod`, `copy_at`, `push_der_uint_cap`, `serialize_ecdsa_der_cap`, `shift_sel`, `hmac_sha256_core`, `rsa_pss_sha256_sign`, `rsasp1`), 15 changed, 3 new, 1 gone. The read used two listings, kept with this record's commit message: per function the counts (instructions / jcc / cmov / setcc / indexed non-`lea` operands) and every conditional with its flag producer (registers, stack offsets and immediates masked), base against new.
  - **Base finding (RCA 2026-12-09-scalar-bit-branch, fixed here).** The base's `p256::scalar_mult_ct` (109/4/0/1/2) has `bt %rax,%r12; setb %al; jae a0` at 0x188: a branch on a bit of the scalar byte `k[j]`, the `inf` part of the inlined `sel_pt` select. The same text is in KX-COST's build (4fcc0b55, rebuilt for this read), whose record above counts "3 jumps"; that count is wrong, the text has 4.
  - **Changed, same conditionals with the same flag producers** (stack layout, a call that became a tail call or the reverse, jump offsets): `aes::encrypt_rk` (17 jcc), `aes::expand_key` (round keys built on the stack, then copied to the result: 18 jcc, 1 cmov, as before), `aes::sub_bytes_exec` (57 -> 91, no conditional, no indexed operand: `sbox_ct` scheduled inline differently), `ecdsa::p256_ecdsa_sign` (1016/30/2/1/68 both), `gcm::aes128_gcm_open`, `gcm::aes128_gcm_seal` (5 and 2 jcc), `sha256::sha256` (`sha256_work` inlined, so a call and return instead of a tail jump to `sha256_cat`), `sha256::sha256_cat` (one `mov` less).
  - **Changed conditionals, every flag producer public:**
    - `gcm::gcm_tag_exec` (344/13/5/0/1 -> 269/5/5/0/1): the J0 block's 12 nonce bytes were copied with one bounds check per byte (`cmp $k,len; je panic`, 11 `je`); now one `cmp $0xc,len; jb` and a 12-octet copy, plus the `len == 0, 1, 2` checks. The 5 `cmov` (GF(2^128) multiply's bit select, `test $1; cmovne`) are the base's, data flow as in every earlier read.
    - `gcm::gctr_write` (262/25/4/0/12 -> 195/22/4/0/13): the same per-byte nonce bounds checks shortened as above; the block loop's counter compare moved to the loop head; the 0xf-octet tail copy uses 8-octet stores (`cmp $0x8; jbe`, `and $0x7`) where the base used 16-octet ones, the reverse of the SIGN-COST change. Flag producers: nonce length, the block counter, `min(16, len - off)`.
    - `gcm_sel::aes128_gcm_open_sel` (329/22/3/0/3 -> 314/21/3/0/2), `gcm_sel::aes128_gcm_seal_sel` (551/48/0/0/19 -> 592/46/0/0/18): slice bounds `lo + k` against `w.len()` and `n - k` underflow, `n`'s sign at `shift_sel`, the allocation results, the output loop's `i` against `lo + k` (public) and the 16 tag pushes' capacity checks; `tag_ne`'s verdict `test %al; je`, once per open, as before. `keep_sel`'s 3 `cmovb` on `index < length` are the base's.
    - `p256::scalar_mult_ct` (109/4/0/1/2 -> 414/2/0/0/2): the bit loop is unrolled 8 times, each bit `point_add_ct` twice and `sel_pt` once (8 calls, each mask from `ct_mask` inside `sel_pt`); the 2 jumps are the byte counter (`cmp $0x20; jne`) and the k-length bound. No `bt`, no setcc: the scalar bit reaches `sel_pt` as an argument only. ct-structure's `nojcc-between scalar_mult_ct sel_pt` pins that block.
    - `p256::point_add_ct` (350/0/1/1/0 -> 264/0/0/1/0): its two infinity selects are calls to `sel_pt` (`calls point_add_ct sel_pt 2 eq`); the base's `cmovns` on the infinity flag is gone; the one `setns` computes the result's `inf` word (data flow).
    - `hkdf::hkdf_expand` (254 -> 1): `jmp *hkdf_expand_work@GOTPCREL`.
  - **New**: `hkdf::hkdf_expand_work` (254/22/10/0/20) equals the base's `hkdf_expand` but for two `anon.N` numbers; `aes::aes128_encrypt_block_work` (23 instructions) equals the base's `aes128_encrypt_block` but for `expand_key`'s call becoming a section relocation; `p256::sel_pt` (46/0/0/0/0) read whole: `call ct_mask`, then `and/not/or` for `inf` and `pand/por` over x and y with the mask and its complement (`straight sel_pt`). `hkdf::hkdf_extract_work` has no listing of its own: LLVM merged it with `hkdf_extract` (identical code once the ghost is erased), so it is a second symbol at `hkdf_extract`'s address, and `hkdf_extract` is equal to the base's.
  - **Gone**: `sha256::sha256_work` (inlined into `sha256`; `pub(crate)`, no `U` line).
  - **`U` and `I` lines**: quic now calls `aes128_encrypt_block_work` (hp.rs), quictls `hkdf_extract_work` (keys.rs) and tls `hkdf_expand_work` (hkdf_label.rs); each removed `U` line's call is gone from that dependent's source (they call the twin). `I crypto::aes::encrypt_rk` is new (the GCM units call it across the two units); `I` lines for `gcm_tag_exec`, `gctr_write`, `tag_ne` and `sha256_cat` went (same unit now); the two imported `anon` constants changed their module hash.
  **Clean**: no conditional jump, cmov selector, setcc or memory index on a secret outside `tag_ne`'s verdict, and the base's branch on the scalar bit is gone. The read is the comparison against the base, the conditional listings of every changed function and whole reads of the three new ones; tier B as in the KX-COST and SIGN-COST records. Timing: not re-run (sanity measurement only, step 4a).
  Re-confirmed after merging phase-sc 38e02b07 (at 44e24fd0, whose crypto sources are those read): the per-function counts, the 7 functions whose conditional listing changed and the `U`/`I` diff are as above, against the base build (220 fns, digests equal to the tracked file); 222 fns.


- **2026-12-09, CT-SHAPE.** `scripts/ct-binary.sh --update` now also writes `tools/ct-binary-shape.txt` from the build: per function `F <symbol> insns=N jcc=J` and one `<flag producer> | <jcc>` line per conditional jump (jump targets not printed). Check mode fails unless that file equals the build's, and fails unless every line that differs from the shape file at the previous digests commit appears here as a whole line, so the counts of a record are the build's, not typed. `--update` prints the lines to record. The first shape file has no earlier one to compare with (skipped once). Shape of the P-256 ladder, as generated at this commit (the scalar-bit branch of `docs/rca/2026-12-09-scalar-bit-branch.md` would show as a third jcc, `bt` flag producer, in `scalar_mult_ct`):

```text
F crypto::p256::scalar_mult_ct insns=414 jcc=2
cmp %rcx,0x140(%rsp) | je
cmp $0x20,%rcx | jne
F crypto::p256::sel_pt insns=46 jcc=0
F crypto::p256::point_add_ct insns=264 jcc=0
```

## Timing tests (Phase 7a)

`crates/crypto/tests/dudect.rs`, dudect-style, std only. Every target test is `#[ignore]`d: the tests run by hand and are not in `verify.sh`. crypto has no `libc` dev-dependency, so `taskset` does the pinning, and every result line prints the allowed CPUs and the load average. Pick a P-core (CPUs 0-3 on this machine):

```sh
cargo test --release -p crypto --test dudect --no-run
taskset -c 2 cargo test --release -p crypto --test dudect -- --ignored --nocapture --test-threads 1
scripts/ct-binary.sh && cmp target/release/deps/libcrypto-*.rlib target/ct-binary/release/libcrypto.rlib   # timed code = gated code
```

Each run fails unless `/proc/self/status`'s `Cpus_allowed_list` is a single CPU. The `cmp` needs exactly one `libcrypto-*.rlib` in `target/release/deps`; if there are several, compare the one the test binary linked.

**When to run.** Never required: these tests are unverified sanity evidence, carry no guarantee, and no gate or update step depends on them. Useful by hand, on a quiet machine, after a gate digest update that touches a timed symbol or its callees, or on a new CPU or toolchain the server ships on; record each run here.

**Harness.**

- There are two classes, fixed and random. A fixed-seed xorshift draws the class for each call, so the classes interleave, and it also draws the random inputs. Inputs are built in batches of 100 outside the timed region; for the fixed class, the batch slot gets a copy of the fixed input. One warm-up batch is discarded.
- Each call is timed with `lfence; rdtsc` on both sides (with `Instant` off x86-64). TSC ticks are invariant ticks, not core cycles.
- Every measurement above the pooled 95th percentile is dropped. Welch's t is computed on the rest, with Welford's means and variances. The harness measures until at least `n` measurements survive the crop.
- Verdict: a target fails at |t| > 10, and a NaN fails too. The test is first-order with one crop: dudect proper also tests several crop percentiles and a second-order (variance) statistic, and this harness does neither.
- The control runs first, in the same process and harness, before every target. It is `leaky_eq`, an early-exit 16-byte compare (`black_box` per byte), fixed = equal input, random = random input, at 10^6 measurements. It must give |t| > 10, or the target's verdict does not count.
- `10 SE` is ten standard errors of the mean difference. A true difference of 10 SE is flagged with about even odds; about 12 SE is needed for 95% detection.
- What a pass bounds: the fixed-versus-random class mean for one fixed secret, not leak size. A leak that averages equally over typical secrets is not detected at any n. For example, a cost linear in Hamming weight: the fixed P-256 d has popcount 128, exactly the expected value, and the fixed RSA d is within 1σ of the random keys' mean.

**Targets.** One secret varies, and everything else is fixed.

| Target | Secret varied (fixed vs random) | n kept |
|---|---|---|
| `aes128_encrypt_block` | key; block fixed | 10^6 |
| GHASH, through `aes128_gcm_seal` (`gf128_mul_exec` is private) | key, so H = E_K(0); 16 KiB AAD, no plaintext, so 1025 multiplies by H, plus key expansion and two AES blocks | 10^6 |
| tag compare, through `aes128_gcm_open` | key fixed; both classes are wrong tags: the fixed one is wrong in byte 15, the random one in a random byte by a random nonzero xor | 10^6 |
| `p256_ecdsa_sign` | d (fixed: RFC 6979 A.2.5's key; random: 32 random bytes, out of [1, n-1] with probability about 2^-32); msg fixed | 10^6 |
| `p256_ecdh` | d, as above; peer a fixed valid point | 10^6 |
| `rsa_pss_sha256_sign`, 2048 bits | d over 65 valid key pairs with RFC 9500's n: d = e^-1 mod lcm(p-1, q-1), fixed e = 65537, random one of 64 precomputed keys with a random odd e < 2^33 (not a fresh d per call). Each key is checked by signing and verifying with RustCrypto. d is zero-padded to 256 octets, as the loader must do: `pad_be`'s cost depends on d's encoded length, which is public under D7. msg and salt fixed | 10^4, a choice: a signature takes about 6 ms, so 10^6 would take about 100 min (P-256 ran 10^6 at a similar cost; at 10^6 RSA's floor would be about 2.3 µs) |

**Power.** The control's gap is about 6 ticks, on a 60-tick call. On a target the noise grows with the call's length, so a pass says only that the class means differ by less than about that run's 10 SE (see Harness for the odds). To check the tag compare at its own scale, `gcm_open_tag_compare` adds a probe with no verdict: the same calls followed by `leaky_eq` on the tag. Its gap is about 3 ticks, against a 10 SE of about 35. It gave |t| 1.01, so **this test cannot see a 16-byte early-exit compare inside `aes128_gcm_open`**. The tag compare's evidence for constant time is the MIR proof plus the object read; the timing test bounds only larger leaks. **No leak was planted at the P-256 or RSA scale**: their floors (2.4-3.1 µs, 23 µs) come from the SE alone. The RSA test is not shown to detect `ct_mask`'s historical failure, and structurally is unlikely to: the branch chooses between equal-cost copies. The gate's `ct_mask` and call-site checks, shown to fail when `#[inline(never)]` is removed, are the check for it. Its signal would be a difference in mispredict counts, of order 10^2-10^3 cycles against a 23 µs floor.

**Not covered:**

- other CPUs and microarchitectures, including this CPU's E-cores (4-7);
- data-dependent frequency (Hertzbleed-style). With an invariant TSC, scaling that does not depend on the data shows only as noise, and per-call interleaving smears DVFS effects across both classes;
- SMT: this CPU has 1 thread per core, so it is untestable here;
- cache attacks beyond the dudect signal: one process, warm caches, no co-resident attacker;
- leaks below each run's 10 SE, and leaks that average equally over typical secrets (no atypical, e.g. low-weight, fixed secret was run);
- leaks confined to the cropped top 5%, or to the variance alone (one crop, first-order test only);
- the timing of SHA-256, HMAC, HKDF and `p256_public_key`;
- every non-crypto secret path (TRUSTED's CT check scope row).

### Timing records

- **2026-11-03, tree 00e78ad plus the test file (crates/crypto source as at ccd5a8f, gate digests unchanged), rustc 1.98.1, Intel Core Ultra 7 258V (Lunar Lake; P-cores 0-3, no SMT).** The timed `libcrypto` rlib is byte-identical to the gate's (`cmp`, checked after the run by the Task 2 review and again on 2026-11-03 before fix round 1); the timed regions call all six targets out of line (the review's disassembly of the test binary). The runs went in parallel on P-cores 1, 2 and 3, one `taskset -c` process each, with the documented command filtered by test name. Load is the 1-minute average at start and end. It includes these three runs, so about 3 when all three were going. The TSC runs at about 3.3 GHz (ticks over wall time). **All pass.**

  | Target | n measured / kept | \|t\| | Mean fixed / random (ticks) | 10 SE (ticks) | Wall | CPU | Load |
  |---|---|---|---|---|---|---|---|
  | control, before each target | 1052700 / 1009938-1041064 | 280.72-329.85 | 63.1-70.3 / 57.4-63.1 | 0.2 | 0.1 s | 1, 2, 3 | 1.36-3.36 |
  | `aes128_encrypt_block` | 1052700 / 1001478 | 0.89 | 39411.3 / 39409.6 | 19.6 | 12.7 s | 1 | 1.36 -> 1.72 |
  | GHASH via `aes128_gcm_seal` | 1052700 / 1000112 | 0.27 | 610087.3 / 610095.0 | 280.3 | 195.2 s | 1 | 2.57 -> 3.36 |
  | tag compare via `aes128_gcm_open` | 1052700 / 1000879 | 0.77 | 71822.7 / 71820.2 | 33.4 | 23.1 s | 1 | 1.72 -> 2.30 |
  | (probe: + planted early exit) | 1052700 / 1000450 | 1.01 | 71921.4 / 71917.8 | 35.5 | 23.1 s | 1 | 2.30 -> 2.57 |
  | `p256_ecdsa_sign` | 1052700 / 1000066 | 0.84 | 17001636.2 / 17000967.1 | 7980.0 | 5450.5 s | 2 | 1.39 -> 1.21 |
  | `p256_ecdh` | 1052700 / 1000066 | 0.43 | 16597248.1 / 16597682.6 | 10173.3 | 5322.7 s | 3 | 1.36 -> 2.34 |
  | `rsa_pss_sha256_sign` 2048 | 10600 / 10071 | 1.83 | 20404680.7 / 20390815.2 | 75566.3 | 66.3 s | 1 | 3.36 -> 3.54 |

  10 SE as a fraction of the call: AES 0.05%, GHASH 0.05%, tag compare 0.05%, ECDSA 0.05%, ECDH 0.06%, RSA 0.37%. In absolute terms that is about 6 ns, 85 ns, 10 ns, 2.4 µs, 3.1 µs and 23 µs. The P-256 calls take about 5 ms each here, as long as an RSA signature. They ran at the brief's 10^6 anyway: about 90 min each.

- **2026-11-16, phase 9b4 Task 7a (b567684), rustc 1.98.1, Intel Core Ultra 7 258V.**

  - Why it ran: every timed target's digest changed in the 1-unit re-pin (Gate records, 2026-11-16), so update protocol
    step 4a applies.
  - The timed `libcrypto` rlib is byte-identical to the gate's (`cmp`).
  - Setup: three `taskset -c` processes on P-cores 1, 2 and 3. Core 1 ran AES, GHASH, the tag compare and RSA in
    sequence; cores 2 and 3 ran ECDSA and ECDH.
  - Other jobs ran at the same time (Verus in other worktrees, this task's ct-check and gate-demos), so the 1-minute
    load was 5.8-15.1. The 10 SE floors are therefore wider than on 2026-11-03: RSA's is about 12x wider, the others
    3-9x.
  - The noise is symmetric: the classes interleave per call. It widens the floor and adds no bias.
  - **All pass.**

  | Target | n measured / kept | \|t\| | Mean fixed / random (ticks) | 10 SE (ticks) | Wall | CPU | Load |
  |---|---|---|---|---|---|---|---|
  | control, before each target | 1052700 / 1007286-1031840 | 276.41-315.58 | 70.2-87.6 / 64.1-79.3 | 0.2 | 0.1 s | 1, 2, 3 | 5.79-13.85 |
  | `aes128_encrypt_block` | 1052700 / 1001609 | 1.00 | 41583.9 / 41582.5 | 14.0 | 13.5 s | 1 | 5.79 -> 6.33 |
  | GHASH via `aes128_gcm_seal` | 1052700 / 1000076 | 1.21 | 784083.8 / 784367.3 | 2334.1 | 262.7 s | 1 | 6.33 -> 13.44 |
  | tag compare via `aes128_gcm_open` | 1052700 / 1000416 | 0.10 | 102590.5 / 102587.8 | 283.3 | 38.3 s | 1 | 13.44 -> 15.06 |
  | (probe: + planted early exit) | 1052700 / 1000479 | 1.50 | 94745.4 / 94785.2 | 264.5 | 33.3 s | 1 | 15.06 -> 13.85 |
  | `p256_ecdsa_sign` | 1052700 / 1000067 | 0.01 | 20544515.5 / 20544596.4 | 72100.7 | 6780.3 s | 2 | 5.79 -> 6.07 |
  | `p256_ecdh` | 1052700 / 1000066 | 0.88 | 20492531.0 / 20499014.1 | 73440.3 | 6807.8 s | 3 | 5.79 -> 8.26 |
  | `rsa_pss_sha256_sign` 2048 | 10600 / 10071 | 0.59 | 29066795.5 / 29014675.0 | 882506.5 | 96.6 s | 1 | 13.85 -> 10.59 |

  10 SE at about 3.3 GHz is about 4 ns (AES), 0.7 µs (GHASH), 86 ns (tag compare), 22 µs (ECDSA), 22 µs (ECDH) and
  270 µs (RSA). A quiet-machine rerun would restore the 2026-11-03 floors.

- **2026-11-17, phase 9b4 Task 7a fix round 1 (the tree of this commit), rustc 1.98.1, Intel Core Ultra 7 258V.**

  - Why it ran: the signer's digest changed in the RSA exponent rule r2 re-pin (Gate records, 2026-11-17), so update
    protocol step 4a applies. No other timed target's digest moved, so only RSA ran.
  - The timed `libcrypto` rlib is byte-identical to the gate's (`cmp` of `target/release/deps/libcrypto-*.rlib`, the
    only one, against `target/ct-binary/release/libcrypto.rlib`).
  - Setup: `taskset -c 1`, `--exact rsa_pss_sha256_sign_d`. Other jobs from other worktrees were running; none of this
    task's.
  - **Pass.**

  | Target | n measured / kept | \|t\| | Mean fixed / random (ticks) | 10 SE (ticks) | Wall | CPU | Load |
  |---|---|---|---|---|---|---|---|
  | control, before the target | 1052700 / 1016501 | 291.79 | 68.8 / 62.5 | 0.2 | 0.1 s | 1 | 8.12 |
  | `rsa_pss_sha256_sign` 2048 | 10600 / 10071 | 0.18 | 21808121.3 / 21805536.8 | 146064.7 | 73.1 s | 1 | 8.12 -> 10.37 |

  10 SE is about 44 µs at about 3.3 GHz: 6x tighter than the 2026-11-16 run and about 2x the 2026-11-03 floor.

## RSA object read (Phase 5e, source ccd5a8f)

The object code of `crates/crypto` at ccd5a8f, rustc 1.98.1 / x86-64-unknown-linux-gnu, as a plain workspace build ships it. **Result: no secret-dependent branch or index in anything read, and `ct_mask` stays a real call. Without it, the branches on the exponent bit and the final subtraction return.**

This is evidence about this source and build only. Any edit to `crates/crypto`, the toolchain or the profile can move inlining, and `verify.sh` re-checks none of it. It is not a dudect result: no timing was measured. Registers feeding jumps were traced by loop shape and flag producer, not by whole-function dataflow.

### Recipe

```sh
git checkout ccd5a8f   # or any commit with the same crates/crypto non-test source, toolchain and profile
T=<fresh absolute dir>; A=<empty dir>
cargo build --release --target-dir "$T"
cd "$A" && ar x "$T/release/libcrypto.rlib"
ar t "$T/release/libcrypto.rlib" | grep -c 'rcgu\.o$'   # 2
for m in $(ar t "$T/release/libcrypto.rlib" | grep 'rcgu\.o$'); do
    objdump -dr --no-show-raw-insn -C "$m"
done | grep -v 'file format' | sed -E 's/\.llvm\.[0-9]+//g' | md5sum
# a247bd0fc9216f57f9ba2fe5fc376e88
```

Then the same read on `cargo rustc --release -p crypto --lib -- --emit=obj` (1 unit, different inlining, so a second data point and not the shipped code). A checkout at another path, and a second fresh build, gave 2 units and the same opcodes.

### Exponent bit, shipped rlib

`mod_pow_ct`, `pow_step_ct` and `select_n` are inlined into `rsa_pss_sha256_sign`. The byte is loaded at a public index, then only shifted into `ct_mask`, at 8 sites, each a relocation. Nothing tests it.

```
9dc: mov 0x8(%rsp),%rdi ; 9e1: shr $0x7,%edi ; 9e4: call 9e9 <c::rsa::rsa_pss_sha256_sign+0x9e9> ; 9e5: PLT32 c::bignum::ct_mask-0x4
b43: shr $0x6,%edi ; b46: and $0x1,%edi ; b49: call b4e <c::rsa::rsa_pss_sha256_sign+0xb4e> ; b4a: PLT32 c::bignum::ct_mask-0x4
cb3: shr $0x5,%edi ; cb6: and $0x1,%edi ; cb9: call cbe <c::rsa::rsa_pss_sha256_sign+0xcbe> ; cba: PLT32 c::bignum::ct_mask-0x4
e23: shr $0x4,%edi ; e26: and $0x1,%edi ; e29: call e2e <c::rsa::rsa_pss_sha256_sign+0xe2e> ; e2a: PLT32 c::bignum::ct_mask-0x4
f93: shr $0x3,%edi ; f96: and $0x1,%edi ; f99: call f9e <c::rsa::rsa_pss_sha256_sign+0xf9e> ; f9a: PLT32 c::bignum::ct_mask-0x4
1106: and $0x1,%al ; 1108: movzbl %al,%edi ; 110b: call 1110 <c::rsa::rsa_pss_sha256_sign+0x1110> ; 110c: PLT32 c::bignum::ct_mask-0x4
1275: and $0x1,%al ; 1277: movzbl %al,%edi ; 127a: call 127f <c::rsa::rsa_pss_sha256_sign+0x127f> ; 127b: PLT32 c::bignum::ct_mask-0x4
13de: mov 0x8(%rsp),%rdi ; 13e3: and $0x1,%edi ; 13e6: call 13eb <c::rsa::rsa_pss_sha256_sign+0x13eb> ; 13e7: PLT32 c::bignum::ct_mask-0x4
```

`ct_mask` itself:

```
<c::bignum::ct_mask>:
 0: mov %rdi,%rax
 3: neg %rax
 6: ret
```

### Final subtraction, shipped rlib

In `cond_sub` the borrow reaches `ct_mask` with no jump, and the copy is `pand/por` and `and/or`:

```
 a2: xor %edi,%edi
 a4: cmp %r13,(%r14,%rbx,8)
 a8: sbb %rdi,%rdi
 ab: inc %rdi
 ae: xor $0x1,%rdi
 b2: call b7 <c::bignum::cond_sub+0xb7>
 b3: PLT32 c::bignum::ct_mask-0x4
 b7: mov %rax,%r12
```

### Jump classes, shipped rlib

| Function | Jumps | Classes |
|---|---|---|
| `rsa_pss_sha256_sign` | 90, 20 cmov | `nl` and 0x40 bounds, exponent loop counter on `k`, `d`-length bound, allocation failure, capacity, length-driven MGF1 and PS loops, drop paths. 18 cmovs are `modulus_bits` over public `n`, 2 are `nl` loop bounds |
| `cond_sub` | 8 | `nl` and the 0x40 bound |
| `select_n` | 5 | `nl` and the 0x40 bound; 1 `ct_mask` relocation |
| `mont_mul_n` | 11 | Counters and bounds. Carries go through `setb`, never a jump |
| `pow2_mod` | 10 | Counters on `nl` and bits |
| `pad_be` | 9 | Lengths, capacity, allocation. No byte of `d` decides anything |
| `limbs_from_be_n` | 11 | Bounds and lengths |
| `limbs_to_be_n` | 25 | Bounds, lengths, allocation |

The one variable shift in the signer (`shl %cl,%dl` at 0x600) takes `%cl` from the public bit length. The signer was read whole to its 750th line and from the loop exit on; between those, every jump with its flag producer.

In the 1-unit `--emit=obj` the verdict is the same: 127 signer jumps of the same classes, the bit from `bt %rax,%rcx; setb` with the loop index in `%rax`, and `cond_sub` as `cmp %r13,(%r14,%rbx,8); sbb %rdi,%rdi; inc %rdi; xor $0x1,%rdi; call ct_mask`. `test $0x80,%al` in the signer and `inc %rax; je` in `cond_sub` appear 0 times in both builds.

### Non-RSA symbols re-read

An opcode comparison with a rebuilt 8519022 (5 units) over the 30 functions gives 23 the same (their text also matches once addresses and relocations are stripped, so the body's reading carries), and these 7 different. `scalar_in_range` is a new symbol.

| Symbol | Instructions, 8519022 -> now | Jumps now | Verdict |
|---|---|---|---|
| `p256_ecdsa_sign` | 1408 -> 1259 | 29 (was 31) | Clean. `test %al; je` after each `scalar_in_range` call (`#1`, `#2`); `or`s of r and s, `je` (`#3`, `#4`); the rest HMAC pad counters and 32-byte copy bounds |
| `p256_public_key` | 366 -> 287 | 1 (was 2) | Clean. `call scalar_in_range; test %al,%al; je` |
| `p256_ecdh` | 435 -> 355 | 11 (was 12) | Clean. One branch on the range bit; peer length and tag; coordinate range and on-curve limb compares on public peer data; q.inf |
| `aes128_gcm_seal` | 96 -> 94 | 4 | Clean. Length overflow, allocation, capacity |
| `hkdf_expand` | 257 -> 202 | 12 | Clean. Length and block counter; cmovs are min(32, rest) |
| `sha256` | 6 -> 11 | 0 | Clean. Thin wrapper |
| `sha256_cat` | 172 -> 171 | 9 | Clean. Lengths only |
| `scalar_in_range` | new | 0 | Clean, closes F1: `setne %cl; test %rdx,%rdx; sete %al; and %cl,%al` |

### Control

`select_n` and `cond_sub` with inline `0u64.wrapping_sub` in place of `ct_mask`, in a scratch copy. The branches return in both builds, so the read can tell the two apart. The signer goes from 90 jumps (127 in `--emit=obj`) to 142, and `cond_sub` from 8 to 12. The edit also moves the workspace rlib from 2 units to 1, which is why a read is bound to its source.

Workspace rlib:

```
 12e2: movzbl 0x58(%rsp),%eax
 12e7: mov 0x18(%rsp),%ecx
 12eb: shl %cl,%al
 12ed: test $0x80,%al
 12ef: je 1300 <c::rsa::rsa_pss_sha256_sign+0x1300>
 a6: cmp %r13,%rbp
 a9: sbb %r12,%r12
 ac: mov %r12,%rax
 af: inc %rax
 b2: je e5 <c::bignum::cond_sub+0xe5>
```

`--emit=obj`:

```
 12e2: movzbl 0x58(%rsp),%eax
 12e7: mov 0x18(%rsp),%ecx
 12eb: shl %cl,%al
 12ed: test $0x80,%al
 12ef: je 1300 <c::rsa::rsa_pss_sha256_sign+0x1300>
 b8: cmp %r13,%rbp
 bb: sbb %r12,%r12
 be: mov %r12,%rax
 c1: inc %rax
 c4: je f7 <c::bignum::cond_sub+0xf7>
```

---

## Audit of 8519022

Date: 2026-11-02. Toolchain: rustc 1.98.1 / LLVM 22.1.8, x86-64-unknown-linux-gnu, no `target-cpu`, no `.cargo/config`.

## Result

In the MIR-checked crypto code (AES, GHASH/GCM, P-256, ECDSA, SHA-256, HMAC, HKDF), the only branches on secret-derived data are at the `ct-declassify:` sites. At the four range-check sites (F1) the binary branches on two sub-predicates separately, which is finer than the declassified bit. No secret-indexed memory access or division was found. This covers the 30 functions at the coverage tiers below, not more. The mask-to-branch miscompilation found in the new RSA code did not occur in any of them.

| Severity | Count |
|---|---|
| Critical / High / Medium | 0 |
| Low | 1 (F2, RSA shim) |
| Info | 1 (F1, range check) |
| Not classified, known gap | 1 (G1, RSA shim and crypto-bigint) |

## Which object was audited

The object from the suggested `cargo rustc --release -p crypto --lib -- --emit=obj` is not the shipped code. It produced 1 CGU. A plain `cargo build --release` produces 5 CGUs with different inlining (`point_add_ct` 784 vs 313 instructions, `add_mod`/`sub_mod` outlined, `ecdh` 352 vs 398, `rsa_pss_sha256_sign` 2469 vs 31).

- **Primary evidence:** the 5 `.rcgu.o` members of `libcrypto-*.rlib` from a plain workspace `cargo build --release`. All addresses below are from these.
- **Secondary:** the 1-CGU object was also read. Same verdicts. Functions whose text matched after normalising addresses carry that reading over.
- **Profile:** `[profile.release]` sets only `overflow-checks`; `crypto` sets it false. No `lto`, `codegen-units` or `opt-level` override, so opt-level 3 and no cross-crate LTO.
- **Real binary:** `crates/server`'s binary (since 3e) is the only one besides `tools/ct-driver`'s. With LTO off, it links these objects unchanged, unless its profile changes.
- **Cross-crate inlining:** `nm` on the `tls` and `quic` rlibs shows no locally defined `crypto::` symbol. `tls` calls `p256_ecdsa_sign`, `serialize_ecdsa_der`, `hkdf_expand`, `hkdf_extract`, `hmac_sha256`, `p256_ecdh`, `p256_public_key`, `rsa_pss_sha256_sign`, `sha256` as external symbols.
- **GCM callers:** since 3e, `quic` references `crypto::aes::aes128_encrypt_block`, `crypto::gcm::aes128_gcm_open` and `crypto::gcm::aes128_gcm_seal` in its release objects (the `U quic` lines of the digests file); `tls` references none. Priority 1 is reachable from `crates/server`'s binary, which the gate does not check.

## Coverage: 30 first-party non-RSA functions

| Tier | Meaning | n | Functions |
|---|---|---|---|
| A | Every instruction read, on the shipped text or a text differing by at most 1 instruction | 10 | `add_mod`, `sub_mod`, `limbs_from_be`, `load_be64`, `mont_pow`, `scalar_mult_ct`, `gctr_append`, `aes128_gcm_open`, `expand_key`, `encrypt_rk` |
| B | Every conditional jump and its flag producer read on shipped text, plus all cmovs and indexed operands | 10 | `ghash_padded`, `gcm_tag_exec`, `aes128_gcm_seal`, `hkdf_expand`, `compress`, `sha256_cat`, `hmac_sha256_core`, `p256_ecdsa_sign`, `p256_ecdh`, `p256_public_key` |
| C | Script: 0 conditional jumps, 0 indirect jumps, 0 non-`lea` indexed memory operands, 0 div or bit scans. Read in part | 8 | `sbox_ct`, `sub_bytes_exec`, `mont_mul`, `point_add_ct`, `aes128_encrypt_block`, `hkdf_extract`, `hmac_sha256`, `sha256` |
| D | Looser: source and counts only, data is a public signature | 2 | `serialize_ecdsa_der`, `push_der_uint` |

So 20 by reading (10 whole, 10 by every branch), 8 by script plus partial reading, 2 loosely. RSA code is separate (G1).

Limits of tier B: registers feeding counter-style jumps were traced over a few lines and by loop shape, not whole-function dataflow. Indexed operands were judged by loop shape (`add`/`inc` then `cmp` against a constant or length), not by complete register tracing. `ghash_padded` and `gcm_tag_exec` were also read whole on the 1-CGU build.

The script: no `div`/`idiv`, `bsf`/`bsr`, `tzcnt`/`lzcnt`, `popcnt`, `rep` or `jmp *` in any of the 30. Variable shifts by `%cl` appear only in GHASH, where `%cl` is the public round counter (0x7f down to 0).

## Function table

Secret labels are from `ct::secret`. Jump classes: **len** public length or bound check, **ctr** loop counter, **decl** declassified value.

### 1. GCM / GHASH

| Function | Secret | Verdict | Evidence (shipped asm) |
|---|---|---|---|
| `ghash_padded` (holds inlined `gf128_mul_exec`, 2 sites) | y, H, data | Clean. 27 jumps, all ctr or len; 13 cmov | Bit loops at 0x280-0x2d8 and 0x550-0x5aa: `test $0x40,%cl; cmovne; and %r15,%r8; and %r12,%r9; or %r8,%r9; cmove %rbx,%r8; cmove %rbx,%rdx; xor; test $0x1,%al; cmovne %r11,%rdx; add $-1,%rcx; jb 280`. The H and data bits select through cmov. The only loop jump is on `%rcx`. Others: `cmp 0x8(%rsp),<off>; jae` bounds, on data length |
| `gcm_tag_exec` (third inlined GF multiply, length block) | rk, c | Clean. 13 jumps: 1 ctr, 12 nonce bounds | 0x1f0-0x24b same shape, `jb 1f0`. `cmp $0x1..0xb,%rcx; je` on nonce length |
| `gctr_append` | rk, x, out | Clean. 17 jumps | Nonce bounds; `cmp %r15,%r12; jae` length; `cmp %r13,%r14; je` min(16, rest); `cmp (%rbx),%r12; jne` Vec capacity, a function of output length |
| `aes128_gcm_open` tag compare | key, tag | Clean | 0x7b `pcmpeqb 0x20(%rsp),%xmm0; pmovmskb; xor $0xffff,%eax; je a8`. LLVM vectorised the loop: all 16 bytes compared, one branch on accept/reject. `ct-declassify: aes128_gcm_open#1` holds |
| `aes128_gcm_seal` | key, pt | Clean. 4 jumps | Length overflow, allocation failure, capacity. All on output length |

### 2. AES

| Function | Secret | Verdict | Evidence |
|---|---|---|---|
| `sbox_ct` | x | Clean, no table in the binary. 0 jumps; 7 cmov | 775 instructions of `sar $7`, `and $0x1b`, `and`, `xor`. All 57 indexed operands are `lea` doubling (`(%rbx,%rbx,1)`, `0x0(,%rdi,8)`). 7 `cmovns` after `test %r8b,%r8b`. 0 `rip` loads. Read in part (tier C) |
| `sub_bytes_exec` | s | Clean | 16 `movzbl; call sbox_ct; mov` at fixed offsets |
| `encrypt_rk` | rk, block | Clean. 17 jumps: 16 block-length bounds, 1 ctr | Round loop `add $0x10,%r13; cmp $0xa0,%r13; jne`. MixColumns uses SSE `pcmpgtb/pand/pxor`. One indexed load `(%r14,%r13,1)`, round-key offset |
| `expand_key` | key | Clean. 18 jumps: 16 key-length bounds, 2 ctr | `test $0x3,%al; jne 160` and `test $0x3,%r12b; cmovne` on word index. `cmp $0x2d,%r12; je` |
| `aes128_encrypt_block` | key, block | Clean | 2 calls, 0 jumps |

### 3. P-256 and ECDSA

| Function | Secret | Verdict | Evidence |
|---|---|---|---|
| `mont_mul` (final subtraction, source mont.rs:481-486) | a, b | Clean. 0 jumps, 0 cmov | Mask kept: 0x434 `cmp %r14,%r11; mov $1,%r11d; sbb $0,%r11; lea -1(%r11),%r14; neg %r11; and; and; or`. Whole-function count by script, tail read |
| `add_mod` / `sub_mod` (hold `select4`) | a, b | Clean. 0 jumps | `sbb $0,%rsi; lea -1(%rsi),%rdi; neg %rsi; and; and; or` at 0xa1; `sbb %rbx,%r10; lea -1(%r10),%rcx; neg %r10; and; and; or` at 0x6f |
| `scalar_mult_ct` | k, pt | Clean. 3 jumps: ctr, ctr, k-length bound | 0xa2 `bt %r14,%r12; setb %al; mov %rax,%rcx; neg %rcx; dec %rax` then `pand/por` on x, y and `and/or` on inf. Unlike the RSA case, masks not unswitched: `0x163 add $0xff,%r14b; jb 80`, `0x175 cmp $0x20,%rcx; jne 60`, `0x60 cmp (%rsp),%rcx; je` |
| `point_add_ct` (holds `sel_pt`, `eq4`, `is_zero4`) | a, b | Clean. 0 jumps; 1 cmov | 0x90 `sete %bl`; 0x4b0 `or 0x50(%rsp),%rsi; cmove %rax,%rdx`. Calls `add_mod`, `sub_mod`, `mont_mul`, `mont_pow`. Script plus partial reading |
| `mont_pow` (field and scalar inversion) | x | Clean. 9 jumps, all on the public exponent | `movzbl (%rax,%r12,1),%r13d` loads e; `test $0x40,%r13b; je`. Square-and-multiply does branch per bit, on e only. `e` is `ct::public`; the callers pass constants `P256_P_MINUS_2` (p256.rs:480) and `P256_N_MINUS_2` (ecdsa.rs:627) |
| `load_be64`, `limbs_from_be` | b | Clean. 8 jumps | `cmp %rsi,%rax; jae` offset vs length |
| `p256_public_key` | d | **F1**. 2 jumps, both range check | 0x130 `or ...,%r13; je 571` then 0x13e `test %rcx,%rcx; jne 573` |
| `p256_ecdh` | d (peer public) | **F1** at 0x136/0x13f. The rest clean: 12 jumps | 0x145 `cmpq $0x41`, 0x156 `cmpb $4`: peer length, tag. 0x22a, 0x2e1, 0x313: peer coordinate >= p, public. 0x48e-0x4d0: 4 `cmp; jne` on-curve limb compare with early exit, on public peer only. 0x55e `cmpq $1,0x1f0(%rsp)`: q.inf, `p256_ecdh#2` holds |
| `p256_ecdsa_sign` (holds inlined RFC 6979 HMAC, `scalar_in_range`, `is_zero4`, `reduce_n`, `ecdsa_s_exec`) | d, k | **F1** at 0x151/0x15a (d) and 0xe2d/0xe36 (k). The rest clean: 31 jumps | 0x1499 `or`s of r, `je 940`: `#3` holds. 0x14c1 `or`s of s, `je 940`: `#4` holds. HMAC pads: `cmp $0x1f,%rax`, `cmp $0x40,%rax`, on counter. 0x3fe, 0x490: length and copy loop on 32-byte lengths |
| `serialize_ecdsa_der`, `push_der_uint` | none: signature, public | Not secret. 125 + 10 jumps | Source only. Strips zeros and tests top bits of public r, s |

### 4. SHA-256, HMAC, HKDF

| Function | Secret | Verdict | Evidence |
|---|---|---|---|
| `compress` | src | Clean. 9 jumps, 9 cmov, all on offsets and bounds | `cmp $0x40,%rax; jne 2d0` schedule; `cmp $0x100,%rax; jne 360` rounds. K table read `add (%rax,%rcx,1),%ebx` at 0x39d, `%rax` the round counter stepping by 4 |
| `sha256_cat` (padding) | prefix, msg | Clean. Lengths only | `cmp $0x40,%r15; jb`, `cmp $0x38,%r14; jb 1e8` one-or-two-block padding on `len mod 64`. Message length is public by spec D7 |
| `hmac_sha256_core` | key, msg | Clean. Lengths only | `cmp $0x40,%rdx; jbe` key > 64, `cmp $0x1f,%r14`, `cmp %rax,%rdx`: on key length, public by D7 |
| `hkdf_expand` | prk | Clean. Lengths only | `cmp $1,%r13`, `cmp %r15,%r13`: block counter; `cmp %rbx,%r14`; `cmovae`: min(32, rest). `memcpy` lengths public |
| `hkdf_extract`, `hmac_sha256`, `sha256` | - | Clean | Thin wrappers, 0 jumps |

### `ct-declassify:` rows

| Row | Value branched on in asm | Holds |
|---|---|---|
| `aes128_gcm_open#1` | 16-byte compare mask, once | Yes |
| `p256_public_key#1`, `p256_ecdh#1`, `p256_ecdsa_sign#1`, `#2` | `d == 0` and `d >= n` separately | No, finer than one bit: **F1** |
| `p256_ecdh#2`, `p256_ecdsa_sign#3`, `#4` | `q.inf`; `r == 0`; `s == 0` | Yes |
| `fe_from_be`, `sec1_decode_exec` (no declassify since the checker labels a fn per call context: plain branches on public data) | Peer coordinate range; on-curve limbs with early exit, finer than one bit but all public | Yes (peer is public) |

### Outside crates/crypto, spot-checked

| Site | Verdict | Evidence |
|---|---|---|
| `tls::server::ct_eq32` (inlined into `on_crypto`) | Clean | 0x838-0x85e `pcmpeqb; pand; pmovmskb; cmp $0xffff,%ax; jne`. All 32 bytes, one branch |
| Zero-share check in `tls::flight::build_flight` (removed in scaffold Task 4 Step 0 fix round 2; this row is the historical read) | Clean | 0x19a-0x1af `por; pcmpeqb; pmovmskb; xor $0xffff,%eax; je`. One branch on all-zero, a public abort outcome |

## Findings

### F1: Info. Key and nonce range check branches twice

- **Where:** `p256_public_key` 0x130/0x13e, `p256_ecdh` 0x136/0x13f, `p256_ecdsa_sign` 0x151/0x15a and 0xe2d/0xe36. Source p256.rs:257-277: `(lt & nz) == 1`, with `declassify` as a plain identity and `#[inline(always)]`.
- **What happens:** inlined into `if !...`, LLVM splits the `and` of the two bits into two branches.
- **What an attacker could learn:** only for a rejected value, whether it was 0 or >= n. For a valid d or k both branches fall through the same way. A rejected RFC 6979 candidate is discarded (`>= n` about 2^-32, `== 0` about 2^-256), and an invalid d is a config error. Nothing about a value that gets used.
- **Tested fix:** `#[inline(never)]` on `scalar_in_range`, in a throwaway copy. Result: `scalar_in_range` has 0 jumps (`setne %cl; test %rdx,%rdx; sete %al; and %cl,%al`), and each caller has one branch on the returned bit (`p256_public_key` 2 to 1 jumps, `p256_ecdh` 12 to 11, `p256_ecdsa_sign` 31 to 29). `cargo test --release -p crypto` passes.
- **Proof impact:** none. With both fixes applied to the copy, `cargo verus verify` in `crates/crypto` reported 0 errors (2060 and 1778 verified across its two result lines) and `scripts/ct-check.sh` passed (`crypto ok (84 fns, 10 roots, 10 declassify)`, negative control rejected). The attribute adds a source line, so TRUSTED.md line citations after p256.rs:257 (rows citing p256.rs:512 and :802, and the p256.rs:800 mentions) would need bumping by one.

### F2: Low. RSA shim scans d's leading zero bytes

- **Where:** `crypto::shim::rsa_pss_sign` 0x40-0x4e: `cmpb $0x0,0x0(%r13,%rdi,1); jne 55; inc %rdi; cmp %rdi,%r12; jne 40`. Source shim.rs:35, `d.iter().take_while(|&&b| b == 0).count()`.
- **What an attacker could learn:** the number of leading zero bytes of d. About 1 key in 256 has any, and d's byte length is close to public. Small next to G1.
- **Tested fix:** take a suffix by public length, `&d[d.len().saturating_sub(n.bits_precision() as usize / 8)..]`. The `cmpb` loop is gone from the shim. `pss_rsa2049_len_and_salt`, `pss_rsa2052_masking_kat` and the other RSA tests pass. Phase 5e deletes this code anyway.
- **Proof impact:** none possible. `shim.rs` is plain Rust outside `verus!`, behind the `external_body` `rsa_pss_sha256_sign`, not a CT root.

### G1: Not classified. RSA shim and crypto-bigint

`crypto::rsa` is not a CT root, and TRUSTED.md already records this: unblinded private operation, RUSTSEC-2023-0071 unpatched, "RSA certificates must not be deployed before Phase 5", constant time a non-goal. This audit adds no evidence either way on the modular exponentiation.

- Looked at: shim source; `rsa_decrypt`'s path (unblinded when `rng` is `None`, `&c % p_wide` with secret p, `cq.pow(dq)`); jump counts in the object (`rsa_pss_sign` 137, `div_rem_assign` 58, `partial_cmp` 14). The first 70 lines of the jump listing for `div_rem_assign` were read without classifying them.
- Not looked at: `BoxedMontyForm::pow`, `invert_mod`, `from_components` and the rest of crypto-bigint/rsa in their own rlibs.
- Do not read the absence of a High here as RSA being safe. It stays undeployable per TRUSTED.md.

## Why no fix to the masks is needed now, and what stays fragile

The `sext(i1)` select pattern is reachable here too: `select4`, `mont_mul`'s subtraction and `scalar_mult_ct` all use `0u64.wrapping_sub(b)`, and they compile to `sbb/lea/neg/and/or`. That they kept their masks is a property of this compiler at this CGU partition, not a guarantee. `scalar_mult_ct` holds its mask inside a loop body, but the mask changes per bit, so it is not loop-invariant and there is nothing to unswitch. Any toolchain bump, LTO change or CGU reshuffle needs this audit re-run; verify.sh has no binary-level gate. The two builds disagreeing on inlining here is direct evidence that small profile changes alter this code.

## Not checked

- Fat or thin LTO, `codegen-units=1` as a real profile (the 1-CGU object is a close stand-in), a linked binary (`crates/server`'s, since 3e), other `target-cpu` values, other targets.
- `tls` key schedule glue, `hkdf_expand_label`, transcript handling, beyond the two spot checks above. `quic`'s three `U crypto::` references (AES block encrypt, GCM open, GCM seal) are calls, and quic's own code was not disassembled; `h3` and `wire` were not disassembled.
- RSA shim beyond F2, and all of crypto-bigint/rsa/sha2 (G1). `sha2::compress256` is only used by the shim.
- Not dudect: no timing was measured. Nothing about data cache behaviour beyond the indices above, instruction cache, branch predictor state from public branches, speculation (Spectre, including bounds-check bypass), `mul` latency on old CPUs, or flag-dependent `cmov` behaviour on future microarchitectures. `cmov` was taken as data-independent as instructed.
- No zeroisation check. Secrets on the stack and in freed `Vec`s were not examined.
- **2026-12-11, COST on phase-sc-cost (base phase-sc c5412200), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** No crypto source changed; byteq's `capvec.rs` gains `impl SlotType for (u64, u64)` and test-support helpers, and quic's codec builds its lists in `CapVec`s. All 222 function digests are equal to the base's (byte-identical normalised text); the only change is the LLVM hash suffix of the two imported `anon.57d5690d...{6,172}` constants (`I` lines), a name the import's defining unit derives from its module hash. No `U` line changed. **Clean.** The read is the digest comparison; there was no changed function to re-read.
- **2026-12-11, LOADER merge (phase-sc-loader e2a479d8 into phase-sc b0a385e2), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** No crypto source changed. shell's key loader moved to its own crate, `loader` (crates/loader/src/load). The digests file differs in one dependent line only: `U shell crypto::rsa::rsasp1` became `U loader crypto::rsa::rsasp1`. Per update protocol step 2, the removed `U` line was confirmed in source: shell no longer calls `rsasp1`, and its one call is now `loader::load::pratt` (pratt.rs:1689, the Pratt certificate's modular power). The call is the same code under a new crate, not inlined. All function digests and shapes are equal to the base's. `--update` was run with no other read.
- **2026-12-21, objdump only (update protocol step 7), rustc 1.98.1, GNU objdump 2.47.20260726 (binutils-2.47-1.fc45, was 2.46.1-1.fc44).** No crypto source changed. 40ba40d9, the commit that last wrote the digests file, was built in a scratch worktree with the same toolchain: both `.rcgu.o` units (`crypto-585826da6646875b...cgu.0`, `cgu.1`) are byte-identical (`cmp`, relocations included) to this branch's (phase-p4d-h3skp2, 9871f150); there are no `X` lines. So the code is the code read, and no read was needed. All 222 function digests are unchanged under the new objdump; only the `objdump` line moved. Whole-dump md5 (recipe's command on the gate's units) under objdump 2.47: `9fa12ad468a00080d8fb3d48b2c51488`.
- **2026-12-22, cl-cryptotr on phase-cl-cryptotr (crypto source as at 48e0b470, base e25b2f2c), rustc 1.98.1, GNU objdump 2.47.20260726.** Rows tr-52-58, tr-67, tr-70: `p256_ecdh` decodes the peer before it reads d; `p256_ecdh` and `p256_ecdsa_sign` run an invalid d as the scalar 1 (`p256::scalar_or_one`) and reveal its rejection only in their own return; `sha256.rs` gains the constants' proof. Units 2 -> 2, 222 -> 230 fns.
  - **Build used for these digests.** Read on a cloud container, not the machine that wrote the earlier digests. Three functions no one changed (`hkdf_expand_work`, `rsa_pss_sha256_sign`, `rsasp1`) first differed there at the base commit: each ends in a call that does not return, objdump labels the address past the function's end with the nearest symbol, `<anon.171+0x..>`, and that symbol's address moves with the length of the `$CARGO_HOME` paths that panic locations embed. With objdump from Fedora's binutils-2.47-1.fc45 and a cargo home of the same length as the earlier one, the base reproduces all 222 tracked digests, the shape file and the 2026-12-21 record's whole-dump md5 `9fa12ad468a00080d8fb3d48b2c51488`. The digests here were written by that same setup. **Not reproduced**: the LLVM hash suffix of the two imported `anon` constants (`I` lines), which differed at the base too, so those two lines may need re-keying on the usual machine (a name, not code: the 2026-12-11 COST record has the same case). Whole-dump md5 of this build (recipe's command on the gate's units): `8fa396d1b9466f648abea0b80382ae04`.
  - **Compared per function with that base build: 161 byte-identical, 59 equal but for `anon.N`/`.Lanon.N`** (one renumbering, checked to be a one-to-one map over all 59, and the past-the-end label of the three functions above), **2 changed, 8 new, 0 gone.** No `U` line changed. `I crypto::p256::scalar_or_one` is new: the signer calls it across crypto's two units; it is hashed as crypto's own function.
  - **Read whole:**
    - `p256::p256_ecdh` (328 -> 340 instructions, 8 -> 7 jcc). Before the call of `scalar_in_range` only `peer` is read. Jumps in order: peer length `0x41`; peer tag 4; the x and y coordinate range tests (`test $0x1,%al`, `sbbq`) and the x test's saved flag (`cmpb`), then the on-curve test (`js`), all on the public peer; then `test %rax,%rax; je` on `ecdh_good`'s result, the one declassified bit. Between `scalar_in_range` and that test the validity bit is only moved (`movzbl`) into the arguments of `scalar_or_one` and `ecdh_good`. The base's two tests on secret-derived values (validity, infinity) are gone. No cmov, no indexed operand, no division; the setcc are on peer limbs.
    - `ecdsa::p256_ecdsa_sign` (1016 -> 1056, 30 -> 26 jcc). 21 of the jumps are the HMAC pad counters (7 loops of `0x40`, `0x1f`, `0x1f`; the indexed operands are these loops' byte copies at the same counters) and 1 the attempt counter (`cmp $0x4`). The other 4 are declassified: `scalar_in_range` of the candidate k, r = 0, s = 0, and `cmpb $0x0,0xf(%rsp); je`, the validity of d, reached only after both of those. d itself is passed to `scalar_in_range` and `scalar_or_one` and not read again; the validity byte is stored and passed on. No cmov, no division; the one setcc (`setb`) is the carry of `sc_add`, data flow into its mask as before.
    - `p256::scalar_or_one` (new, `#[inline(never)]`, 133): `call ct_mask`, four `load_be64` at constant offsets, `and` with the mask, `not/and $1/or` into the last octet, byte stores at constant offsets. No conditional jump, cmov, setcc, division or index.
    - `p256::ecdh_good` (new, `#[inline(never)]`, 4): `mov; not; and; ret`.
    - `sha256::{cbrt_frac32, first_primes, is_prime, lemma_sha256_consts, primes64, sqrt_frac32}` (new): ghost stubs, each the 5-instruction Erase-mode template (text equal to `c_p256_ecdh`'s but for the `anon` counter).
  - **Two shapes rejected on the way, before this source** (why the two helpers are out of line): with the outcome bit computed inline, LLVM split it back into one branch on validity and one on infinity; with the select inline over a bool, it made four `cmove` on the validity bit.
  - **Structure rules** (`scripts/ct-structure.sh`): `scalar_or_one` joins `ct_mask`'s callers; new: `straight` for `scalar_or_one` and `ecdh_good`, `scalar_or_one` calls `ct_mask` once, and the callers of both are pinned.
  **Clean**: no branch, cmov selector, variable-latency instruction or memory index on a secret outside the `ct-declassify:` rows. Timing: not re-run (step 4a).

```text
F crypto::ecdsa::p256_ecdsa_sign insns=1056 jcc=26
cmp $0x40,%r13 | je
cmp $0x1f,%r13 | ja
cmp $0x1f,%r13 | jbe
cmp $0x4,%r12d | je
cmpb $0x0,0xf(%rsp) | je
F crypto::p256::ecdh_good insns=4 jcc=0
F crypto::p256::p256_ecdh insns=340 jcc=7
cmp $0x41,%r8 | jne
cmpb $0x4,(%rcx) | jne
sbbq $0x0,0x78(%rsp) | jne
or %rcx,%rdx | js
test %rax,%rax | je
F crypto::p256::scalar_or_one insns=133 jcc=0
F crypto::sha256::cbrt_frac32 insns=5 jcc=0
F crypto::sha256::first_primes insns=5 jcc=0
F crypto::sha256::is_prime insns=5 jcc=0
F crypto::sha256::lemma_sha256_consts insns=5 jcc=0
F crypto::sha256::primes64 insns=5 jcc=0
F crypto::sha256::sqrt_frac32 insns=5 jcc=0
```
- **2026-12-22, batch 4 on phase-cl-batch4 (3515042e, the cl-cryptotr merge with the wave's other branches), rustc 1.98.1, GNU objdump 2.47.20260726.** The usual machine's build of the source the cl-cryptotr record above read: no crypto exec text changed since. All 230 function digests, the `units` line, the shape file and every `U` line equal that record's, so its setup reproduced this machine's; the only change is the LLVM hash suffix of the two imported `anon.5a2b98ad...{6,177}` constants (`I` lines), the re-keying that record foresaw. **Clean.** The read is the digest comparison; there was no changed function to re-read.
- **2026-12-22, cl-digestkey on phase-cl-digestkey (merged with phase-cl-stage at a5c025e4), rustc 1.98.1, GNU objdump 2.47.20260726 (upstream binutils-2.47 built from source; the recorded `objdump` line is kept).** The gate's `I` lines for anonymous constants changed, no crypto source. The two `I anon` lines now give the constant's content (`tools/ct_anon.py`) in place of `.llvm.<number>`; no other line of the digests file changed: all 230 function digests, the `U` lines, the named `I` lines, `units` and `objdump` equal a5c025e4's, the shape file too, and there is no `X` line. How it was checked (update protocol step 6):
  - The build here, with `CARGO_HOME` at the recorded build's path, imports `anon.5a2b98ad...{6,177}.llvm.11688006190727570787`, the names a5c025e4's digests file recorded. With the two `I anon` lines set aside, the new script's output equals that file. So the build digested is the build that was recorded.
  - The same held one step earlier: 40ba40d9, whose build the file recorded until cl-cryptotr, was built again and the old script gave its tracked file line for line, `.llvm.16155046062879604069` included (the `objdump` line, then 2.46.1, aside). 6e462298 then failed the old script on the suffix alone (`6803570510411933868`), with all 222 function digests and every `U` line equal.
  - `tools/ct_anon.py` gives the same content digests on all three builds, `500ef67a...` (counter 172, now 177) and `93e159c2...` (counter 6): the constants did not change while their suffix did.
  - Content of the two constants: `core::panic::Location` values, `vstd/pervasive.rs` 396:13 and `vstd/slice.rs` 114:11, each a pointer to the path string, its length, the line and the column. Public data, used on panic paths only.
  - The strings hold the absolute path of the cargo registry, so these two lines depend on `CARGO_HOME`, not only on its length as the digests of `hkdf_expand_work`, `rsa_pss_sha256_sign` and `rsasp1` do (the cl-cryptotr record). The old suffix depended on it too.

  **Clean.** The read is the comparison above; there was no changed function to re-read.
- **2026-12-22, cl-zeroise merged into phase-cl-batch8 (6c5bcb2b), rustc 1.98.1, GNU objdump 2.47.20260726.** Carryover tr-43 (part): crypto's named secret buffers are zeroed through `byteq::wipe` before they drop. Units 2 -> 2, 230 -> 230 fns, no `U` line changed, no structural rule failed. Compared per function with the usual machine's build of 827b99cb (crypto as in the cl-cryptotr record): 214 equal but for `anon` counters, **16 changed, 0 new, 0 gone**; 11 new `I` lines, each an `X` line hashed from byteq's rlib.
  - **`byteq::wipe`, the 11 imported fns, read whole:** `wipe16`, `wipe32`, `wipe33`, `wipe64`, `wipe97`, `wipe128`, `wipe176`, `wipe_u32x8`, `wipe_u32x64`, `wipe_u64x4` are `xorps; movups..; ret` (and a `movb $0` for the odd octet) at constant offsets over the whole buffer: no jump, no read of it. `wipe_prefix`: loops and one `cmov` on the public count and the `Vec`'s length; it stores zero and never loads the octets.
  - **Read as a diff against that build, every inserted or changed instruction** (jump producers, `cmov`, `setcc` and indexed operands counted on both sides; `cmov`, `setcc` and division counts are equal in all 16): `aes128_encrypt_block{,_work}`, `compress`, `aes128_gcm_open`, `aes128_gcm_seal`, `aes128_gcm_open_sel`, `aes128_gcm_seal_sel`: the calls of `wipe176` or `wipe_u32x64`, register and frame-offset renames, and nothing else (`aes128_gcm_open` lays its public length test out as `jae`). `gcm_tag_exec`: H's octet loads reordered at the same offsets, three `wipe16`. `sha256_cat`: the state's words are shifted into spill slots before the two wipes, then stored to the digest. `hmac_sha256_core`: the key block is copied once more, four wipes; the 7 jumps are the key length and the pad counters. `rsasp1`: d's padded copy goes through `wipe_prefix(k)` after the exponent loop; the 9 jumps test k, the byte counter and `Vec` capacities as before, and `scripts/ct-structure.sh`'s exponent rules hold.
  - **Read whole:**
    - `p256::scalar_in_range` (88 -> 110, 0 jcc): the subtraction now keeps its difference (`sub`/`sbb` for `cmp`/`sbb`), stored to the stack and wiped; `setb`, `setne`, `sete` are data flow, as before.
    - `p256::scalar_or_one` (133 -> 147, 0 jcc): the same `ct_mask`, `and`, `not/and $1/or`; limbs also stored to two arrays that are wiped.
    - `p256::p256_ecdh` (340 -> 392, 7 -> 7 jcc): the same jumps in the same order, six on the public peer (length, tag, the x and y range tests, x's saved flag, on-curve) and `test %rax,%rax; je` on `ecdh_good`'s result, the declassified bit. `wipe32` on the scalar right after `scalar_mult_ct`, `wipe_u64x4` on the point's X and Y.
    - `ecdsa::p256_ecdsa_sign` (1056 -> 813, 26 -> 5 jcc): `hmac_sha256_core` is called, no longer inlined, so the 21 pad-counter jumps are in that function only. The 5 left: the attempt counter (`dec %ebp; je`), and the 4 declassified ones, `scalar_in_range` of the candidate k, r = 0 and s = 0 (`neg; or; jns`), and `cmpb $0x0,0xf(%rsp); je`, the validity of d, reached only after both. No `cmov`, no indexed operand; the one `setb` is `sc_add`'s carry, into its mask as before.
    - `hkdf::hkdf_expand_work` (254 -> 274, 22 -> 24 jcc): every jump, `cmov` and index is on `len`, `info`'s length, the block counter, a copy counter or an allocation's result; the two more are the zero test of the length left to copy and an allocation capacity on the unwind path.
  - That the wipes are kept is read here for this build only; nothing pins it but these digests, and copies in registers and spill slots (`sha256_cat`'s above, for one) are not wiped (TRUSTED.md, secret lifetime).
  - Whole-dump md5 (recipe's command on the gate's units): `ac3da89193f17624eec8a339129c9c94`.

  **Clean**: no branch, cmov selector, variable-latency instruction or memory index on a secret outside the `ct-declassify:` rows. Timing: not re-run (step 4a).

```text
F crypto::aes::aes128_encrypt_block insns=25 jcc=0
F crypto::aes::aes128_encrypt_block_work insns=25 jcc=0
F crypto::ecdsa::p256_ecdsa_sign insns=813 jcc=5
dec %ebp | je
or %rcx,%rax | jns
or %rcx,%rax | jns
F crypto::gcm::aes128_gcm_open insns=88 jcc=5
cmp $0x10,%rbp | jae
F crypto::gcm::aes128_gcm_seal insns=75 jcc=2
F crypto::gcm::gcm_tag_exec insns=277 jcc=5
F crypto::gcm_sel::aes128_gcm_open_sel insns=318 jcc=21
add %rbx,%r12 | jns
xor %ebx,%ebx | je
test %r12,%r12 | je
cmp %rbx,%rsi | je
cmp 0x20(%rsp),%rbx | jne
F crypto::gcm_sel::aes128_gcm_seal_sel insns=594 jcc=46
F crypto::hkdf::hkdf_expand_work insns=274 jcc=24
xor %r12d,%r12d | je
test %r15,%r15 | je
add $0x21,%rsi | jns
cmp %rax,%rbp | jne
cmp $0x1,%r15 | jne
test %rsi,%rsi | je
cmp %r13,%r15 | je
sub %rbp,%rcx | je
F crypto::hmac::hmac_sha256_core insns=131 jcc=7
F crypto::p256::p256_ecdh insns=392 jcc=7
sbbq $0x0,0x40(%rsp) | jne
cmpb $0x0,0x38(%rsp) | je
F crypto::p256::scalar_in_range insns=110 jcc=0
F crypto::p256::scalar_or_one insns=147 jcc=0
F crypto::rsa::rsasp1 insns=410 jcc=9
cmpq $0x0,0x14b8(%rsp) | je
cmp %rcx,0x14b8(%rsp) | jne
F crypto::sha256::compress insns=294 jcc=9
F crypto::sha256::sha256_cat insns=245 jcc=9
```

- **2026-12-22, batch 8 on phase-cl-batch8 (cl-retry, cl-declassreq and cl-quicct merged after the cl-zeroise record), rustc 1.98.1, GNU objdump 2.47.20260726.** Dependent extended: quic (`quic::admission`, the Retry token's MAC), 1 `U` line (`U quic crypto::hmac::hmac_sha256_work`), no `D` line, digests and shapes unchanged: cl-declassreq's `ct::declassify` requirements are proof code. Protocol step 2: the line is `U`, a call (the dependents' `D` check passes, so no `crypto::` symbol is defined in libquic and nothing was inlined); no crypto symbol changed, so no symbol read is due.
- **2026-12-22, batch 11 on phase-cl-batch11 (cl-zeroise2 merged, 38646b8f), rustc 1.98.1, GNU objdump 2.47.20260726.** No crypto source changed; `crates/byteq/src/wipe.rs` gained `wipe12`, `wipe96`, `wipe129` and `wipe579`, and `wipe16` and `wipe32` write their zeros out. One line of the digests file changed: `X byteq ... byteq::wipe::wipe_prefix`. Read whole (update protocol step 2) and compared with the same symbol's dump in the build of 9db339b4, whose digests were the tracked ones: all 38 instructions and their operands are equal, the `cmovb` and the `cmovne` and the five conditional jumps on the public count and length among them. The one difference is a relocation's name, the counter of the `Lanon` constant `panic_bounds_check` is given (64, now 65: the new fns add constants to byteq's unit). `wipe_prefix`'s source did not change either. The other `X` lines, `wipe16`'s and `wipe32`'s included, and all of crypto's lines are equal. Whole-dump md5 (recipe's command on the gate's units): `ac3da89193f17624eec8a339129c9c94`, the cl-zeroise record's. **Clean.** Timing: not re-run (step 4a).

- **2026-12-13, CT-ASM A10a on phase-ctasm-a10a (base phase-sc-ctasm 0770b8a6), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source change: `#[inline(never)]` and `pub` on the crypto manifest roots (aes128_encrypt_block, aes128_gcm_open/seal, hkdf_extract, hmac_sha256, sha256, sha256_block, siphash24_16, token_key), and `crypto::ct::declassify` is `#[inline(never)]` and bounded to integer and `bool` types (trait `Declassifiable`). Read: `declassify::<bool>` is `mov %edi,%eax; ret` and `declassify::<u64>` is `mov %rdi,%rax; ret` (identity, no branch). `gcm::tag_ne` gains one instruction: the call to `declassify::<bool>` (a `R_X86_64_PLT32` jump) replaces the inlined move; its 16 conditional jumps are unchanged. `p256_ecdh` and `p256_public_key` gain 14 and 2 instructions: each `declassify` of `scalar_in_range`, `is_zero4`, `inf` or `on_curve_fe` is now a call, and the five conditional jumps that moved (listed below) test the call's return value, a declassified public value, instead of the inlined flag producer. `hkdf_extract` and `hmac_sha256` are now thin out-of-line wrappers around the new `_work` units (`hkdf_extract_work`, `hmac_sha256_work`, 6 insns, 0 jcc), the former bodies. The two imported `anon.*` constants take a new LLVM hash suffix, and the `I` lines add the two `declassify` instances. No `U` line changed. The shape lines this change adds, verbatim:

```
F crypto::ct::declassify::<bool> insns=2 jcc=0
F crypto::ct::declassify::<u64> insns=2 jcc=0
F crypto::gcm::tag_ne insns=62 jcc=16
F crypto::hkdf::hkdf_extract insns=1 jcc=0
F crypto::hkdf::hkdf_extract_work insns=6 jcc=0
F crypto::hmac::hmac_sha256_work insns=6 jcc=0
F crypto::p256::p256_ecdh insns=342 jcc=8
test %rax,%rax | je
test %rax,%rax | je
cmpq $0x0,0x58(%rsp) | je
cmp $0x1,%rax | jne
F crypto::p256::p256_public_key insns=279 jcc=1
```

- **2026-12-14, CT-ASM A11 on phase-ctasm-a11 (base phase-sc-ctasm 0ba6a949), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Build change only (`.cargo/shipped.toml`; no source change): `-Zbuild-std=std,panic_unwind` with `compiler-builtins-mem` (the image defines `memcpy`, `memmove`, `memset`, `bcmp`; `nm -u` lists none), and `-Zplt=yes` (a call to a symbol of another crate is `R_X86_64_PLT32` instead of `call *foo@GOTPCREL(%rip)`, so LLD binds it directly). The std crates are built with the dist std's MIR flags and without the profile's `overflow-checks`. Read: all 226 functions were compared against the base's text after normalising the call form (GOT load plus `call *slot` against `call foo`) and the jump targets (every call is one byte shorter). 26 are byte-identical and 195 more are equal modulo that and a changed alignment-nop (`nopl`, `xchg %ax,%ax`, `data16 .. cs nopw`: padding between instructions, never executed as a branch) and the per-unit hash in a `.text._RN...` section symbol. Five differ beyond it, each read: `bignum::pow2_mod` (the preloaded `mov 0x0(%rip),%rbx` of `memset`'s GOT slot and `call *%rbx` are now `call memset`: one instruction fewer, same 10 conditional jumps); `rsa::rsa_pss_sha256_sign` (the GOT load of `__rust_dealloc` into `%r12` is gone, so the allocator reuses `%rax` for the `cmp %r8,%rbx | ja` operand: the same comparison of the same two values, a renamed register; 91 conditional jumps unchanged); `rsa::rsasp1` (a 512-byte stack temporary the old layout kept across its calls is gone, every `%rsp` offset below it moves by 0x200 and one `lea` is dropped; 9 conditional jumps unchanged, none depends on the key: they are the exponent-loop and range checks the structural gate pins); `siphash::token_key` (the three calls of `siphash24_16` are direct, so the callee-saved `%rbp` that held the GOT-loaded address and its push/pop go; 0 conditional jumps); `rsa::rsa_pss_sha256_sign` and `rsasp1` call `__rust_dealloc` and `memcpy` directly. No conditional jump changed its flag producer except the register rename above, and `U`/`X`/`I` lines are unchanged. The shape lines this change adds, verbatim:

```
F crypto::bignum::pow2_mod insns=126 jcc=10
F crypto::rsa::rsa_pss_sha256_sign insns=893 jcc=91
cmp %rax,%rbx | ja
F crypto::rsa::rsasp1 insns=405 jcc=9
F crypto::siphash::token_key insns=31 jcc=0
```

- **2026-12-14, CT-ASM A10b on phase-ctasm-a10b (base phase-sc-ctasm db22f25a, after A11), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source change (CTASM-R17): the allocating roots become `_into` roots that write caller buffers, with allocating non-root wrappers (`hkdf_expand_work`; `rsa_pss_sha256_sign` sizes the signature and calls `rsa_pss_sign_inner_into`); `rsasp1`, `pad_be_into`, `limbs_to_be_n_into`, `mgf1_into` and `emsa_pss_encode_into` write fixed stack buffers (512, 36, 72 bytes) instead of `Vec`s; `copy_at` and `gctr_write` take `&mut [u8]`, and `copy_at_vec` and `gctr_write_vec` keep the `Vec` bodies for `aes128_gcm_seal/open`. 130 digests moved, most only through the new LLVM hash suffix of the imported `anon.*` constants they reference; the symbols that went are `RawVecInner::try_allocate_in`, `Vec<u8>::set`, `drop_glue::<Vec<u8>>`, `limbs_to_be_n` and `pad_be`; the new ones are `limbs_to_be_n_into`, `pad_be_into`, `copy_at_vec`, `gctr_write_vec`, `hkdf_expand_into` and `rsa_pss_sign_inner_into`. `U tls crypto::hkdf::hkdf_expand_work` became `U tls crypto::hkdf::hkdf_expand_into` (tls's `hkdf_expand_label_into` calls the root). Read: every conditional jump of the 14 symbols whose shape changed, with its flag producer, from `target/ct-binary/ct-binary/fn/`. Each is on a length, an index, a loop counter, a constant buffer bound (0x10, 0x11, 0x20, 0x21, 0x40, 0x1ff/0x200/0x201, the RSA bit bounds 0x1008..0x10f7) or a bounds-check panic edge, except these, read whole: `rsa_pss_sign_inner_into`'s run `cmp $0x1..0x20,%r12 | je` is the salt copy's bounds check against `salt.len()` (r12 is the stack argument at 0x928(%rsp)), and its run `cmp $0x1008..0x10f7,%rsi | ja` compares `bits + 6` (stored at 0x98(%rsp) from r15 = 0x930(%rsp) + 6) against the EM buffer's bit bound, both public; `aes128_gcm_open_sel`'s `test %al,%al | jne` tests `tag_ne`'s declassified result, as `aes128_gcm_open` does; `limbs_to_be_n_into`'s `test %al,%al | jne` tests a `setb` of `8 * nl - k` (public lengths); `gctr_write_vec`'s `test $0xc,%al | je` is the tail-length dispatch of `gctr_write` (the same text up to the name); `rsa_pss_sha256_sign`'s `cmpb $0x0,0x4(%rsp) | jne` is a drop flag on the unwind path after `raw_vec::handle_error`; `from_elem::<u8>`'s `test %bpl,%bpl | je` tests the element value, the constant 0 of `vec![0u8; n]` (the zeroed-allocation path). No jump tests secret data. **Clean.** The shape lines this change adds, verbatim:

```
F alloc::vec::from_elem::<u8> insns=55 jcc=7
test %bpl,%bpl | je
F crypto::bignum::limbs_to_be_n_into insns=99 jcc=11
test %r13,%r13 | je
cmp $0x40,%rax | je
cmp $0x200,%rdi | jae
cmp %rax,%r13 | jne
cmp $0x40,%r13 | ja
test %al,%al | jne
test %r15,%r15 | je
cmp $0x20,%rax | jae
cmp %rdx,%rax | jne
cmp %rax,%rbx | je
cmp %rax,%r15 | jne
F crypto::bignum::pad_be_into insns=95 jcc=11
sub %rdx,%r9 | jae
test %rsi,%rsi | je
cmp $0x11,%rax | jae
test %rdx,%rdx | je
cmp $0x20,%rax | jae
cmp %r10,%rax | jne
cmp %r8,%rdx | jae
dec %r9 | jne
cmp %r10,%rax | jne
cmp %rax,%r8 | je
cmp %rax,%rdx | jne
F crypto::bytes::copy_at insns=45 jcc=5
test %r8,%r8 | je
cmp $0xf,%r9 | jbe
cmp %r10,%rax | jne
cmp %rsi,%rdx | jae
dec %r8 | jne
F crypto::bytes::copy_at_vec insns=47 jcc=5
test %rcx,%rcx | je
cmp $0x10,%rdi | jbe
cmp %r10,%rdi | jne
cmp %rax,%rsi | jae
dec %rcx | jne
add $0x10,%rbx | js
cmp $0x8,%rcx | jb
cmp %rdx,%rdi | jne
F crypto::gcm::gctr_write_vec insns=195 jcc=22
test %r8,%r8 | je
test %rdx,%rdx | je
cmp $0x1,%rdx | je
cmp $0x2,%rdx | je
cmp $0x3,%rdx | je
cmp $0x4,%rdx | je
cmp $0x5,%rdx | je
cmp $0x6,%rdx | je
cmp $0x7,%rdx | je
cmp $0x8,%rax | je
cmp %r14,%r12 | jae
sub %r12,%rdx | je
cmp $0x4,%rdx | jae
cmp $0x10,%rdx | jae
cmp %rdx,%rax | je
test $0xc,%al | je
cmp %rsi,%rdx | jne
cmp %rdx,%rax | jne
cmp $0x8,%rcx | jbe
cmp %rsi,%rcx | jne
cmp %r13,%rdi | jae
dec %rcx | jne
F crypto::gcm_sel::aes128_gcm_open_sel insns=622 jcc=16
cmp %r12,%r9 | ja
cmp $0x10,%r12 | jb
cmp %r12,%r9 | ja
cmp %r12,%r9 | ja
test %al,%al | jne
cmp %rbx,%r14 | ja
cmp %rbx,%r14 | ja
test %r14,%r14 | je
cmp $0x10,%rsi | jb
cmp %rsi,%rdx | jne
cmp %rdx,0x288(%rsp) | je
cmp %rdx,%r14 | jne
F crypto::gcm_sel::aes128_gcm_seal_sel insns=407 jcc=38
cmp %rdx,%rbp | ja
cmp %r14,%rbp | ja
cmp %rbx,%r14 | ja
cmp %rbx,%rax | ja
cmp %rbx,%r14 | ja
cmp $0x1,%rbp | je
cmp %rbx,%r15 | ja
cmp 0x60(%rsp),%rdi | jae
cmp 0x50(%rsp),%rdi | jae
cmp %r14,%rdi | jae
cmp %r15,%rdi | jae
cmp %rbp,%rcx | jae
cmp 0x50(%rsp),%rdi | jb
cmp %rbp,%rdx | jae
cmp %r14,%rdi | jb
cmp %rbp,%rsi | jae
cmp %r15,%rdi | jb
cmp %rbp,%r8 | jae
cmp %rdi,0x1a8(%rsp) | je
cmp %rdi,%rbx | jne
cmp %rsi,%rbx | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rdi | jae
cmp %rsi,%rbx | jae
F crypto::gcm_sel::shift_sel insns=95 jcc=12
add %r8,%r10 | je
cmp %rsi,%rax | jae
cmp %rax,%r13 | jae
cmp %rsi,%rax | jae
cmp %rax,%r13 | jb
cmp %rbx,%r13 | jae
cmp %rsi,%rax | jae
cmp %rax,%r13 | jae
cmp %rsi,%rax | jae
cmp %rbx,%r13 | jb
cmp %r13,0x40(%rsp) | je
cmp %r13,%r10 | jne
F crypto::hkdf::hkdf_expand_into insns=199 jcc=19
shr $0x5,%rbp | je
test %rcx,%rcx | je
cmp $0x10,%rax | jb
cmp %rax,%rdi | jne
cmp $0x20,%rsi | je
cmp $0x20,%rsi | jne
cmp %r9,%rdx | jae
test %rbx,%rbx | je
cmp $0x10,%rax | jae
cmp %rcx,%rax | jne
cmp %rax,%rbx | je
cmp %rax,%r12 | jne
cmp $0x1,%rbp | jne
cmp 0x20(%rsp),%rbp | je
sub %r12,%rcx | je
cmp $0x10,%rcx | jb
cmp %rdx,%rdi | jne
cmp %rbx,%rdi | jae
dec %rcx | jne
F crypto::hkdf::hkdf_expand_work insns=93 jcc=7
test %r9,%r9 | js
test %r9,%r9 | je
add $0x21,%r12 | js
add $0x21,%r12 | jns
test %rbx,%rbx | je
F crypto::rsa::rsa_pss_sha256_sign insns=138 jcc=5
shr $0x3,%r13 | je
cmpb $0x0,0x4(%rsp) | jne
F crypto::rsa::rsa_pss_sign_inner_into insns=648 jcc=81
test %r12,%r12 | je
cmp $0x1,%r12 | je
cmp $0x2,%r12 | je
cmp $0x3,%r12 | je
cmp $0x4,%r12 | je
cmp $0x5,%r12 | je
cmp $0x6,%r12 | je
cmp $0x7,%r12 | je
cmp $0x8,%r12 | je
cmp $0x9,%r12 | je
cmp $0xa,%r12 | je
cmp $0xb,%r12 | je
cmp $0xc,%r12 | je
cmp $0xd,%r12 | je
cmp $0xe,%r12 | je
cmp $0xf,%r12 | je
cmp $0x10,%r12 | je
cmp $0x11,%r12 | je
cmp $0x12,%r12 | je
cmp $0x13,%r12 | je
cmp $0x14,%r12 | je
cmp $0x15,%r12 | je
cmp $0x16,%r12 | je
cmp $0x17,%r12 | je
cmp $0x18,%r12 | je
cmp $0x19,%r12 | je
cmp $0x1a,%r12 | je
cmp $0x1b,%r12 | je
cmp $0x1c,%r12 | je
cmp $0x1d,%r12 | je
cmp $0x1e,%r12 | je
cmp $0x1f,%r12 | je
cmp $0x20,%r12 | jne
cmp $0x1ff,%r14 | ja
test %r12,%r12 | je
cmp $0x10,%rdi | jae
cmp %rcx,%rdi | jne
cmp $0x241,%r9 | je
add %r8,%r9 | jne
test %r15,%r15 | je
cmp $0x10,%rbx | je
cmp %rbx,%r15 | jne
cmp $0x201,%rbp | jae
test %rbp,%rbp | je
cmp $0x1f,%rcx | ja
cmp %rcx,%rax | jne
cmp $0x200,%rax | je
cmp %rax,%rbp | jne
cmp $0x200,%rbp | je
cmp $0x1ff,%rax | ja
cmp $0x10f7,%rsi | ja
cmp $0x10ef,%rsi | ja
cmp $0x10e7,%rsi | ja
cmp $0x10df,%rsi | ja
cmp $0x10d7,%rsi | ja
cmp $0x10cf,%rsi | ja
cmp $0x10c7,%rsi | ja
cmp $0x10bf,%rsi | ja
cmp $0x10b7,%rsi | ja
cmp $0x10af,%rsi | ja
cmp $0x10a7,%rsi | ja
cmp $0x109f,%rsi | ja
cmp $0x1097,%rsi | ja
cmp $0x108f,%rsi | ja
cmp $0x1087,%rsi | ja
cmp $0x107f,%rsi | ja
cmp $0x1077,%rsi | ja
cmp $0x106f,%rsi | ja
cmp $0x1067,%rsi | ja
cmp $0x105f,%rsi | ja
cmp $0x1057,%rsi | ja
cmp $0x104f,%rsi | ja
cmp $0x1047,%rsi | ja
cmp $0x103f,%rsi | ja
cmp $0x1037,%rsi | ja
cmp $0x102f,%rsi | ja
cmp $0x1027,%rsi | ja
cmp $0x101f,%rsi | ja
cmp $0x1017,%rsi | ja
cmp $0x100f,%rsi | ja
cmp $0x1008,%rsi | jae
F crypto::rsa::rsasp1 insns=575 jcc=38
sub %r15,%rcx | jae
cmp $0x11,%rdi | jae
test %r15,%r15 | je
cmp $0x21,%r15 | jae
cmp %rcx,%rdi | jne
cmp $0x1ff,%rdi | ja
dec %rax | jne
cmp %rsi,%rax | jne
cmp $0x200,%rax | je
cmp %rax,%r15 | jne
sub %rsi,%rcx | jae
cmp $0x11,%rdi | jae
cmp $0x21,%rsi | jae
cmp %r15,%r9 | jb
cmp %rcx,%rdi | jne
cmp $0x1ff,%rdi | ja
dec %rax | jne
cmp %rdi,%rax | jne
cmp $0x200,%rax | je
cmp %rax,%rsi | jne
sub %r15,%rcx | jae
test %r9,%r9 | je
cmp $0x11,%rdi | jae
test %r15,%r15 | je
cmp $0x21,%r15 | jae
cmp %rcx,%rdi | jne
cmp $0x1ff,%rdi | ja
dec %rax | jne
cmp %rdi,%rax | jne
cmp $0x200,%rax | je
cmp %rax,%r15 | jne
cmp $0x201,%r15 | jae
cmp $0x201,%rsi | jae
cmp %rax,%r13 | jne
```

- **2026-12-14, CT-ASM DECL-KEEP on phase-ctasm-declkeep (base phase-sc-ctasm 6b3c65e9), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source change (docs/rca/2026-12-14-declassify-call-deleted.md): `crypto::ct::declassify` gains `#[optimize(none)]`, so LLVM no longer infers it `readnone` with a `returned` argument and deletes its calls; `tag_ne`, `fe_from_be` and `sec1_decode_exec` gain `#[inline(never)]`, so every fn holding a declassify site has its own symbol (scripts/declassify-binary.sh). 5 digests moved: `declassify::<bool>`, `p256_ecdsa_sign`, `p256_ecdh`, and the new symbols `fe_from_be` and `sec1_decode_exec` (formerly inlined into `p256_ecdh`); `tag_ne` and `declassify::<u64>` are unchanged; three `I anon.*` lines changed only their LLVM hash suffix. Read, from `target/ct-binary/ct-binary/fn/`: `declassify::<bool>` is `mov %edi,%eax; and $0x1,%al; ret` (the bool truncation `optnone` codegen keeps), no jump. `p256_ecdsa_sign`'s two new `test %rax,%rax | jne` test the results of its calls to `declassify::<u64>` on `is_zero4(&r)` and `is_zero4(&s)` (rows `#3`, `#4`), replacing the two `or %rdi,%rsi | jns` that branched on the OR of r's and s's limbs directly; all four of its declassify calls are present and each jump after one tests that call's result. `p256_ecdh`: `test %al,%al | je` tests `declassify::<bool>(scalar_in_range(d))` (row `#1`); `cmpb $0x0,0x20(%rsp) | je` tests the discriminant of `sec1_decode_exec`'s `Option` result, which depends only on the public peer bytes; `cmp $0x1,%rax | jne` tests `declassify::<u64>(q.inf)` (row `#2`). `fe_from_be`: `test %rax,%rax | je` tests `declassify::<u64>(bo)` (row `fe_from_be#1`, peer coordinate range). `sec1_decode_exec`: `cmp $0x41,%rdx | jne` is the public length 65; `cmpb $0x4,(%rsi) | jne` the public format byte; `cmpl $0x1,0x48(%rsp) | jne` and `cmpb $0x0,0x98(%rsp) | je` the discriminants of its two `fe_from_be` results (public peer coordinates); `test %al,%al | je` tests `declassify::<bool>(on_curve_fe(x, y))` (row `sec1_decode_exec#1`). No jump tests secret data. **Clean.** The shape lines this change adds, verbatim:

```
F crypto::ct::declassify::<bool> insns=3 jcc=0
F crypto::ecdsa::p256_ecdsa_sign insns=1033 jcc=30
test %rax,%rax | jne
test %rax,%rax | jne
F crypto::p256::fe_from_be insns=69 jcc=1
test %rax,%rax | je
F crypto::p256::p256_ecdh insns=148 jcc=3
cmpb $0x0,0x20(%rsp) | je
F crypto::p256::sec1_decode_exec insns=144 jcc=5
cmp $0x41,%rdx | jne
cmpb $0x4,(%rsi) | jne
cmpl $0x1,0x48(%rsp) | jne
cmpb $0x0,0x98(%rsp) | je
test %al,%al | je
```

- **2026-12-15, CT-ASM SHA-BLK on phase-ctasm-shablk (base phase-sc-ctasm b87230ad), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source change (COORD-CT36): `compress` and `schedule` take one `&[u8; 64]` (RustCrypto sha2's shape) instead of a slice and a runtime offset; the new `load_block` copies the 64 octets of a message or tail buffer into that array (16 words of 4, offset public, source secret). `sha256_block` passes its `&[u8; 64]` straight through. The crypto unit count stays 2 but the partition moved, so symbols unrelated to SHA-256 re-hash. Read per the update protocol against the baseline build of b87230ad (same recipe, scratch worktree):
  - `load_block` (new, 67 insns, 5 jcc): 4 `cmp %rdx,%rax | jae` are the slice bounds checks of the four byte loads at `off + 4t + k` against the public length (panic stubs, public operands), 1 loop back-edge `cmp $0x40,%r9`. No secret operand reaches a compare, an index or a jump; the copied bytes only move through registers into the array.
  - `compress` (292 -> 184 insns, 9 -> 2 jcc): the 7 removed jumps are the slice bounds checks on `src[i..i+3]` and the 16-word loop, now gone with the fixed array; the 2 left are `cmp $0x40,%rax | jne` (the 64-round loop) and `cmp $0x100,%rax | jne` (the schedule loop, 4-octet stride), both on public counters. The `K[t]` and `W[t]` loads index by the public counter.
  - `sha256_cat` (211 -> 236 insns, 9 jcc, same jumps, registers renamed): the extra instructions are the three `load_block` calls.
  - `sha256`, `sha256_block`: shrunk to a call (the body moved to `sha256_work` and `compress`).
  - `sec1_decode_exec`, `p256_ecdsa_sign`, `scalar_in_range`, `mont_mul`, `point_add_ct`: moved with the partition (LLVM inlines `select4`, `add_mod`, `sub_mod`, `eq4`, `is_zero4`, `sub4` into `point_add_ct` in this unit, and `scalar_in_range` lost its out-of-line callers). Jump counts are equal or zero as before (`point_add_ct`, `mont_mul`, `scalar_in_range`: 0 jcc, no `div`; `p256_ecdsa_sign` 30 jcc as before; `sec1_decode_exec` 5 jcc, the two shape lines differ only in the stack offset of the same `cmp`). The inlined code adds 9 `cmov` and setcc to `point_add_ct` (the callees' selects; branch-free) and 4 `lea` scale-by-2 (no memory access).
  - The other re-hashed symbols (`aes`, `bignum`, ...) moved with the partition with no source change.
  - Declassify: crypto's object code holds all 10 declassify calls, but two codegen units now place `declassify::<u64>` in the same unit as its caller, so its call relocates against the section symbol `.text._RINvNtCs<h>_6crypto2ct10declassify<T>EB<n>_` instead of `crypto::ct::declassify::<T>`. `scripts/declassify-binary.sh` counted only the named form and failed (docs/rca/2026-12-15-declassify-section-symbol.md); it counts both now.

```
F <crypto::p256::SpecPoint>::arrow_Affine_0 insns=5 jcc=0
F crypto::ecdsa::p256_ecdsa_sign insns=1123 jcc=30
F crypto::mont::mont_mul insns=331 jcc=0
F crypto::p256::point_add_ct insns=719 jcc=0
F crypto::p256::scalar_in_range insns=60 jcc=0
F crypto::p256::sec1_decode_exec insns=211 jcc=5
cmpl $0x1,0xb0(%rsp) | jne
cmpb $0x0,0x88(%rsp) | je
F crypto::sha256::c_block insns=5 jcc=0
F crypto::sha256::compress insns=184 jcc=2
F crypto::sha256::load_block insns=67 jcc=5
cmp %rdx,%rax | jae
cmp %rdx,%rax | jae
cmp %rdx,%rax | jae
cmp %rdx,%rax | jae
cmp $0x40,%r9 | jne
F crypto::sha256::sha256 insns=5 jcc=0
F crypto::sha256::sha256_block insns=1 jcc=0
F crypto::sha256::sha256_cat insns=236 jcc=9
cmp $0x40,%rbp | jb
cmp %rbp,%r13 | jae
F crypto::sha256::sha256_work insns=5 jcc=0
```

- **2026-12-17, CT-ASM SHA-BLK2 on phase-ctasm-shablk2 (base phase-sc-ctasm 3fd9900a), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source change (COORD-CT38): `sha256_cat`'s message loop iterates a block index (`nbk = len / 64`, `load_block(msg, 64 * b)`), and the tail copy is a fixed 64 iterations behind the public guard `i < r`. Only `sha256_cat` changed (231 insns, 10 jcc; every other digest and shape line is equal). Read against the previous build: `shr $0x6,%r14 | je` is `nbk == 0`; `cmp %r13,%r14 | jne` the block loop's back-edge; `cmp $0x40,%rdx | je` the public prefix length; the five `jae` are slice bounds checks on public lengths and public indices (panic stubs); `cmp $0x37,%r13 | jbe` is `r < 56`, public. LLVM strength-reduced `64 * b` back into a carried offset (`add $0x40,%r13` before `cmp %r13,%r14`, `r14 = nbk << 6`), so the loop's offset is a carried register again. The tail's fixed-count loop was unrolled to the guarded compares above. No secret operand reaches a compare, an index or a jump.

```
F crypto::sha256::sha256_cat insns=231 jcc=10
shr $0x6,%r14 | je
cmp %r13,%r14 | jne
cmp $0x40,%rdx | je
cmp %r13,%rcx | jae
cmp %rbp,%rax | jae
cmp %r13,%rdx | jae
cmp %rbp,%rdi | jae
cmp $0x80,%r13 | jae
cmp $0x37,%r13 | jbe
```

- **2026-12-18, CT-ASM INF2-C on phase-ctasm-inf2c (base phase-sc-ctasm ee76f389, the merge of INF-2 at 17973bf0), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source change (INF-2, docs/rca/2026-12-18-ctasm-dangling-empty-prefix.md): `sha256_work`'s empty prefix is `NO_PREFIX[0..0]`, a slice of a 64-byte zero constant, instead of `&[]` (pointer 1). Compared against the pre-INF-2 build (2b680cea, `ct-binary: ok (221 fns)`) on the per-function text with `.Lanon.N`/`anon.N` masked: same 221 symbols, 34 digests changed. 29 are relocation-only (the new constant renumbers crypto's anonymous rodata; masked text identical): `gcm_sel::{aes128_gcm_open_sel, aes128_gcm_seal_sel, lemma_gctr_prefix, masks_ok, shift_sel, zeros}` and `sha256::{add32, bsig0, bsig1, c_block, ch, compress, c_sha256, c_sha256_cat, lemma_c_sha256_le, lemma_pad_block, lemma_pad_tail, lemma_spec_sha256_len, maj, rotr, sha256_blocks, sha256_compress, sha256_round, sha256_rounds, sha256_w, sha256_words_be, spec_sha256, ssig0, ssig1}`. 5 are code changes, each read whole against the previous build:
    - `sha256::sha256` and `sha256::sha256_work` (7 insns, 0 jcc, identical bodies): `mov $0x1,%esi` becomes `lea anon.N(%rip),%rsi`, then `xor %edx,%edx` (prefix length 0) and the tail call to `sha256_cat`. No branch, no index.
    - `hmac::hmac_sha256_core` and `ecdsa::p256_ecdsa_sign`: the same `mov $0x1,%esi` to `lea anon.N(%rip),%rsi` at each inlined `sha256_work`; call offsets move by 2 and one alignment nop changes encoding (`cs nopw` to `nopl`). Every other line equal; branch sequence unchanged.
    - `rsa::rsa_pss_sign_inner_into` (648 to 651 insns, 81 jcc both): the three inlined `sha256_work` calls take the `lea anon.N(%rip)` prefix pointer (once hoisted to `%r13` across the MGF1 loop), which shifts the frame by 0x10 and re-allocates registers. With registers and frame offsets masked, the sequence of `cmp`/`test`/`jcc` is identical to the previous build. The renamed lines: `test %rbp,%rbp | je` and the `cmp $0x1..$0x20,%rbp | je/jne` chain are the unrolled salt copy compared against `salt.len()` (`%rbp`, from the stack argument; was `%r12`), public (sLen is fixed at 32); the loads are at fixed offsets from the salt pointer (`%r15`, was `%rbp`). `cmp %rbx,%r12 | jne` (was `cmp %rbx,%r15 | jne`) is MGF1's counter loop against its public block count ceil((emLen - hLen - 1) / 32), computed as `(emLen - 2) >> 5` into `%r12`, with emLen from the public modulus size. No secret operand reaches a compare, an index or a jump.
    - New `I anon.8e3849deff8edf021da675ade4a11294.47.llvm.17908497723473277047`: `NO_PREFIX`, a 64-byte `.rodata` object of zeros (`objdump -s`) defined in crypto's cgu.1 and referenced only by `R_X86_64_PC32` from the five symbols above (a data address, never called). It is crypto's own constant, not another crate's code, so not an `X` line. No `U` or `X` line changed.

    Shape lines `--update` printed:

```text
F crypto::rsa::rsa_pss_sign_inner_into insns=651 jcc=81
cmp $0x1,%rbp | je
cmp $0x2,%rbp | je
cmp $0x3,%rbp | je
cmp $0x4,%rbp | je
cmp $0x5,%rbp | je
cmp $0x6,%rbp | je
cmp $0x7,%rbp | je
cmp $0x8,%rbp | je
cmp $0x9,%rbp | je
cmp $0xa,%rbp | je
cmp $0xb,%rbp | je
cmp $0xc,%rbp | je
cmp $0xd,%rbp | je
cmp $0xe,%rbp | je
cmp $0xf,%rbp | je
cmp $0x10,%rbp | je
cmp $0x11,%rbp | je
cmp $0x12,%rbp | je
cmp $0x13,%rbp | je
cmp $0x14,%rbp | je
cmp $0x15,%rbp | je
cmp $0x16,%rbp | je
cmp $0x17,%rbp | je
cmp $0x18,%rbp | je
cmp $0x19,%rbp | je
cmp $0x1a,%rbp | je
cmp $0x1b,%rbp | je
cmp $0x1c,%rbp | je
cmp $0x1d,%rbp | je
cmp $0x1e,%rbp | je
cmp $0x1f,%rbp | je
cmp $0x20,%rbp | jne
cmp %rbx,%r12 | jne
```

## Method notes

- Worktree at 8519022, plain build, `ar x`, `objdump -dr --no-show-raw-insn -C`, split per function. Nothing committed; fixes were built in a throwaway copy under the session scratchpad.
- Conditional jumps counted by `j*` other than `jmp`. Panic stubs filtered from views after their addresses were listed; all are `panic_bounds_check` on the public-length checks above.

- **2026-12-20, CT39-SRC on phase-ctasm-ct39src (base phase-sc-ctasm 3efd0e2c), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source changes (CT39, small Rust edits so ct-asm accepts more roots): `sha256::load_block` and the `sha256_cat` tail copy read through one `slice_subrange` view; `hmac_sha256_core` first copies the key into a `[u8; 64]` block (loop to `klen = if long {0} else {key.len()}`); `mont::load_be64` reads through an 8-byte view; `aes::encrypt_rk` and `aes128_encrypt_block_work` take the block as `&[u8; 16]` (`aes128_encrypt_block` copies its slice into an array first); `aes::expand_key` fills a `&mut [u8; 176]` instead of returning 176 bytes. The previous digests commit also predates the bignum-to-mont refactor already on phase-sc-ctasm (`mont::{add_mod, sub_mod, sub4, eq4, is_zero4, select4, limbs_from_be}` and `p256::fe_to_be` are new symbols; `bignum::{limbs_from_be_n, limbs_to_be_n_into, neg_inv64, pad_be_into, pow2_mod}`, `ecdsa::reduce_n` and `mont::load_be64` are inlined away), so the shape lines below cover both. Shape lines, verbatim (the gate's `--update` listing):

```
F <crypto::p256::SpecPoint>::arrow_Affine_0 insns=6 jcc=0
F crypto::aes::aes128_encrypt_block insns=158 jcc=16
test %r8,%r8 | je
cmp $0x1,%r8 | je
cmp $0x2,%r8 | je
cmp $0x3,%r8 | je
cmp $0x4,%r8 | je
cmp $0x5,%r8 | je
cmp $0x6,%r8 | je
cmp $0x7,%r8 | je
cmp $0x8,%r8 | je
cmp $0x9,%r8 | je
cmp $0xa,%r8 | je
cmp $0xb,%r8 | je
cmp $0xc,%r8 | je
cmp $0xd,%r8 | je
cmp $0xe,%r8 | je
cmp $0xf,%r8 | je
F crypto::aes::aes128_encrypt_block_work insns=33 jcc=0
F crypto::aes::encrypt_rk insns=160 jcc=1
F crypto::aes::expand_key insns=174 jcc=18
test %rsi,%rsi | je
cmp $0x1,%rsi | je
cmp $0x2,%rsi | je
cmp $0x3,%rsi | je
cmp $0x4,%rsi | je
cmp $0x5,%rsi | je
cmp $0x6,%rsi | je
cmp $0x7,%rsi | je
cmp $0x8,%rsi | je
cmp $0x9,%rsi | je
cmp $0xa,%rsi | je
cmp $0xb,%rsi | je
cmp $0xc,%rsi | je
cmp $0xd,%rsi | je
cmp $0xe,%rsi | je
cmp $0xf,%rsi | je
cmp $0x2d,%r12 | je
F crypto::bignum::mont_mul_n insns=130 jcc=11
F crypto::bignum::select_n insns=83 jcc=5
F crypto::ecdsa::p256_ecdsa_sign insns=983 jcc=9
cmp $0x10,%r12 | jb
cmp %rax,%r15 | jne
dec %r12d | je
F crypto::gcm::aes128_gcm_open insns=97 jcc=5
test %r15,%r15 | je
test %r15,%r15 | je
F crypto::gcm::aes128_gcm_seal insns=86 jcc=2
add $0x10,%r14 | js
F crypto::gcm::gcm_tag_exec insns=267 jcc=5
F crypto::gcm::gctr_write insns=194 jcc=22
F crypto::gcm::gctr_write_vec insns=194 jcc=22
F crypto::gcm_sel::aes128_gcm_open_sel insns=632 jcc=16
F crypto::gcm_sel::aes128_gcm_seal_sel insns=417 jcc=38
cmp 0x68(%rsp),%rdi | jae
cmp 0x58(%rsp),%rdi | jae
cmp 0x58(%rsp),%rdi | jb
cmp %rdi,0x1b8(%rsp) | je
F crypto::hmac::hmac_sha256_core insns=148 jcc=12
cmp $0x41,%rdx | jb
test %rax,%rax | je
cmp $0x4,%rax | jae
cmp $0x20,%rax | jae
cmp $0x20,%rdx | je
cmp %rdx,%rax | je
test $0x1c,%al | je
cmp %rsi,%rdx | jne
cmp %rdx,%rax | jne
F crypto::mont::add_mod insns=70 jcc=0
F crypto::mont::eq4 insns=16 jcc=0
F crypto::mont::is_zero4 insns=12 jcc=0
F crypto::mont::limbs_from_be insns=107 jcc=7
cmp $0xfffffffffffffff7,%rax | ja
cmp %rdx,%r8 | ja
cmp $0xfffffffffffffff7,%r8 | ja
cmp %rdx,%rax | ja
cmp $0xfffffffffffffff7,%rax | ja
cmp %rdx,%r8 | ja
cmp $0xfffffffffffffff8,%rcx | jae
F crypto::mont::mont_mul insns=333 jcc=0
F crypto::mont::select4 insns=21 jcc=0
F crypto::mont::sub4 insns=36 jcc=0
F crypto::mont::sub_mod insns=65 jcc=0
F crypto::p256::fe_from_be insns=41 jcc=1
F crypto::p256::fe_to_be insns=100 jcc=0
F crypto::p256::point_add_ct insns=264 jcc=0
F crypto::p256::scalar_in_range insns=48 jcc=0
F crypto::p256::sec1_decode_exec insns=144 jcc=5
cmpl $0x1,0x48(%rsp) | jne
cmpb $0x0,0x98(%rsp) | je
F crypto::rsa::rsasp1 insns=811 jcc=63
sub %r12,%rcx | jae
test %rbp,%rbp | je
test %r12,%r12 | je
cmp $0x21,%r12 | jae
cmp %rax,%r12 | jne
cmp %r12,%r9 | jb
sub %r12,%rcx | jae
test %r12,%r12 | je
cmp $0x21,%r12 | jae
cmp %rax,%r12 | jne
cmp $0x201,%r12 | jae
cmp %r12,%rsi | jae
cmp $0xfffffffffffffe00,%rax | je
cmp %rdx,%r15 | jne
cmp %r12,%rdx | jae
cmp $0xfffffffffffffe00,%rbx | je
cmp %rcx,%r15 | jne
test %bl,%bl | je
test %rax,%rax | je
cmp %r12,0x1670(%rsp) | jne
cmpb $0x0,0x1c(%rsp) | jne
cmp $0x40,%rax | je
cmp $0x200,%rdi | jae
sub %r9,%rax | jb
cmp $0x20,%rdx | jae
cmp %r12,%rbp | je
cmp $0x41,%rax | je
cmp %r15,%rdx | je
cmp %r15,%rcx | jne
cmp $0x41,%rax | je
cmp %r15,%rdx | je
cmp %r15,%rcx | jne
cmp %r8,%rdx | jne
cmp %rdx,%rdi | je
cmp %rdx,%r9 | jne
F crypto::sha256::load_block insns=18 jcc=1
cmp %rdx,%rax | ja
F crypto::sha256::sha256_cat insns=237 jcc=9
cmp %r12,%r14 | jne
cmp %r12,%rcx | jb
cmp %r12,%rdx | jae
cmp %r12,%rdx | jae
cmp $0x80,%r12 | jae
cmp $0x37,%r12 | jbe
F verus_builtin::get_variant_field::<crypto::p256::SpecPoint, verus_builtin::int> insns=5 jcc=0
F verus_builtin::is_variant::<&crypto::p256::SpecPoint> insns=5 jcc=0
F verus_builtin::recommends::<[bool; 1]> insns=5 jcc=0
```

  Read (each symbol's dump in `target/ct-binary/ct-binary/dump`, every conditional jump with its flag producer and its target, every cmov/setcc, every indexed operand). Every jump below is on a public length, loop counter, or an existing `ct-declassify` result; every `setb`/`setne`/`sbb` is a carry or borrow captured into a register and consumed arithmetically (no branch on it); no memory operand is indexed by secret data (indices are loop counters or constants).
  - `sha256::load_block` (67/5 -> 18/1): one `lea 0x40(%rcx),%rax; cmp %rdx,%rax; ja` (off + 64 > src.len(), the `slice_subrange` bound; target is `slice_index_fail`), then four `movups` copies at `(%rsi,%rcx,1)` with a public offset. The four per-word bound checks and the `cmp $0x40,%r9; jne` word-loop exit are gone with the loop. Public.
  - `sha256::sha256_cat` (231/10 -> 237/9): the tail copy is now the fixed 64-iteration loop over the `tail` view: `cmp $0x40,%rdx; je` (counter 64), `cmp %r12,%rcx; jb`, `cmp %r12,%rdx; jae` x2 (counter against `r`, the tail length `msg.len() - 64*full`), `shr $0x6,%r14; je` and `cmp %r12,%r14; jne` (block loop counter against `msg.len()/64`), `cmp $0x80,%r12; jae` (the `buf[r]` bound, `panic_bounds_check`), `cmp $0x37,%r12; jbe` (r < 56 picks 64 or 128; the one `setae` is `r >= 0x38`, an input to `n`). All are on lengths of the message, which are public; the message bytes are only loaded and stored. The jumps after the old `%r13`/`%rbp` compares moved to `%r12` (register allocation).
  - `hmac::hmac_sha256_core` (111/7 -> 148/12): `cmp $0x41,%rdx; jb` is `key.len() > 64` (`long`); the pad loop's `cmp $0x40,%r14; je` and `cmp $0x1f,%r14; ja`/`jbe` are `j < 64` and `j < 32` on the counter; the `kb` copy loop adds `test %rax,%rax; je` (klen == 0), `cmp $0x4,%rax; jae`, `cmp $0x20,%rax; jae`, `test $0x1c,%al; je` and the `cmp %rsi,%rdx; jne` / `cmp %rdx,%rax; jne` / `cmp %rdx,%rax; je` / `cmp $0x20,%rdx; je` counter checks, which are LLVM's vectorised-copy trip-count tests on `klen`, a function of `key.len()` and `long` only. No cmov or setcc; the key bytes are only loaded with the loop counter as index and stored to `kb`, and the pad loop reads `kb[j]`/`kh[j]` at constant bounds.
  - `mont::limbs_from_be` (new, 107/7): seven `ja`/`jae` jumps, each `cmp $0xfffffffffffffff7,%r; ja` (off + 8 overflow) or `cmp %rdx,%r; ja` (off + 8 > b.len()) or `cmp $0xfffffffffffffff8,%rcx; jae`, every target a `slice_index_fail` panic; offsets and lengths are public. The 4 loads per limb are `bswap` of 8-byte `slice_subrange` views at those offsets.
  - `p256::fe_from_be` (69/1 -> 41/1): the one jump is `test %rax,%rax; je` on `ct::declassify::<u64>` of the borrow of x - p (the existing `ct: declassify x >= p` site, peer input, the function's public None outcome); the `inc`/`setne`/`sbb`/`adc` before it are the inlined `sub4` borrow chain (no branch). `limbs_from_be` is a call (`R_X86_64_PLT32`).
  - `p256::fe_to_be` (new, 100/0), `mont::{add_mod, sub_mod, sub4, eq4, is_zero4, select4}` (new, 0 jumps): straight-line limb arithmetic, `setb` carry captures consumed by `add`/`sbb`, no cmov selector on a secret, no indexed operand. `mont::mont_mul` (331 -> 333/0) and `p256::point_add_ct` (719 -> 264/0, its field ops now calls to `add_mod`, `sub_mod`, `mont_mul`, `mont_pow`, `sel_pt`) and `p256::scalar_in_range` (60 -> 48/0, now a call to `limbs_from_be`): no jump, setcc only as carry captures, no indexed operand.
  - `p256::sec1_decode_exec` (211 -> 144, 5 jumps unchanged): the two changed lines are stack offsets (`cmpl $0x1,0x48(%rsp)`, `cmpb $0x0,0x98(%rsp)`), the same flags as before: the 0x04 tag, the length 0x41, and the `fe_from_be` outcomes (declassified `Option`).
  - `ecdsa::p256_ecdsa_sign` (1123/30 -> 983/9): the 21 dropped jumps are the inlined `load_be64` and `reduce_n` copies' per-byte bound checks and `cmp $0x40/$0x1f` word loops, now `limbs_from_be`/`sub4` calls. The 9 left: `test %al,%al; je` after `declassify::<bool>` of `scalar_in_range`; `cmp $0x10,%r12; jb`, `cmp %rax,%r15; jne`, `cmp $0x20,%r9; jne` and the `panic_bounds_check` guard on the public message length (the `cmovb`/`cmovne` pair at 0x28b/0x29d computes the vector-copy trip count from `r12`); `dec %r12d; je` (the RFC 6979 retry counter, counting down from 4, public: the earlier record's `cmp $0x4,%ebx; je`); `test %al,%al; je` after `declassify` of k's range test; two `test %rax,%rax; jne` after `declassify::<u64>` of r == 0 and s == 0 (the existing retry decisions). Retry structure as in the 2026-11-23 record. No indexed operand but loop counters.
  - `rsa::rsasp1` (575/38 -> 811/63): `pad_be_into`, `limbs_from_be_n`, `neg_inv64` and `pow2_mod` are inlined into it (their symbols are gone from the digests), so their jumps appear here: per conversion a `sub %r,%rcx; jae`, `test`/`cmp $0x11`/`$0x21`/`$0x201`/`$0x200` length-class and trip-count checks on `nl`, `k` (public), `cmp $0x1ff,%rdi; ja` and `cmp $0xfffffffffffffe00,%r; je` index bounds (`panic_bounds_check`/`slice_index_fail` targets), `dec %rax; jne` and `cmp %rcx,%rdi; jne` copy-loop counters, `cmp $0x41,%rax; je` / `cmp $0x40,%rax; je` bounds on the limb count. `test %bl,%bl; je` at 0x719 tests a code-path constant (`bl` is `xor`ed to 0 on the `nl != 0` path and set to `1` on the `nl == 0` path, from `test %r15,%r15; je`); `test %rax,%rax; je` at 0x799 and `cmp %r12,0x1670(%rsp); jne` at 0xa31 compare the exponent bit-length / limb counter, public. The exponent loop is as in earlier records: 8 `pow_step_ct` calls and no jump between them (`nojcc-between` and `straight pow_step_ct` pass in the gate). The 21 cmov/setcc are the `min`/trip-count selects of those copies (`cmovae`, `cmovne`, `cmovb` on lengths) and borrow captures (`setb`) of the Montgomery constant computation; none is on key data.
  - `aes::aes128_encrypt_block` (23/0 -> 158/16): the entry now copies `block` into a `[u8; 16]` first, unrolled: sixteen `cmp $k,%r8; je` (k = 0..15) with `test %r8,%r8; je` for k = 0, i.e. `block.len() == k` reaching the `panic_bounds_check` stub, on the public length of the slice. The bytes are loaded and stored. `aes::aes128_encrypt_block_work` (23 -> 33/0): the key schedule now writes a caller array (`expand_key`'s out-param) and `encrypt_rk` takes `&[u8; 16]`: a `lea` and a call, no jump.
  - `aes::encrypt_rk` (300/17 -> 160/1): the 17 jumps were 16 block-length checks (`test %rcx,%rcx; je`, `cmp $k,%rcx; je`) and the round-loop exit; with the block a `&[u8; 16]` only `cmp $0xa0,%r13; jne` (the 10 rounds' 160-byte counter) remains. `aes::expand_key` (222 -> 174, 18 -> 18): the 16 key-length checks (`test %rsi,%rsi; je`, `cmp $k,%rsi; je`, now `%rsi`, was `%rdx`), `cmp $0x2d,%r12; je` (44 words), `test $0x3,%al; jne` (word index mod 4); `cmovne` picks the rcon update on that index; the 176-byte result tuple copy (`rep movs` through a stack temporary) is gone because the schedule is written through `rk`. All indices are the counter.
  - `gcm::{aes128_gcm_open, aes128_gcm_seal, gcm_tag_exec, gctr_write, gctr_write_vec}`, `gcm_sel::{aes128_gcm_open_sel, aes128_gcm_seal_sel}`, `bignum::{mont_mul_n, select_n}` (jump sets identical to the previous shape file except register names and stack offsets: `%r14` -> `%r15`, `%rbx` -> `%r14`, `0x60(%rsp)` -> `0x68(%rsp)`, `0x50` -> `0x58`, `0x1a8` -> `0x1b8`): the instruction count moves by the `expand_key` out-param (a 176-byte zeroed array before the call instead of a returned tuple) and by `encrypt_rk`'s `&[u8; 16]` argument (`gcm.rs` passes `&cb` for `cb.as_slice()`). Every jump is a payload-length, block-counter or overflow check (`add $0x10,%r14; js` is `pt.len() + 16` overflow); the indexed operands (`%rax,%rbx,1`, `%rsp,%rdx,1`, `%r12,%r15,1` etc.) are block/loop counters; `cmov`/`setcc` in `gcm_tag_exec` (5), `gctr_write` (4) and `gcm_sel` open (3) are, in `gcm_tag_exec`, the `1 << cl` partial-block masks built from the public tail length (`test $0x40,%cl; cmovne`, `test $0x1,%bl`), and in `gctr_write` and `gcm_sel` open, `min`/trip-count selects of public lengths and counters and a zero-pad byte select (`cmovb %esi,%edi`) whose condition is the public index against the public length; the selected byte is data, the condition is not.
  - `<crypto::p256::SpecPoint>::arrow_Affine_0` (5 -> 6 insns), `verus_builtin::{get_variant_field, is_variant, recommends}` (new, 5 insns, 0 jumps): ghost stubs (the 8-line Erase-mode template shape, no relocation names them from code).
  **Clean**: no branch, cmov selector or memory index on secret data outside the `ct-declassify:` rows; the changes are loop-bound and copy rewrites on public lengths plus the inlining of previously read bignum symbols. Timing: not re-run (sanity measurement only, step 4a).

- **2026-12-20, CT-SRC-2 on phase-ctasm-src2 (base phase-sc-ctasm 500732a3), rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** Source changes (CT39, Rust edits so ct-asm accepts more roots, no checker rule): a new out-of-line `bytes::byte_at(s, i)` (`s[i]`, `#[inline(never)]`) through which `copy_at`, the `sha256_cat` tail copy, `hmac_sha256_core`'s key copy, `ecdsa::cat97`'s `x` read and the EMSA-PSS XOR loop read their source octet (a copy loop around a call stays scalar: no vectorised copy with a min-chain trip count, no `i + 1` unrolled form); `copy_at` loops on the store index `k` behind a dead `at + src.len() > dst.len()` guard; `sha256_cat` writes the length octets at constant offsets per arm (64 or 128) with each arm compressing its own blocks; `sha256::load_block` adds a bounds-checked read of `src[off]`; `aes::encrypt_rk` runs rounds 1-9 as nine calls of the new `aes::full_round` with constant round numbers (no round loop); `rsa` stores the PS/DB separator at `db[ps_len & 511]`; `mont::{sub4, select4, is_zero4, eq4, add_mod, sub_mod}` are now `#[inline(never)]` (this edit's code-size changes let LLVM inline them into `point_add_ct`, where `select4`'s and `add_mod`'s masks became `cmovne`/`cmovns` on secret flags; out of line, as in the previous record, they are masks again). Shape lines, verbatim (the gate's `--update` listing):

```
F crypto::aes::encrypt_rk insns=107 jcc=0
F crypto::aes::full_round insns=113 jcc=0
F crypto::bytes::byte_at insns=9 jcc=1
F crypto::bytes::copy_at insns=32 jcc=2
or %cl,%al | jne
cmp %r12,%rbx | jne
F crypto::ecdsa::p256_ecdsa_sign insns=1096 jcc=21
cmp $0x20,%rbx | jne
cmp $0x40,%rbx | je
cmp $0x1f,%rbx | ja
cmp $0x40,%r14 | je
cmp $0x1f,%r14 | ja
cmp $0x20,%rbx | jne
cmp $0x40,%rbx | je
cmp $0x1f,%rbx | ja
cmp $0x40,%r14 | je
cmp $0x1f,%r14 | ja
cmp $0x40,%rbp | je
cmp $0x1f,%rbp | ja
cmp $0x40,%rbp | je
cmp $0x1f,%rbp | ja
cmp $0x40,%rbp | je
cmp $0x1f,%rbp | ja
F crypto::gcm::gctr_write insns=172 jcc=20
cmp %rax,%r15 | jae
cmp $0x4,%rcx | jae
cmp $0x10,%rcx | jae
cmp %rcx,%r14 | je
test $0xc,%r14b | je
cmp %rdx,%rcx | jne
cmp %rcx,%r14 | jne
or %al,%cl | jne
F crypto::hkdf::hkdf_expand_into insns=129 jcc=10
shr $0x5,%r13 | je
or %al,%cl | jne
cmp %r15,%rax | jae
cmp %r15,%rbp | jne
cmp $0x1,%r13 | jne
cmp 0x28(%rsp),%r14 | je
or %al,%cl | jne
cmp %r13,%r12 | jne
F crypto::hmac::hmac_sha256_core insns=129 jcc=7
cmp $0x40,%rbp | je
cmp %r12,%rbp | jae
cmp $0x41,%rbx | jb
cmp $0x1f,%rax | ja
cmp $0x1f,%rax | jbe
F crypto::mont::add_mod insns=41 jcc=0
F crypto::mont::limbs_from_be insns=23 jcc=1
F crypto::mont::select4 insns=20 jcc=0
F crypto::mont::sub4 insns=35 jcc=0
F crypto::mont::sub_mod insns=29 jcc=0
F crypto::p256::fe_from_be insns=31 jcc=1
F crypto::p256::point_add_ct insns=150 jcc=0
F crypto::p256::scalar_in_range insns=30 jcc=0
F crypto::p256::sec1_decode_exec insns=106 jcc=5
cmpl $0x1,(%rsp) | jne
cmpb $0x0,0x28(%rsp) | je
F crypto::rsa::rsa_pss_sign_inner_into insns=852 jcc=14
cmp $0x1f,%rax | ja
cmp %r15,%rbx | jne
or %dl,%cl | jne
cmp %r15,%rbx | jne
cmp %rax,%r14 | je
cmp $0xf,%rax | ja
cmp %rbx,%rbp | jne
cmp $0x200,%rbx | je
cmp %rbx,%rbp | jne
cmp $0x200,%rbx | ja
cmpq $0x1008,0xa0(%rsp) | jae
F crypto::rsa::rsasp1 insns=635 jcc=41
sub %r12,%rax | jae
or %al,%cl | jne
cmp %r15,%r14 | jne
cmp $0x1ff,%rcx | ja
cmp %r14,%r12 | jne
sub %r15,%rax | jae
or %al,%cl | jne
cmp %rbx,%r13 | jne
cmp $0x1ff,%rcx | ja
sub %r12,%rax | jae
or %al,%cl | jne
cmp %rbx,%rbp | jne
cmp $0x1ff,%rcx | ja
cmp %rax,0x1670(%rsp) | jne
sub %r13,%rdi | jb
cmp 0x1680(%rsp),%rax | jae
cmp %r14,%r13 | jne
F crypto::sha256::load_block insns=26 jcc=2
cmp %rdx,%rcx | jae
F crypto::sha256::sha256_cat insns=248 jcc=7
cmp $0x40,%r14 | je
cmp %r13,%r14 | jae
cmp $0x38,%r13 | jae
```

  Read (each symbol's dump in `target/ct-binary/ct-binary/fn`, every conditional jump with its flag producer, every cmov/setcc, every indexed operand). Every jump is on a public length, loop counter or an existing `ct-declassify` result; every `setb` is a carry or borrow captured into a register and consumed arithmetically; every `cmov` selects between public lengths; no memory operand is indexed by secret data.
  - `bytes::byte_at` (new, 9/1): `cmp %rsi,%rdx; jae` (i < s.len(), target `panic_bounds_check`), then `movzbl (%rdi,%rdx,1)`: public index, secret byte only loaded.
  - `bytes::copy_at` (45/5 -> 32/2): `lea (%r8,%rdx,1)`, `seta`/`setae` and `or %cl,%al; jne` are the dead guard `at + src.len() > dst.len()` (with its carry) on public lengths; the loop stores `(%r15,%r12,1)` at the counter `k` and exits on `cmp %r12,%rbx; jne` (k == end); the octet comes from a `byte_at` call.
  - `sha256::load_block` (18/1 -> 26/2): `cmp %rdx,%rcx; jae` (off < src.len(), the new `src[off]` read) and the existing `lea 0x40(%rcx),%rax; cmp %rdx,%rax; ja` (`slice_index_fail`); four `movups` at `(%rsi,%rcx,1)`, public offset.
  - `sha256::sha256_cat` (237/9 -> 248/7): `cmp $0x40,%rdx; jne` (prefix length 64), `shr $0x6,%r14; je` and `cmp %r13,%r14; jne` (block loop on `msg.len()/64`), `cmp $0x40,%r14; je` and `cmp %r13,%r14; jae` (the 64-iteration tail loop's counter and its guard against `r`, the tail length), `cmp $0x80,%r13; jae` (`buf[r]`, `panic_bounds_check`), `cmp $0x38,%r13; jae` (r >= 56 picks the two-block arm). All on message lengths; the tail octets come from `byte_at(msg, off + i)` and are stored at the counter `0x20(%rsp,%r14,1)`; the `setae` index of the previous shape is gone (constant offsets per arm).
  - `hmac::hmac_sha256_core` (148/12 -> 129/7): `cmp $0x40,%rdx; jbe` / `cmp $0x41,%rbx; jb` (`key.len() > 64`), the key copy's `cmp $0x40,%rbp; je` (counter 64) and `cmp %r12,%rbp; jae` (counter < klen) around a `byte_at` call and a store at the counter, the pad loop's `cmp $0x40,%rax; je`, `cmp $0x1f,%rax; ja`/`jbe` (j < 32). The vectorised key copy's trip-count tests are gone.
  - `hkdf::hkdf_expand_into` (199/19 -> 129/10): `shr $0x5,%r13; je` (n == 0), the two inlined `copy_at` guards (`seta`/`sete`/`setae`, `or; jne`) and loop exits (`cmp %r12,%r14; jne`, `cmp %r13,%r12; jne`), `cmp %r15,%rax; jae` (`buf[info.len() + 32]`), `cmovb`/`cmovae` (`min(len, 32)`, the block counter), `cmp $0x1,%r13; jne` and the block loop's counters: output length and `info.len()`, public.
  - `aes::encrypt_rk` (160/1 -> 107/0) and `aes::full_round` (new, 113/0): no jump; `encrypt_rk` is the initial AddRoundKey and ten calls (nine `full_round`, the last round's three helpers); `full_round` calls `sub_bytes_exec`, `shift_rows_exec`, `mix_columns_exec` and reads the round key at `(%r15,%r14,1)`, `%r14` = 16 * r with r a constant argument. The `cmp $0xa0,%r13; jne` round-loop exit is gone.
  - `ecdsa::p256_ecdsa_sign` (983/9 -> 1096/21): `test %al,%al; je` after `declassify::<bool>` of `scalar_in_range`; `cmp $0x20,%rbx; jne` x2 (the inlined `cat97` loops, counter 32, `x` read through `byte_at`, stores at the counter); ten `cmp $0x40,%r; je` / `cmp $0x1f,%r; ja` pairs (the inlined HMAC pad loops, counter 64 and j < 32, as in `hmac_sha256_core`); `cmp $0x4,%eax; je` (the RFC 6979 retry counter); `je` after `declassify` of k's range test and two `test %rax,%rax; jne` after `declassify::<u64>` of r == 0 and s == 0 (the existing retry decisions). No cmov; indexed operands are the counters.
  - `rsa::rsa_pss_sign_inner_into` (651/81 -> 852/14): the inlined `copy_at` guards (`cmp $0x201`, `setae`, `or; jne`), loop exits on counters (`cmp %r15,%rbx; jne`, `cmp %rbx,%rbp; jne`), `cmp $0x1f,%rax; ja` and `cmp $0xf,%rax; ja` (copy and MGF1 counters), `test %r14,%r14; je` / `cmp %rax,%r14; je` (salt length), `cmp $0x201,%rbp; jae`, `cmp $0x200,%rbx; je`/`ja` (the XOR loop's bound on `em_len - 33`, `panic_bounds_check`), `cmpq $0x1008,0xa0(%rsp); jae` (`em_bits` range); the `db[ps_len & 511]` store at `0x308(%rsp,%rax,1)` (masked public index); H's 32 octets unrolled as `byte_at` calls stored at `0xa7..0xc6(%rsp,%r13,1)`, `%r13` = em_len - 33, public. The 67 dropped jumps are the vectorised copies' trip-count tests.
  - `rsa::rsasp1` (811/63 -> 635/41): the conversion copies' bounds and loop counters (`sub; jae`, `cmp $0x201; setae`, `test; sete`, `or; jne`, `cmp $0x1ff; ja`, `cmp $0xfffffffffffffe00; je`, `cmp $0x41`/`$0x40; je`), `setb` carry captures in the limb additions (`add 0x430(%rsp,%rax,8)`, the limb counter as index), `cmp %rax,0x1670(%rsp); jne` and `cmp 0x1680(%rsp),%rax; jae` (exponent bit length, limb counter), `sub %r13,%rdi; jb`. Exponent loop as in earlier records (`nojcc-between` and `straight pow_step_ct` pass in the gate).
  - `gcm::gctr_write` (194/22 -> 172/20): the eight `cmp $k,%rdx; je` block-length checks (k = 0..8, `panic_bounds_check`), the payload loop's length/counter tests and its `cmovae` (`min(rem, 16)`), the inlined `copy_at` guard (`seta`/`setae`, `or; jne`) and counter exit; keystream XOR at `0x30(%rsp,%rdx,1)` / `(%rax,%rdx,1)`, counter indices.
  - `mont::{add_mod (70 -> 41), sub_mod (65 -> 29), select4 (21 -> 20), sub4 (36 -> 35)}`, `p256::{fe_from_be (41 -> 31, its one `test %rax,%rax; je` after `declassify::<u64>` of the x >= p borrow), point_add_ct (264 -> 150/0, its field ops calls), scalar_in_range (48 -> 30/0), sec1_decode_exec (144 -> 106, 5 jumps unchanged: length 0x41, tag 0x04, the declassified `fe_from_be` outcomes)}`, `mont::{mont_mul (333 -> 331/0), limbs_from_be (107/7 -> 23/1: `cmp %rdx,%rax; ja`, off + 32 > b.len(), then four 8-byte loads at `(%rsi,%rcx,1)`)}`: no cmov, `setb` only as carry captures; `fe_to_be`'s symbol is gone (inlined; it was straight-line limb code, 100/0). `<crypto::p256::SpecPoint>::arrow_Affine_0` (6 -> 5) and the three `verus_builtin` stubs (gone): ghost stubs.
  **Clean**: no branch, cmov selector or memory index on secret data outside the `ct-declassify:` rows. Timing: not re-run (sanity measurement only, step 4a).

- **2026-12-20, CT-SRC-2 follow-up on phase-ctasm-src2: AES round unroll reverted, rustc 1.98.1, GNU objdump 2.46.1-1.fc44.** `aes::encrypt_rk` is back to its base source (the round loop; `full_round` is gone): the unroll cleared `quic::hp::hp_mask` but let ct-front's analysis of `quic::pkt_ct::seal_ct_into` past its old stop into an out-of-memory abort (docs/rca/2026-12-20-ctfront-oom-past-stop.md). The smaller crate shifts LLVM's codegen-unit split, so several `mont`/`p256` symbols change shape with no source change. New shape lines, verbatim:

```
F <crypto::p256::SpecPoint>::arrow_Affine_0 insns=6 jcc=0
F crypto::aes::encrypt_rk insns=160 jcc=1
cmp $0xa0,%r13 | jne
F crypto::ecdsa::p256_ecdsa_sign insns=1095 jcc=21
test %al,%al | je
cmp $0x20,%rbx | jne
cmp $0x40,%rbx | je
cmp $0x1f,%rbx | ja
cmp $0x40,%r14 | je
cmp $0x1f,%r14 | ja
cmp $0x20,%rbx | jne
cmp $0x40,%rbx | je
cmp $0x1f,%rbx | ja
cmp $0x40,%r14 | je
cmp $0x1f,%r14 | ja
cmp $0x4,%eax | je
cmp $0x40,%r12 | je
cmp $0x1f,%r12 | ja
cmp $0x40,%r12 | je
cmp $0x1f,%r12 | ja
cmp $0x40,%r12 | je
cmp $0x1f,%r12 | ja
test %al,%al | je
test %rax,%rax | jne
test %rax,%rax | jne
F crypto::mont::add_mod insns=42 jcc=0
F crypto::mont::limbs_from_be insns=107 jcc=7
cmp $0xfffffffffffffff7,%rax | ja
cmp %rdx,%r8 | ja
cmp $0xfffffffffffffff7,%r8 | ja
cmp %rdx,%rax | ja
cmp $0xfffffffffffffff7,%rax | ja
cmp %rdx,%r8 | ja
cmp $0xfffffffffffffff8,%rcx | jae
F crypto::mont::mont_mul insns=333 jcc=0
F crypto::mont::select4 insns=21 jcc=0
F crypto::mont::sub4 insns=36 jcc=0
F crypto::mont::sub_mod insns=33 jcc=0
F crypto::p256::fe_to_be insns=100 jcc=0
F crypto::p256::point_add_ct insns=240 jcc=0
F crypto::p256::scalar_in_range insns=31 jcc=0
F crypto::p256::sec1_decode_exec insns=136 jcc=5
cmp $0x41,%rdx | jne
cmpb $0x4,(%rsi) | jne
cmpl $0x1,0x48(%rsp) | jne
cmpb $0x0,0x98(%rsp) | je
test %al,%al | je
F verus_builtin::get_variant_field::<crypto::p256::SpecPoint, verus_builtin::int> insns=5 jcc=0
F verus_builtin::is_variant::<&crypto::p256::SpecPoint> insns=5 jcc=0
F verus_builtin::recommends::<[bool; 1]> insns=5 jcc=0
```

  Read of each changed symbol (objdump -dr of the ct-binary build):
  - `aes::encrypt_rk` (107/0 -> 160/1): the base shape recorded above (2026-12-19): the ten-round loop, its one exit `cmp $0xa0,%r13; jne` on the round-key offset counter (public, fixed trip); no cmov, no setcc, no indexed access by a secret.
  - `aes::full_round`: removed.
  - `ecdsa::p256_ecdsa_sign` (1096/21 -> 1095/21): the same 21 jumps with the `sha256_cat` length/prefix compares now on `%r12` instead of `%rbp` (register allocation only): `cmp $0x40; je` / `cmp $0x1f; ja` are the public message-length and counter tests, `test %al,%al; je` and `test %rax,%rax; jne` follow `declassify` calls; no cmov.
  - `mont::{add_mod (41 -> 42), sub_mod (29 -> 33), select4 (20 -> 21), sub4 (35 -> 36), mont_mul (331 -> 333)}`: no jump and no cmov; `add_mod`/`sub_mod` call `sub4` and `select4` (still out of line), the setcc in `sub4`/`add_mod`/`mont_mul` are carry/borrow captures (`setb`) fed into masks; the deltas are spill/reload differences.
  - `mont::limbs_from_be` (23/1 -> 107/7) and `p256::fe_to_be` (new in the shape list, 100/0): the shapes recorded in an earlier record; `limbs_from_be`'s seven jumps are the inlined slice bounds on public lengths (`cmp $-9`/`$-8` overflow guards and `cmp %rdx,%r8; ja` against `src.len()`, all to `slice_index_fail`/`panic_bounds_check`); `fe_to_be` is straight-line limb stores.
  - `p256::point_add_ct` (150 -> 240, 0 jumps): calls `mont_mul` x4, `mont_pow`, `add_mod` x4, `sub_mod` x7, `select4` x2, `eq4`, `is_zero4` and `sel_pt` x2, with more of the field arithmetic's moves inlined; no jcc, no cmov, no setcc, no indexed memory access.
  - `p256::scalar_in_range` (30 -> 31, 0 jumps; its one `sete` makes the returned bool, no branch) and `p256::sec1_decode_exec` (106 -> 136, 5 jumps; one `sete` builds a flag value, no branch): `sec1_decode_exec`'s jumps are the public `len == 65` and `in[0] == 4` tests, and two declassified flags read from stack slots at new offsets (`cmpl $0x1,0x48(%rsp)`, `cmpb $0x0,0x98(%rsp)`; were `(%rsp)` and `0x28(%rsp)`), plus `test %al,%al; je` after `declassify::<bool>`; no cmov.
  - `<SpecPoint>::arrow_Affine_0` (5 -> 6) and the three `verus_builtin` ghost helpers (5/0 each, recorded earlier): spec-only stubs, never called by exec code.
  Verdict: clean. No new conditional jump on a secret, no cmov, no secret-indexed access.
