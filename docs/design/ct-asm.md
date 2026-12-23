# CT-ASM: a verified constant-time checker for the shipped machine code

Status: design (CT-ASM phase 1, 2026-12-09). Nothing here is in force yet. Phase `ctasm` on the roadmap owns the
implementation; carryover `sc-ct-asm` tracks it. Interfaces: `crates/ctasm` (stubs). Plan:
`2026-12-09-ct-asm.md` (roadmap row `ctasm`).

## 1. Why

`ct-check` proves constant time over MIR (`ctmir::pipeline::pipeline`, `report_sound`). It cannot see codegen. On
phase-sc, LLVM lowered P-256's masked select `sel_pt`, once inlined into the ladder, into `bt %rax,%r12; setb %al;
jae`, where `%r12` holds a byte of the secret scalar. The result was one branch per scalar bit in `scalar_mult_ct`
(docs/rca/2026-12-09-scalar-bit-branch.md, on phase-sc-aeadcost). The binary regime of the time (`scripts/ct-binary.sh`)
gave no warning:
- its digests detect change, not leaks;
- its structural rules pinned other functions;
- the audit record's jump count was typed by hand and wrong.

The bug is still in the build measured below (§2.5). The owner judged that regime too brittle. CT-ASM replaces it
with a checker written and proved in Verus that reads the linked executable. Its theorem states constant time for the
machine code that ships.

## 2. Measurement (phase-sc 38e02b07)

Build: `scripts/ct-binary.sh` (the shipped invocation, `scripts/ct-lib.sh` `shipped`). It writes
`target/ct-binary/release/server`, the one ELF executable today (PIE, dynamically linked against libc.so.6 and
libgcc_s, not stripped, sha256 `2058ec56...edd6d`). Every measurement script was a throwaway Python read of `objdump`
and `readelf` output. None of it is in any guarantee path.

### 2.1 The 39 manifest roots in the linked executable (census of 2026-12-13; `tools/ct-driver/manifest*.txt` has today's)

There are 14 crypto roots (`tools/ct-driver/manifest.txt`) and 25 glue roots (`manifest-parsers.txt`).

| Class | Roots | Evidence |
|---|---|---|
| Present, `GLOBAL DEFAULT FUNC` (14) | `aes128_encrypt_block`, `sha256`, `sha256_block`, `hmac_sha256`, `hkdf_extract`, `hkdf_expand`, `p256_public_key`, `p256_ecdh`, `p256_ecdsa_sign`, `tls::hkdf_label::hkdf_expand_label`, `quictls::keys::packet_keys`, `quic::pkt_ct::seal_ct`, `open_ct`, `quic::cid::reset_scan` | symtab of `server` |
| Present, `LOCAL` (1) | `tls::hs_exec::ct_eq32` (a private fn: internal linkage, ABI open to LLVM's rewrites) | symtab |
| Inlined into callers (10) | `rsa_pss_sign_inner` (pub(crate), into `rsa_pss_sha256_sign`, a non-root); `tls::schedule::{handshake_secrets, master_secret, app_secrets, finished_key, verify_data}` and `derive_secret` (into the TLS state machine, non-root code); `quictls::keys::initial_keys`, `quic::pn::pn_len_sel`, `quic::route::ct_eq_token`, `siphash24_16` | defined `T` in their crate's `.rcgu.o` (or not at all) with no external reference; absent from `server` |
| Dead in `server` (4) | `aes128_gcm_seal`, `aes128_gcm_open` (quic calls `gcm_sel`), `token_key` (its quic caller is dead) | `U` in quic's unit, absent from `server` |
| Not linked (10) | every `shell::load::*` root (shell ships at the cutover, tr-66) | no shell code in `server` |

So 10 roots hold secret code merged into non-root functions. Neither ct-check's MIR theorem nor any binary check
covers that code as compiled. CT-ASM requires every root to be out of line (CTASM-R11).

### 2.2 The closure

The closure is computed by recursive descent from the 15 present roots: direct `call`/`jmp`, and `call *disp(%rip)`
through GOT slots, resolved by `.rela.dyn`. Calls into the panic and allocator paths are cut. The result is 46
functions and 10,093 instructions with padding (`int3`) dropped.
- 110 calls go through GOT slots. All but the libc imports carry `R_X86_64_RELATIVE` relocations to functions in
  the image. Some are hoisted into registers: `seal_ct` does `mov GOT(%rip),%r12 ... call *%r12`. The domain
  therefore needs code-pointer constants (CTASM-R8).
- libc imports reached on completing paths:
  - `memcpy`, from 9 roots (`sha256::compress` copies 256 bytes of message schedule with
    `mov $0x100,%edx; call *memcpy@GOT`);
  - the allocator (`__rust_alloc[_zeroed]`, `__rust_dealloc`, `RawVec::grow_one`), from 5 roots (`hkdf_expand`,
    `hkdf_expand_label`, `packet_keys`, `seal_ct`, `open_ct`).

  See CTASM-R9, R17 and R18.
- None: `div`/`idiv`, VEX/EVEX encodings, jump tables, stack realignment, `alloca`.
- Present: SSE2 only, about 900 instructions, from LLVM's vectorisation of byte loops and the `pmovmskb` compares in
  `ct_eq32`, `tag_is` and `reset_scan`.

### 2.3 Opcode census (the decoder subset)

The closure holds 242 (prefix, opcode, REX.W, ModRM class) groups. Prefixes: `66` (SSE and 16-bit), `f2`/`f3` (SSE
moves and `pshuflw`/`pshufhw`), `2e`/`66` runs (only in multi-byte `nopw`). Opcodes, one-byte map:

`00 01 03 04 08 09 0a 0b 11 13 19 20-25 29 2b 30-35 39 3b 3d 50-5f 72-77 79 80 81 83 84 85 88 89 8b 8d 90 a8 b0
b5-bf c0 c1 c3 c6 c7 d0 d1 d3 e8 e9 eb f6 f7 ff`

Two-byte map (`0f xx`):

`0b 10 11 1f 28 29 42-45 47 49 57 60-62 64 67 68 6a 6c 6e 6f 70-74 7e 7f 82-89 92-95 99 a3 a4 a5 ac af b6 b7 c4
c8-ca ce d6 d7 db df eb ef fc`

ModRM classes: register, `[base+disp]`, SIB with index (`(%rsp,%rcx,4)` 126 times), RIP-relative. The decoder
groups of the plan follow this split:

| Group | Opcodes |
|---|---|
| ALU | `00`-`3d`, `80`/`81`/`83`, `84`/`85`/`a8` |
| moves | `88`-`8d`, `b0`-`bf`, `c6`/`c7`, `0fb6`/`0fb7` |
| control | `50`-`5f`, `e8`/`e9`/`eb`, `7x`, `0f8x`, `ff /2 /4`, `c3`, `0f0b`, `90`, `0f1f` |
| shifts | `c0`/`c1`/`d0`/`d1`/`d3`, `0fa4`/`0fa5`/`0fac` |
| `f6`/`f7`, `0faf` | `test`/`not`/`neg`/`mul`/`imul`; never `div` |
| flags users | `0f4x` cmov, `0f9x` setcc, `0fa3` bt, `0fc8+` bswap |
| SSE2 | the `0f1x`-`0ffc` rows |

The in-binary `memcpy` of CTASM-R18 adds `f3 a4`/`f3 48 a5`/`f3 aa`/`f3 48 ab` (`rep movs`/`rep stos`). Anything
outside the subset is rejected (CTASM-R2). A new opcode in a later build fails closed and is added by a decoder
task.

### 2.4 Root signatures

Every present root takes only:
- `&[u8]` (a pointer and length pair);
- `&[u8; N]` or `&mut [u32; 8]` (one pointer to a fixed size);
- `&PacketKeys` (a fixed-size struct of arrays);
- integers (`usize`, `u64`, `u8`);
- `Ghost<_>` (zero-sized).

They return arrays, tuples or `Vec`s through an sret pointer, or scalars in `rax`. Labels are per parameter
(`#[ct::secret(..)]`). The `checked` lines of `expected-labels*.txt` show the inferred ones.

### 2.5 The live fixture

`scalar_mult_ct` at `0x875b0` (499 bytes) holds `49 0f a3 c4` (`bt %rax,%r12`) at `0x87738`, `setb %al`, then
`0f 83 0b ff ff ff` (`jae 0x87650`). Its bytes are saved in `tools/ct-fixtures/asm/scalar_mult_ct-38e02b07.hex` as
the must-fail gate demo. AEAD-COST's fix (phase-sc-aeadcost) makes the accept side.

## 3. Prior art

| Tool | What it checks, and how | What CT-ASM takes |
|---|---|---|
| ct-verif (Almeida, Barbosa, Barthe, Dupressoir, Emmi; USENIX Sec 2016) | LLVM IR. It reduces constant time to safety of a product program, then proves that with Boogie. The leakage model: branch conditions, memory addresses, operands of variable-time ops. Pointer values are public inputs. libc calls are stubbed by hand. | The leakage model and the treatment of pointers as public inputs (H5). Not the stubs: CTASM-R9 rejects imports. |
| Binsec/Rel (Daniel, Bardin, Rezk; S&P 2020) | x86 binaries, relational symbolic execution with SMT. Flat memory, no alias assumptions. Bounded: loops are unrolled up to a depth, so it is bug finding, not proof. | Binaries as the object of the claim, flat memory, relational statement. Not the bounded exploration: CT-ASM proves every path. |
| CT-Wasm (Watt, Renner, Gleissenthall, Stefan, Disselkoen, Stefan; POPL 2019) | A type system on Wasm with secret types: no secret branch, no secret address, no secret-dependent variable-time op. Mechanised soundness (Isabelle). | The shape of the theorem: a local judgement checked per instruction, soundness proved once as noninterference of the leakage trace. |
| Jasmin CT (Barthe et al., CCS 2021 "Structured leakage and applications to cryptographic constant-time and cost") | A type system on Jasmin source, carried to assembly by the certified compiler. Safety is checked separately (Jasmin's safety checker), and CT soundness assumes it. | Splitting safety (here: view safety, checked by the same analysis, CTASM-R3) from the CT judgement. |
| CompCert-CT (Barthe, Blazy, Grégoire, Hutin, Laporte, Pichardie, Trieu; POPL 2020) | Proves that a CT-preserving compiler keeps source CT. | The rejected route: proving rustc/LLVM preserve CT is out of reach, which is why CT-ASM checks the output instead. |
| RockSalt (Morrisett, Tan, Tassarotti, Tristan, Gan; PLDI 2012) | A verified x86 decoder from a grammar specification, for the NaCl checker. | Decoder specification as an encoding grammar per SDM table row, with a proved decoder and proved unambiguity (CTASM-R2). |
| Value-set analysis (Balakrishnan, Reps; CC 2004) and pentagons (Logozzo, Fähndrich; SAC 2008) | Binary analysis over memory regions with per-region offset ranges; intervals plus strict upper bounds `x < y` for array-bound facts. | The value domain (CTASM-R6). |
| valgrind/ct-grind (Langley 2010), dudect (Reparaz, Balasch, Verbauwhede; DATE 2017) | Dynamic: secret memory marked undefined and branches on it reported (ct-grind); timing distributions compared under Welch's t-test (dudect). Neither is a proof. | Sanity baselines only. The repo's dudect tests (`crates/crypto/tests/dudect.rs`) stay as such. |

## 4. Architecture

```
server (ELF bytes) ─┐
mir-<crate>.json ───┼─> ctasm::pipeline::asm_pipeline ─> report (asm-root <path> ok stack=<n> | absent | reject ..)
manifests ──────────┘         (verified; ensures asm_report_sound)
```

- Input channel: the existing `ct-front` binary gains one mode, `asm=<elf>`, which reads the files and calls
  `ctasm::pipeline::asm_pipeline` once, through `ctasm::front` (ctmir's verified `Front` main, `asm=<elf>,<manifest>,..
  <dump> <out> <dump>..`; CTASM-R15). No new I/O shell is added. The dump and manifests are the ones
  ct-check already reads.
- `ctasm` depends on `ctmir`. It reuses `ctmir::json::parse`, `ctmir::schema::decode` and
  `ctmir::policy::parse_manifests`, so a root's labels in the ctasm theorem are `ctmir::pipeline::declared(m, pol,
  i)`: the same spec fn ct-check's `root_ok` uses. The label correspondence is proved, not compared by a script
  (CTASM-R12).
- Stages, each a module of `crates/ctasm`:
  1. `elf`: ELF64 image, symbols and dynamic relocations;
  2. `decode`: one instruction at an address;
  3. `seed`: a root's entry facts from labels and ABI;
  4. `infer`: the abstract states, by a fixpoint with fuel;
  5. `judge`: the verified certificate check;
  6. `pipeline`: the report and its ensures.

## 5. Machine model (spec; the claim's statement)

These modules are trusted specs under premise (v), "specs as the claim's statement". Each is a transcription of the
Intel SDM (decoding and semantics) or of the ELF gABI and x86-64 psABI (image and calling convention). They are
small and cite their tables.

### 5.1 Image (`ctasm::elf`)

`elf_image(bytes, img)` relates the file to an `Image`:
- loadable segments (vaddr, file bytes, zero fill, R/W/X);
- `STT_FUNC` symbols with value, size, binding and visibility;
- dynamic relocations: `RELATIVE`, `GLOB_DAT`, `JUMP_SLOT`, `IRELATIVE`;
- the `PT_GNU_RELRO` range.

The loaded memory at base `b` is the segments with `RELATIVE` relocations applied (`b + addend`). This is what P-OS
2 ("the loader maps the binary as built") gives. Import slots (`GLOB_DAT`, `JUMP_SLOT`) hold unknown external
addresses.

### 5.2 Decoding (`ctasm::decode`)

The spec is a relation `encodes(i: Instr, bs: Seq<u8>)` written forward, one SDM table row per clause, for the
subset of §2.3 (CTASM-R2). The exec decoder ensures `encodes(i, code[pc..pc+len])`. A proved lemma `lemma_unambiguous`
states that two encodings that are prefixes of the same bytes are the same instruction and length. So whatever the
CPU decodes at `pc`, if it is in the subset, is `i`. Reviewing the spec means reading each clause against its SDM row.

Byte registers (SDM Vol. 2 §2.2.1.2, Table 3-1): with a REX prefix, byte register numbers 4-7 are `spl`/`bpl`/`sil`/
`dil` (`Opnd::Reg`); without one they are the legacy high bytes `ah`/`ch`/`dh`/`bh`, bits 8-15 of rax/rcx/rdx/rbx
(`Opnd::RegH`, COORD-CT11). The rows LLVM emits them in, `mov r/m8, r8`/`mov r8, r/m8` (88/8A) and `movzx`/`movsx
r, r/m8` (0F B6/BE), decode them (`decode_ops::mrm_h`); every other byte row still refuses them (`byte_reg_ok`), so a
new use fails closed. `sem` reads and writes bits 8-15 (`merge_gprh`), and the judge moves taint lane 1 (`hi_byte`,
`merge_h`).

### 5.3 State and step (`ctasm::sem`)

The state:
- `rip`;
- 16 GPRs (`u64`);
- 16 XMM registers (`u128`);
- the six status flags, each `Option<bool>`, where `None` means architecturally undefined;
- memory as `Map<u64, u8>` with a writable set.

`step(img, s)` returns `Next(s', leak)`, `Halt(leak)` or `Fault`. `Fault` covers an access outside the mapped or
writable set, an undecodable `pc`, and an instruction outside the modelled set. The semantics are the SDM's for each
modelled instruction, with these choices:
- An undefined flag result is `None`. A branch, `cmov`, `setcc`, `adc` or `sbb` that reads a `None` flag is
  `Fault`. The checker never reads a flag it cannot prove defined (CTASM-R22).
- A `call` to a terminal entry point (CTASM-R10) is `Halt`.
- A `call` to an import slot is `Fault`: the model does not run code outside the image (CTASM-R9).
- `rep movs`/`rep stos` are one step over `rcx` elements.

A root run, `run_root(img, s0, n)`, takes at most `n` steps from `s0`. It stops as `Returned` when `rip` equals the
entry's return address and `rsp` equals the entry's `rsp + 8`. It may also end as `Halted` or `Faulted`. Before
either of those, it emits the trace of its leaks.

### 5.4 Leakage (`ctasm::leak`, `ctasm::doit`)

Each step emits:
- `Pc(rip)`, so every branch, call target and return target leaks;
- `Rd(addr, width)` and `Wr(addr, width)` for every memory access, as raw addresses, including stack pushes and
  pops, and `rep` ranges as `(start, count, width)`;
- `Vt(op, operands)` for an instruction not on Intel's DOIT list (Data Operand Independent Timing) and its
  data operands. In the measured subset that covers no instruction once `div` is absent. A secret operand to one
  fails, by construction of the judgement. A `jcc`'s data operand is its direction (taken or not), so a branch whose
  target is its fall-through still leaks the direction the predictor sees (docs/rca/2026-12-18-ctasm-stmt-jcc-direction.md).
- `Declass(v)` at a declassify shim's call (CTASM-R13).

DOIT is Intel's published list of instructions whose latency does not depend on data operands. On Ice Lake and
later cores (the Core Ultra 7 258V included), the list holds only while DOITM (`IA32_UARCH_MISC_CTL[0]`) is set, and
Linux does not set it by default. That caveat stays in P-CPU. CT-ASM claims nothing about it.

## 6. The judgement (`ctasm::taint`, `ctasm::judge`)

### 6.1 Abstract state

The abstract state at each `pc` holds:
- per GPR, an `AbsVal`: 8 byte lanes, each `Pub` or `Sec`, plus a `Kind` and a `Range`;
- per flag, `Pub`, `Sec` or `Undef`;
- per XMM register, 16 byte lanes, `Pub` or `Sec`;
- per memory region, a list of `(offset range, Pub | Sec)` intervals.

Taint granularity is the byte lane (CTASM-R5). That way the public low byte of a `u8` argument stays public while
its upper bytes, the caller's garbage, are secret, and `movzbl`, `punpck*` and `pmovmskb` move lanes exactly.

`Kind` is one of:
- `Num`;
- `Ptr(Region)`, where a region is a root view `k`, the stack (offsets from the root's entry `rsp`), or the image
  (offsets from load base `b`);
- `Code(a)`, a code address, from `lea` of a function or a load from a RELRO GOT slot with a `RELATIVE` relocation;
- `RetAddr(d)`, the return address of call depth `d`.

`Range` is an interval `[lo, hi]` plus at most one strict upper bound `x < sym + c` against an entry symbol (a
public length argument): pentagons (CTASM-R6). The bound comes from a `cmp`/`jcc` pair such as the bounds checks that
guard every `panic_bounds_check` (117 of them in the closure).

### 6.2 What `ok_at(pc)` demands

At each reachable `pc`, with `i = decode(pc)` and `A = cert[pc]`:
1. **Control.**
   - A `jcc`, `cmov` or `setcc` reads only `Pub` flags. A `cmov` or `setcc` on a `Sec` flag is allowed: it is DOIT
     and leaks nothing, so its result lanes go `Sec`.
   - An indirect `call`/`jmp` target is `Pub` and of kind `Code(a)`.
   - A `ret` pops a `RetAddr(d)`.
2. **Memory.**
   - Every address is `Pub`, of kind `Ptr(r)`.
   - Its range plus width lies inside region `r`: a view's `[0, len)`, the stack's `[-depth, 8 + 8·stack_args)`, or
     a readable image segment.
   - A write goes to a writable view or the stack, never to the image. This is view safety, checked, not assumed
     (CTASM-R3).
3. **Variable time.** A non-DOIT instruction's data operands are `Pub`.
4. **Successors.** For each successor `pc'`, the transfer `post(i, A)` is below `cert[pc']`. Ordering: `Pub ≤ Sec`,
   ranges by inclusion, kinds equal or `Num` widened from nothing else, region intervals pointwise. The successors
   are both edges of a `jcc`, refined by its flags' known comparison; the return point of a `call` after the
   callee's summary (§8); none after `Halt`.
5. **Entry.** `seed_state(seed) ≤ cert[entry]`.

`cert_ok(img, root, seed, cert)` is `ok_at` at every `pc` reachable from the entry through `cert`'s own edges, plus
the entry condition.

### 6.3 Certificate, inference and fuel (CTASM-R7)

`infer` is exec Verus code. It computes `cert` by a worklist fixpoint:
- join at merge points;
- widen ranges at loop heads after 3 visits, to the nearest guard bound;
- per-call re-analysis (§8).

All of this is bounded by an explicit fuel. Running out is `Err(fuel)`, never an accept.

`infer`'s correctness is not proved. `judge::check_cert`, which is verified, re-validates `cert_ok` locally per
instruction. The soundness proof is about `check_cert` alone. That keeps the heuristics (widening points, join
order) free to change without touching a proof.

### 6.4 As built (Task B1, 2026-12-13)

The spec is `judge::cert_ok` over `judge_post::post` (`judge_mem`, `judge_ctl`, `judge_sse`), `taint_ops::le` and
`judge::seed_state`. Where it departs from 6.1-6.3:
- **Stack slots.** The state carries 8-byte stack slots with a full `AbsVal` (kind and range), so spilled pointers,
  callee-saved registers and return addresses keep their kinds. `call` pushes `Code(next)`; `ret` pops a public code
  address, or the root's `RetAddr(0)` at stack offset 0 (the root returns). Only depth-0 `RetAddr` exists.
- **Several entries per pc.** A callee reached from two call sites has one entry per return address; a successor
  must be below some entry at its pc. The certificate is context-sensitive like `infer`.
- **Flag origin.** The state records the `cmp r, r/imm` or `test r, r` that set the flags (`CmpFact`); a `jcc` on
  those flags refines the unsigned ranges and pentagon bounds of both edges. Any other instruction but `jcc`, `jmp`
  and `nop` clears it.
- **Declassify.** No shim-body check: the step emits `Declass(rdi)`, so either the traces part there (allowed) or
  `rdi` agrees, and the shim is entered with `rdi` public and analysed like any callee.
- **Ranges.** A number's range bounds its unsigned value, a pointer's its offset (modulo 2^64); the pentagon bound
  `x < len_k + c` reads a view's length, which the seed gives as `len < len_k + 1`.
  A sum keeps a bound: a point summand shifts the other's `lt`, also when the point has no `lt` of its own and the
  other does (LOADER2: b64_dec_into's `-2(%rax,%r8)`, `rax` a view's start; `judge_mem::add_range`, witness
  `add_range_point_lt`).
- **Memory claims.** A region's public intervals claim agreement of their bytes inside the region; secret intervals
  claim nothing. `le` compares claims pointwise, so intervals need not be disjoint or merged.
- **Entry facts** (ruling 2026-12-13, Task B1b): `seed::entry_ok` states that every mapped address lies in the lower
  canonical half (< 2^47: P-CPU's canonical addressing and the narrowed OS role), that the load bias is a multiple of
  4096 (page-granular mapping, P-OS 2), and H2's stack by offsets from `rsp`. `lemma_view_no_wrap` (E1)
  and `lemma_stack_no_wrap` (E2) derive what the memory rule reads; the aligned SSE rule reads the bias's alignment itself.
- **`rsp` public at every entry** (Task B3a, 2026-12-13). `run_root` stops on `rsp`'s value (`rsp == rsp0 + 8` at
  `rip == ret`), so two runs whose `rsp` differed could stop at different steps: a cert with a secret `rsp` at a pc
  equal to `ret - b` would pass B1's rules and break lockstep. `post` refuses any state whose `rsp` has a secret lane.
- **Obligation of B3: declassify.** After a `Declass` event the two runs' traces may part. `ct_asm` still demands that
  neither run faults, so B3 proves a unary (per-run) invariant alongside the pair relation: each run's state is
  described by some entry's kinds, ranges, defined flags and slots, whatever the taint. The declassify rule above is
  sound only with that proof.

## 7. Seeding a root (`ctasm::seed`)

- **Labels.** For root `insts[i]` of dump `m` under policy `pol`, the secret parameters are those
  `ctmir::pipeline::declared(m, pol, i)` marks: the `ct::secret` attributes or a `label` line, exactly what
  ct-check's `root_ok` requires to be secret (CTASM-R12).
- **ABI.** The pass mode per parameter (`Ignore`, `Direct`, `Pair`, `Indirect`) and the return's (`Ignore`,
  `Direct`, `Pair`, `Indirect`, the last meaning sret in `rdi`, or `Cast`) come from rustc's own `FnAbi` of the instance. The
  symbol comes from rustc's mangled name of the instance. Both are delivered through ct-dump, the MIR channel
  (premise iv). `tools/ct-driver/src/dump.rs` emits `fn_abi` and `mangled` per instance (Task A8; `ctasm::seed_abi`
  maps them to these modes), which changes the content of TRUSTED rows "CT front end: the MIR dump" and "CT front end: the JSON and
  schema specs". That is proposal P1 to the coordinator (§13): the premise list does not grow, but those rows' text
  does. The rejected alternative is transcribing rustc's Rust-ABI rule from the dumped layouts: that would make the
  rule our trusted statement about an unspecified ABI, where the FnAbi is rustc's own.
- **Registers.** The x86-64 psABI integer sequence `rdi, rsi, rdx, rcx, r8, r9`, then stack slots
  `[rsp+8], [rsp+16], ..`, is assigned in pass-mode order:
  - an sret pointer first;
  - `Pair` takes two;
  - `Ignore` takes none.

  A return in `Cast` mode (COORD-CT15) is accepted only for an integer-class `CastTarget` (no prefix registers, one
  uniform `Integer` unit, no `pad_i32`) of at most 16 bytes: rustc returns its bytes in `rax`, then `rdx`
  (`seed_abi::ret_abi`). It takes no argument word and seeds nothing: the claim (§10) is about the leak trace, so no
  part of the judge reads the return registers' taint, and the return's labels are ct-check's MIR-level obligation.
  A parameter in `Cast` mode, a `Cast` of a float or vector class, with a prefix, or wider than 16 bytes, and any
  other mode, is rejected.
- **Views.** A `&T`/`&mut T` parameter gives view `k`:
  - its pointer is `Pub`, of kind `Ptr(view k)`;
  - its length is `size_of::<T>()` from the dumped layout (`RefSized`), or, for a slice `&[T]` or a `&str`
    (`RefElems { elem_size }`, `elem_size = size_of::<T>()` from the dumped layout, 1 for `str`), `count * elem_size`
    bytes, where `count` is the `Pair`'s second word, `Pub` and an entry symbol (COORD-CT12). A slice's stride is its
    element's size and Rust keeps `count * elem_size <= isize::MAX`; `elem_size` must be at least 1 (a slice of
    zero-sized elements is refused). The byte slice of the first cut is the case `elem_size` 1. The count word is seeded
    as a public number at most the view's byte length (`count <= count * elem_size`);
  - its bytes are `Sec` iff the parameter is declared secret;
  - it is writable iff `&mut`.

  The sret pointer is a writable view of the return's size.
- **Conservative seeds.** Everything else is `Sec`:
  - every register not assigned above, including the callee-saved ones (the caller's data);
  - the upper lanes of a scalar narrower than 8 bytes;
  - every flag, set to `Undef`;
  - every XMM register;
  - all memory outside views, the image and the root's own stack frame.

  Only the `Pub` seeds carry soundness, and each comes from rustc's FnAbi plus a declared-public label. `rsp`, the
  return address `[rsp]` and the load base are `Pub`.
- **Linkage.** A root's symbol must be `STB_GLOBAL`, `STV_DEFAULT`, `STT_FUNC`, defined once in `.symtab`
  (CTASM-R11). Only a default-visibility global left LLVM no licence to rewrite its signature (dead-argument
  elimination and argument promotion touch internal linkage only). So the FnAbi is the machine ABI. This needs
  `ct_eq32` and `rsa_pss_sign_inner` to become `pub`. A hidden global becomes `LOCAL` in the linked file and is
  refused: `scalar_mult_ct` is `GLOBAL HIDDEN` in its unit and `LOCAL` in `server`.

## 8. Calls, imports, declassify, panics

- **Direct calls and GOT calls.** A `call rel32`, a `call *disp(%rip)` through a RELRO slot with a `RELATIVE`
  relocation, or a call through a register holding `Code(a)` is followed into the callee. The callee's frame lives
  in the same stack coordinates (`rsp` offsets from the root's entry are exact: no `alloca`, no realignment). Its
  analysis is keyed by `(callee, abstract entry state)` and memoised. The callee's exit state flows to the return
  point. This is context-sensitive, like inlining the analysis (CTASM-R8). Recursion, reaching a callee already on
  the analysis stack, is rejected. None is measured.
- **Imports.** A call through a `GLOB_DAT`/`JUMP_SLOT` slot or the PLT, reachable on a path that can complete, is a
  reject (CTASM-R9). libc's code is not in the image and no premise covers its leakage. P-OS 3.3 is the allocator's
  functional contract, not its timing, and the owner rejected an allocator-history premise (CTP6-R3, carryover
  `sc-ct-taint-addr`). Today 9 roots reach `memcpy` and 5 reach the allocator. CTASM-R17 and R18 remove both.
- **Terminal calls** (CTASM-R10). A call to a std entry point on the spec list `terminal_paths` ends the run in
  `Halt`:
  - `core::panicking::{panic, panic_fmt, panic_bounds_check, panic_nounwind, panic_cannot_unwind,
    panic_in_cleanup}`;
  - `core::slice::index::slice_index_fail`;
  - `core::option::unwrap_failed`, `core::result::unwrap_failed`;
  - `alloc::raw_vec::handle_error`, `alloc::alloc::handle_alloc_error`.

  Each is `-> !` in std. A symbol is matched by its v0 path with crate disambiguators ignored (`ctasm::elf::v0_path`,
  a small spec of the v0 grammar's `N`/`C`/`I` productions). The claim covers each run up to its first terminal
  call. ctmir's `ct_runs` likewise constrains completed runs only. Reaching a terminal call is governed by the branch
  rule, so two public-equal runs halt at the same step. The halt leaks the argument registers the callee takes
  (`sem::term_args`): its FnAbi's argument words (`seed_core::inst_n`, rustc's answer through ct-dump's `fn_abi` and
  `mangled` rows; ct-dump also dumps the lang-item panic fns `Assert` terminators call), the most over the terminal
  symbols at that address, and all six psABI registers when no dump has a row for the symbol (`theorem::term_n`).
- **Declassify** (CTASM-R13). Each `<crate>::ct::declassify` shim becomes `#[inline(never)]` and is used only at
  integer or `bool` types (the 10 call sites today: `bool` and `u64`). At a call to one, the checker:
  1. checks that the callee's decoded body is a register copy from the first argument's lanes to `rax`'s, then
     `ret`, so `rax_out == rdi_in` on the type's width;
  2. emits `Declass(rax)`;
  3. sets `rax`'s type-width lanes `Pub`.

  The theorem allows traces to part at two different `Declass` events, exactly as ctmir's `diverge` does. Every
  declassify site keeps its `ct-declassify:` TRUSTED row.

## 9. Loops

Loops are handled by the fixpoint of §6.3: joins, widening at loop heads, guard refinement and fuel. A loop whose
exit compare reads a `Sec` flag fails (branch rule). A loop whose counter range cannot be bounded leaves its indexed
accesses unbounded. That fails view safety, and the root is rejected with the `pc`. The plan's measurement task
records every reject on the current build before any domain change.

## 10. The theorem

For a root `r` with `asm-root <path> ok stack=<d>`:

```
ct_asm(img, r, seed, d) :=
  forall b, s1, s2, n.
    entry_ok(img, b, r, seed, d, s1) && entry_ok(img, b, r, seed, d, s2) && pub_eq(seed, s1, s2) ==>
      same_obs(run_root(img_at(img, b), s1, n), run_root(img_at(img, b), s2, n))
same_obs(x, y) := x.trace == y.trace && x.outcome_kind == y.outcome_kind
               || parts_at_declass(x.trace, y.trace)
```

The hypotheses of `entry_ok` mirror ctmir's `wt_args`, and `pub_eq` mirrors `pub_agree`:
- **H1.** `rip` is the root's symbol value plus `b`. `(rsp + 8) % 16 == 0`. `[rsp]` holds the return address, which
  lies in the image and outside every analysed function.
- **H2.** The stack `[rsp - d, rsp + 8 + 8·stack_args)` is mapped and writable and disjoint from every view and from
  the image (P-OS 2: a sufficient stack).
- **H3.** Each view `[p_k, p_k + len_k)` is mapped (writable for `&mut`). Each `&mut` view is disjoint from every
  other view, which is Rust's aliasing at the call. Views do not overlap the image's writable parts.
- **H4.** Memory holds the image as loaded at `b`, per §5.1, except its writable bytes (`elf::img_w`: the
  segment mapped there is writable and the byte is outside RELRO). Code outside the root writes `.data` and `.bss`
  between load and entry, so those bytes are arbitrary, and H5 does not equate them: they are secret. The judge reads
  an image byte only where `judge_mem::span_ro` shows it read-only (CTASM-STMT gap 1).
- **H5** (`pub_eq`). The two states agree on the read-only image bytes, on `rsp`, `rip` and `[rsp]`, on every `Pub`-seeded register lane, on
  every view's pointer and length, and on every public view's bytes. Pointer values are public inputs, as in
  ct-verif. Where a caller's buffers sit is the caller's leakage.
- **H6.** No other writer touches the run's memory. The server's event loop is single-threaded, and other processes
  are excluded by P-OS 1.

`asm_report_sound(elf, dump, manifests, out)` holds when:
- the ELF bytes are `elf_image` of one image;
- the dump decodes (ctmir's statement) to `m` and the manifests to `pol` (ctmir's `policy_of`);
- the declassify calls are bound to the dumps (`decl_bind::decl_bound`, CTASM-STMT2):
  - every direct call to a declassify shim in the image lies in the one symbol of a fn of a dumped crate (in that
    crate's own dump) whose MIR calls a `declassify` path;
  - each such fn is `#[inline(never)]` and either ships no symbol, or ships one symbol (no clone). The number of calls
    is not bound: a site whose call became a tail `jmp` releases nothing, and a duplicated call is the same site.

  This replaces `scripts/declassify-binary.sh`.
- every `asm-root <path> ok stack=<d>` line names a root `i` of `pol` with symbol and seed from §7, and
  `ct_asm(img, r, seed, d)` holds;
- every `asm-root <path> absent` line names a root with `#[inline(never)]` in its dumped attributes and no symbol
  with its mangled name in the image.

`pipeline` ensures `Ok(out) ==> asm_report_sound(..)`. The soundness lemma (`judge::theorem_cert_ct`:
`cert_ok ==> ct_asm`) is proved once, by lockstep induction on `n` over a relation of concrete pairs to the
certificate: equal where `Pub`, equal kinds and ranges, inside regions.

**Not stated.** Output agreement. ctmir's `ct_mir` proves that public outputs agree over MIR, and rustc's
correctness carries outputs (a functional property) to the binary. CT-ASM adds only what codegen can break: the
trace (CTASM-R14).

**Scope.** The roots and everything their code reaches in the image: the same set ct-check's CT theorem covers. Code
that the MIR secret-reach check lets a secret pass through outside roots (its excludes and the callers of `ret=s`
roots) is not covered at the binary level. That is the same residual the TRUSTED "CT check scope" row carries for
MIR. The seed interface takes any function with labels, so the reach check's verdicts can become CT-ASM roots later
(carryover `sc-ct-asm` text).

## 11. What stays trusted, against the premise list

| Item | Premise it falls under | Change |
|---|---|---|
| `ctasm::elf` (ELF64 and loading spec), `ctasm::decode::encodes`, `ctasm::sem`, the psABI register sequence | (v) specs as the claim's statement: transcriptions of the ELF gABI, Intel SDM and psABI | new spec fns under an existing premise; listed in TRUSTED's CT front-end rows when CT-ASM lands |
| `ctasm::doit`, the leakage events | (v) for the statement; P-CPU for its truth on this CPU (DOIT list, DOITM caveat, caches beyond addresses, speculation, frequency) | P-CPU narrows from "the compiler and CPU preserve MIR-level CT" to "the CPU's timing depends only on the leakage events" |
| `terminal_paths` | (v): the claim's scope is runs up to a std `-> !` entry | new spec |
| rustc's FnAbi and mangled names via ct-dump | (iv) the MIR channel | row content grows (proposal P1) |
| `ct-front`'s `asm=` mode | the existing ct-front row (I/O only) | no new shell |
| linking (`cc`/`ld` as rustc invokes them), std's `-> !` | rustc correct (the guarantee's own premise) | none |
| the loader applying `RELATIVE` relocations and RELRO | P-OS 2 | none |

The premise list does not grow. What leaves TRUSTED when CT-ASM lands:
- the compiler half of "Compiler and CPU preserve MIR-level CT": LLVM inlining, branches, tables;
- the digest gate's trust in hand reads;
- the audit's coverage tiers.

## 12. Retirements

| ct-binary piece | Fate |
|---|---|
| `docs/crypto-binary-digests.txt` and the digest diff, U/X/I lines, the commit tripwire | retired when the `asm=` gate is green in verify.sh: change detection has no use once every build is checked |
| `scripts/ct-structure.sh` rules (`body`, `calls`, `straight`, `callers`, `nojcc-between`, `out`) | retired: the theorem covers every root's closure, and the rules covered a few fns |
| `tools/ct-binary-shape.txt`, the per-function shape (instruction count, each `jcc` with its flag producer) phase-sc-ctshape added after this design's base | retired with the digests: a shape detects change, the theorem decides leaks |
| `scripts/ct-inline-lint.sh` | retired: `#[inline(never)]` on every root is read from the dump by the verified pipeline (CTASM-R11) |
| `docs/crypto-binary-audit.md`'s hand-read tiers and Gate records | frozen as history; no new records |
| the env refusal and source stamp of `ct-binary.sh` | kept, moved into the ct-check step that runs `asm=` (same shipped build) |
| dudect timing tests | kept as sanity evidence, unchanged (no guarantee) |

## 13. Rulings

- **CTASM-R1.** The object of the claim is each linked ELF executable that the shipped build writes (`server` today,
  shell's at the cutover), not the rlib units. That is what the loader maps (P-OS 2), and it already holds every
  cross-crate inlining. Binsec/Rel and CT-Wasm analyse the artifact that runs, too.
- **CTASM-R2.** The decoder spec is a forward encoding relation per SDM row, with a proved decoder and a proved
  unambiguity lemma (RockSalt). The subset is exactly the measured groups plus `rep movs`/`stos`, and anything else
  fails closed. Decoding is recursive descent from roots, never a linear sweep, so landing pads and padding are
  never decoded.
- **CTASM-R3.** Memory is flat and leaks raw addresses. Accesses are proved inside a view, the stack frame or a
  readable segment. There is no block model and no safety hypothesis beyond the entry facts H1-H6. This rejects a
  CompCert-style block model, which would need an allocator-identity premise or leak block ids instead of addresses.
- **CTASM-R4.** The leakage model is ct-verif's (pc, addresses, variable-time operands), with Intel's DOIT list as
  the variable-time table.
- **CTASM-R5.** Taint is per byte lane for GPRs and XMM registers and per flag for flags. An undefined flag is
  `Undef`, and reading it fails.
- **CTASM-R6.** The value domain is kind × interval × one strict symbolic upper bound (pentagons), with
  value-set-analysis regions.
- **CTASM-R7.** Exec inference with fuel produces a certificate, and a verified checker validates it. The soundness
  proof is about the checker.
- **CTASM-R8.** Calls get context-sensitive re-analysis in root stack coordinates, memoised by abstract entry state.
  Indirect transfers go only to `Code` constants. Recursion is a reject.
- **CTASM-R9.** No summaries of external code. An import call on a completing path is a reject.
- **CTASM-R10.** A call to a std `-> !` entry point from the spec list `terminal_paths`, matched by v0 path, ends the
  run (`Halt`), leaking the argument registers of the callee's dumped FnAbi (all six when it has none).
- **CTASM-R11.** Every root carries `#[inline(never)]`, read from the dump by the verified pipeline, and is
  `GLOBAL DEFAULT FUNC` once in the image, or absent. A root symbol with a `.llvm.`/`.specialized.` variant is a
  reject.
- **CTASM-R12.** Labels come from ctmir's verified decode and policy (`declared`), the ABI and symbol from rustc's
  FnAbi and mangled name through ct-dump (proposal P1), and registers from the psABI sequence. Every seed that is
  not public by those is `Sec`.
- **CTASM-R13.** Declassify shims are `#[inline(never)]`, take integer or `bool` types, and have their bodies
  checked. Each call emits `Declass`, and traces may part there.
- **CTASM-R14.** The theorem is lockstep trace equality modulo declassify. Output agreement is left to ct-check
  plus rustc.
- **CTASM-R15.** It runs as `ct-front asm=<elf>`, in ct-check.sh, on the dumps ct-check already writes. No new I/O
  shell.
- **CTASM-R16.** Retirements as §12, applied when the gate is green on every root.
- **CTASM-R17.** Roots allocate nothing. A root returning `Vec` becomes an `_into(.., out: &mut [u8])` root, with an
  allocating wrapper outside the root scope that sizes the buffer from public lengths. This is rule 7's "memory
  reserved up front", and it matches BoringSSL's and RustCrypto's `*_into`/in-place APIs.
- **CTASM-R18.** `memcpy`/`memmove`/`memset`/`memcmp`/`bcmp` resolve inside the image, from compiler-builtins' Rust
  implementations (`-Zbuild-std=std,panic_unwind` with `-Zbuild-std-features=compiler-builtins-mem` in
  `.cargo/shipped.toml`). They are then decoded and checked like any code, and their correctness is the compiler
  runtime's (rustc's premise), not glibc's. The rejected alternatives:
  - analysing libc.so's IFUNC variants: AVX-512 decoding, and the code differs per host;
  - a static musl target: a different target, allocator and libc crate for the whole server.

  The build task is a measured spike. If `nm -u server` still lists a mem* symbol, or build-std breaks the shipped
  flags, the task stops BLOCKED with the evidence, and the coordinator picks between the alternatives.
- **CTASM-R19.** The scope is the roots' closure, as ct-check's CT theorem. The reach check's non-root secret paths
  stay a residual of the "CT check scope" row.
- **CTASM-R20.** Every executable in `target/ct-binary/release/` is analysed. A root must be `ok` in each executable
  holding its symbol, and `absent` lines must hold in all of them.
- **CTASM-R21.** SSE2 is the only vector extension. VEX/EVEX is a reject. The shipped build sets no `target-cpu`.
- **CTASM-R22.** Flags are three-valued (`Pub`/`Sec`/`Undef`). `mul`, `imul`, `bt` and shifts set the SDM's undefined
  flags `Undef`. `bt` on a secret bit makes CF `Sec`, which is how the fixture fails: `jae` reads a `Sec` CF.
- **CTASM-R23.** ctasm is an analyser, like ctcore and ctmir, for the acceptance gate (`tools/acceptance.py`
  ANALYSERS). Its `Err` is a fail-closed refusal, not an RFC error path, and its guarantee is `asm_report_sound` over
  what it accepts; an `allowed_*err` clause there would be vacuous (the Task 16 ruling of 2026-12-01).

### Proposals for the coordinator

- **P1.** Extend ct-dump to emit each root instance's FnAbi and mangled name. That extends `ctmir::mir`/`schema`
  (the "JSON and schema specs" row) and `tools/ct-driver/src/dump.rs` (the "MIR dump" row). This is a change to
  trusted rows' content, not a new premise.
- **P2.** At CT-ASM's landing, the TRUSTED row "Compiler and CPU preserve MIR-level CT" is split. Its compiler half
  closes. Its CPU half becomes "the CPU's timing depends only on the `ctasm::leak` events (DOIT with DOITM; no cache,
  speculation or frequency channel beyond addresses)" under P-CPU. Until then, the row only names the plan (done in
  this phase).

## 14. Source and build changes the plan needs (outside `crates/ctasm`)

| Change | Owner files | Why |
|---|---|---|
| `#[inline(never)]` and `pub` on every manifest root; `pub` on `ct_eq32`, `rsa_pss_sign_inner` | crypto, tls, quic, quictls, shell | R11 |
| `declassify` shims `#[inline(never)]`, integer types only | `crates/crypto/src/ct.rs` and each glue crate's `ct` | R13 |
| `_into` roots for `hkdf_expand`, `hkdf_expand_label`, `packet_keys`, `seal_ct`, `open_ct` (and RSA's signer) with allocating non-root wrappers | crypto, tls, quictls, quic | R17 |
| `-Zbuild-std` with `compiler-builtins-mem` in the shipped flags | `.cargo/shipped.toml`, `scripts/ct-lib.sh` | R18 |
| ct-dump: FnAbi and mangled names | `tools/ct-driver/src/dump.rs`, `crates/ctmir/src/{mir,schema}.rs` | R12, P1 |
| `ct-front asm=` | `tools/ct-front/src/main.rs` | R15 |
| ct-check.sh runs `asm=` and fails on any reject; the retirements | `scripts/ct-check.sh`, `scripts/ct-binary.sh`, `scripts/verify.sh`, gate-demos | R15, R16 |

Each of these moves digests. ct-binary stays the gate until the `asm=` gate replaces it in the same commit.

## 15. CT-ASM NUM: the reduced-product numeric domain (design, COORD-CT18; spec before code, rule 14)

### 15.1 Survey (31f402ea, every failing site, not the first)

Method:
- `ct-front asm=` ran over the shipped os build, one run per pending root, with an uncommitted debug patch to `infer`
  (`.superpowers/sdd/2026-11-21-scaffold/ctasm-dom-infer-dbg.patch`). The patch has two modes:
  - `CTASM_SKIP=all` drops a state whose rule fails and logs the site (`F`);
  - `CTASM_LAX=1` lets a public in-region access whose bounds check fails go through and logs it (`B`), so the
    accesses behind it are seen too.
- Each site is classified by the fact its guard needs, read from the disassembly and the logged state.

Totals: 437 distinct sites, and every one is classified.

| Class | What the access or branch needs | Sites | Roots |
|---|---|---|---|
| C1 CMOV | a `cmov`/`setcc` result refined by the recorded `cmp` (min/max); `rep movs`/`rep stos` counts from `min(n, -dst & 7)` | 4 | 10 |
| C2 NEQ | a loop `i != n` exit against a length held in a register or a stack slot (`cmp %rcx,0x8(%rsp); je`): `i <= n` plus `!=` gives `i < n`; `cmp` with a slot operand | 14 | 3 |
| C3 THR | a loop `i != K` exit against a constant, after widening lost the bound (`inc; cmp $0x2d; je`) | 28 | 13 |
| C4 OFF | `x = y + c` through `lea c(%y)` or `add`, then `cmp x, len; jae`, then an access at `y + c'` | 43 | 11 |
| C5 SUM | `x = y + z (+ c)`, including a pointer offset equal to a register (`lea (%r15,%rbx)`; `cmp`; `(%r12,%rbx)`) | 17 | 13 |
| C6 SCALE | a scaled index `s*i` (`shl $4`, `lea (r,r,2); shl $4`) against an element count, or `i < (len + c) >> t` (reset_scan's unrolled min chain) | 263 | 5 |
| C7 CONG | a vector loop stepping by 16 or 32 to `n & -16`: needs `i ≡ lim (mod 16)` | 29 | 13 |
| C8 WRAP | a counter that runs from a negative value up to 0 (`mov $-1`; `inc; jne`) and an index from it: signed windows and flags from the result | 17 | 9 |
| X1 ALLOC | the allocator is reached (malloc, realloc, posix_memalign, calloc, free, `RawVec::grow`): not numeric | 6 | 5 |
| X2 DECL | a branch on a secret, because LLVM deleted the `declassify::<bool>` call: not numeric, a defect | 1 | 1 |
| X3 SECONDARY | a consequence of another site: a slot or return address clobbered by an imprecise store, or a secret value from a lax read | 15 | 14 |

Per-root breakdown (sites per class):

| Root | Sites | Classes |
|---|---|---|
| ecdsa::p256_ecdsa_sign | 8 | C4 7, X2 1 |
| hkdf::hkdf_expand_into | 45 | C3 14, C4 2, C5 7, C7 4, C8 17, X3 1 |
| hkdf::hkdf_extract, hmac::hmac_sha256 | 40 each | C3 12, C4 1, C5 7, C7 2, C8 17, X3 1 |
| p256::p256_ecdh | 7 | C4 7 (lax run timed out at 240 s) |
| p256::p256_public_key | 9 | C2 1, C3 1, C4 7 (lax run timed out at 240 s) |
| rsa::rsa_pss_sign_inner_into, sha256::sha256 | 34 each | C3 7, C5 7, C7 2, C8 17, X3 1 |
| sha256::sha256_block | 28 | C1 1, C3 5, C5 5, C8 17 |
| b64::b64_dec | 8 | C4 3, X1 4, X3 1 |
| dershape::der_shape_into | 2 | C4 2 |
| pem::pem_text | 7 | C6 2, X1 4, X3 1 |
| pemshape::pem_shape_into | 2 | C2 2 |
| pkcs8::pkcs8_fill | 35 | C4 29, C5 1, X1 4, X3 1 |
| pratt::check_nodes | 3 | C6 2, X3 1 |
| pratt::key_cert_fill | 10 | C5 2, X1 4, X3 4 |
| pratt::prime_listed | 3 | C1 1, C6 2 |
| rsakey::rsa_arith_ok | 11 | C5 3, C7 3, X1 3, X3 2 |
| cid::reset_scan | 259 | C6 257, C7 2 |
| hp::hp_mask | 14 | C1 2, C3 12 |
| pkt_ct::open_ct_into | 31 | C1 1, C3 13, C7 16, X3 1 |
| pkt_ct::seal_ct_into | 35 | C1 1, C2 11, C3 12, C5 4, C7 4, X3 3 |
| schedule::handshake_secrets | 39 | C3 11, C4 1, C5 7, C7 2, C8 17, X3 1 |
| schedule::master_secret | 32 | C3 7, C5 6, C7 1, C8 17, X3 1 |
| keys::packet_keys_into, hkdf_label::{derive_secret, hkdf_expand_label_into}, schedule::{app_secrets, finished_key, verify_data} | 1 each | C1 1 (memset's `rep stos`) |

Limits of the survey:
- A dropped `F` state hides its successors. The six memset roots stop at `rep stos`. Behind it they run
  hkdf_expand, hmac and sha256, whose classes the roots above already show.
- p256_ecdsa_sign stops at the deleted declassify (X2), so its other three declassify sites (ecdsa.rs:194, 201, 202)
  went unseen.
- The two p256 lax runs hit the 240 s cap.
- Lax mode lets an access through with its unbounded range, which can clobber slots. Those consequences are filed as
  X3, not as their own class.
- Some class assignments were read from the guard shape of a whole loop, not proved per site:
  - seal_ct_into's small `out[1..4]` and `hdr[0..2]` sites are C2: guards through a spilled length;
  - encrypt_rk's 16 `xor k(%rdx)` sites are C7: the caller's 16-byte block loop.

Non-numeric findings for the coordinator:
- X1: b64_dec, pem_text, pkcs8_fill, key_cert_fill and rsa_arith_ok reach the allocator through `Vec` growth. These
  roots need A10b's `_into` treatment; no domain can pass them.
- X2: p256_ecdsa_sign has no call to `crypto::ct::declassify` at all, though `ecdsa.rs` has four sites. The shim is
  `#[inline(never)]` identity code. LLVM marks its argument `returned` and the function `readnone`, so it replaces the
  call's result by its argument and deletes the call. `#[inline(never)]` does not stop that.
  - Effect: the judge rejects, so this fails closed and is not a soundness hole.
  - Defect: the marker can vanish, and the MIR-level declassify accounting no longer matches the binary.
  - Fix belongs in `crates/crypto/src/ct.rs`: give the shim an effect the optimiser must keep, for example a volatile
    read of the value. It needs an RCA by whoever fixes it. The asm gate is already its mechanical catch.

### 15.2 Components

A reduced product of what the domain has (intervals, pentagon `lt`, `Len(k)` values, length ranges) with four new
components. This is established practice:
- intervals × congruences × linear relations (Granger 1989; Miné's octagons; Simon-King-Howe TVPI);
- affine relations modulo 2^w for machine code (Müller-Olm and Seidl 2007);
- widening with thresholds (Blanchet et al., ASTRÉE).

N1 and N2 change existing parts of the state. N3 and N4 live in one new part, `AbsState.rel`, so that `AbsVal` and
its many constructors do not change.

**N1. Flag facts (C1, C2, C3, C8).**
- `CmpFact` gains:
  - a slot operand: `Cmp{w, a, b}` where `b` may be `Opnd::Mem` at an exact stack slot;
  - `Res{w, r}`: the flags are those of the value now in `r`, compared with 0. It is set by `add`, `sub`, `inc`,
    `dec`, `and`, `or`, `xor` and `neg` (ZF, SF and, for `and`/`or`/`xor`, CF = 0).
- Persistence: an instruction keeps the fact unless it writes the flags, an operand register of the fact, or (for a
  slot operand) memory that may overlap the slot. Today every instruction clears it.
- `cmovcc dst, src` with a fact: the result is `join(refine(src, cc), refine(dst, !cc))`. This is the jcc edge
  refinement applied per operand, so `cmp %r8,%rdx; cmovb %rdx,%r8` gives `r8 <= min(n, 7)`.
- `setcc` with a fact: the result is `[0, 1]`, refined to the constant when the fact decides the condition.

**N2. Signed windows for numbers (C8).**
- A `Num` range becomes any window `[lo, hi]` with `-2^64 < lo <= hi < 2^64` and `hi - lo < 2^64`. The value is
  congruent to a representative in the window, modulo 2^64. This is the representation `Len(k)` offsets already use
  (DOM-LEN, `len_cut`).
- The arithmetic transfers (`add`, `sub`, `inc`, `dec`, `neg`, `lea`, scaled index) move the window and never
  re-normalise it to `[0, 2^64)` unless it would exceed 2^64.
- `abs_ea` adds the index's representative, so `-0x7(%r9,%r10,4)` with `r10` in `[-1, 14]` is exact.
- The unsigned views that `cmp`/`jcc` refinement, `shr` and `and` read use the window only when it lies inside
  `[0, 2^64)`. Otherwise they take `[0, 2^64 - 1]`.

**N3. Congruences (C7, C3).** `rel.cong`: per variable (below), `x ≡ r (mod 2^t)`, with `t <= 6`.
- Generated by: `and $-2^t` (r = 0), `shl $t`, `lea`/`add`/`sub` of known congruences, and constants.
- Join: the largest common `t` with agreeing remainders.
- Reduction with N4: `x <= y`, `x ≡ y (mod 2^t)` and `x != y` give `x <= y - 2^t`. This turns a step-by-16 loop's
  `jne` exit into the bound its body needs.

**N4. Linear facts (C2, C4, C5, C6, and rep counts).** `rel.facts`: a set of at most 64 inequalities
`a1*v1 + a2*v2 + a3*v3 + c <= 0`.
- Variables:
  - `G(r)`, a GPR. Its value means the representative of a `Num`, the offset of a `Ptr`, and `len_k + o` of a
    `Len(k)`.
  - `S(o)`, an 8-byte stack slot of `stk`.
  - `L(k)`, view `k`'s length.
- Integer coefficients with `|a_i| <= 2^16` and `|c| < 2^70`. An equality is two facts.
- The semantics are over the integer representatives, so they say what they say with no wrap arithmetic. The
  windows of N2 make `x := y + c` an exact integer equation.
- Generation:
  - `mov`, `lea`, `add`, `sub`, `inc`, `dec` and `imul $k` give `x = y + z + c` or `x = s*y + c`.
  - `shl $t` gives `x = 2^t*y` when the source window allows it.
  - `shr $t` gives `2^t*x <= y <= 2^t*x + 2^t - 1`, the floor fact behind rep counts and reset_scan.
  - A spill or reload gives `S(o) = G(r)`.
  - A `jcc` or `cmov` refinement with a known fact gives `x < y`, `x >= y`, and so on (N1).
  - Combination: any fact one Fourier-Motzkin step (`λ1*f1 + λ2*f2`, eliminating one shared variable, with at most
    3 variables left) derives from the post-state's facts.
- Kill: a write to `r` kills every fact on `G(r)`, after first rewriting any invertible self-update (`inc r`:
  replace `r` by `r - 1`). A store that may overlap slot `o` kills the facts on `S(o)`. A call keeps only the
  caller's slot facts above the callee's frame and the `L(k)` facts.
- `!=` refinement: `x - y <= 0` plus `x != y` gives `x - y <= -1`. With N3 it gives `-2^t`.

**Pentagon `lt` and `Len(k)`** stay as they are. `x < len_k + c` is the special case `G(x) - L(k) - c + 1 <= 0`, and
a later cleanup may retire `lt` into N4. Retiring it now would re-prove every lemma that reads `lt` for no root.

### 15.3 Judgement changes

- `desc` gains `rel_ok(e, f, a, s)`, which is opaque: every fact and congruence of `a.rel` holds of `s`.
- `agree` is unchanged. The new components are unary, except `cmp`'s slot operand, which `agree` already covers
  through `stk`.
- `le(a, b)` gains `rel_le`: every fact of `b.rel` is in `a.rel` (syntactic, normalised), and every congruence of
  `b` follows from `a`'s.
- `check_cert`'s successor test compares `post(i, A)` with `cert[pc']`. It accepts a fact of `cert[pc']` that is in
  the post-state or is one combination of two post-state facts. The certificate stays a list of states and carries
  no hints, so `check_cert` searches the pairs. That is bounded by 64², and the cost of check is not an entry-point
  cost.
- `join` intersects, then infer closes. `widen` drops every fact whose constant changed (finite height). Both are
  infer-only (`infer` is untrusted). The spec `join`/`widen` keep their `le` lemmas, so `join_x` stays verified as
  now.
- `acc` gains `span_rel`: an access through `Ptr(View k)` base `b`, index `x` scaled by `s`, displacement `d` and
  width `n` is in bounds when:
  - the window gives `off >= 0`;
  - the facts give `G(b) + s*G(x) + d + n - L(k) <= 0`, directly or by one combination.

  For a stack access the same rule applies against the frame bound.
  The index may be a view's length plus an offset (SPAN-LENIDX): its representative is at least the window's low end.
- `rep movs`/`rep stos`: the extent is `8*rcx` (or `rcx`). With N1, N2 and N4 it is bounded by a fact
  `G(rdi) + 8*G(rcx) - G(end) <= 0` that infer carries from memcpy's prologue, where `end` is `G(rdi) + n` at entry.
  This is the same `span_rel` check, so there is no memcpy-specific rule (the coordinator's preference).
- **REP-END**: what a `rep movs`/`rep stos` writes (or reads) ends at the least of its window's end and `-c` for each
  NUM fact `G(ptr) + eb*G(rcx) + c <= 0` of the entry (`judge_sse::rep_reg`), when both windows are under 2^64 wide. The
  window's end adds the largest offset to the largest count, which no run reaches together: memset's head moves the
  pointer by `k <= 7` and shortens the count by `k`. The rule only narrows a span already in bounds, and it keeps the
  slots right after a zeroed stack buffer (docs/rca/2026-12-22-ctasm-rep-end.md).
- **LEN-NUM** (`rel::len_num`, in `win_le`): facts carry over from a value that is a view's length plus an offset in
  `[0, 2^63)` to a number of window `[0, 2^64)`. A length is at most `user_top`, so both read the unsigned value. A loop
  that compares a length register makes it a number on its back edge; without this rule the head dropped `r = len` for
  it, and with it every bound by the length (docs/rca/2026-12-22-ctasm-len-num.md).
- `infer` (untrusted):
  - thresholds: a widened bound jumps to the nearest constant that a `cmp $K` in the function compares with, and only
    then to the extreme (C3);
  - fact closure before a join (one FM round over the at most 64 facts);
  - congruence and fact generation as in the spec.

### 15.4 Soundness lemmas (each called from the step lemma of its instruction class)

| Lemma | Statement |
|---|---|
| `lemma_cmp_keep` | an instruction that writes neither the flags nor the fact's operands keeps `cmp_ok` |
| `lemma_res_flags` | after `add`/`sub`/`inc`/`dec`/`and`/`or`/`xor`/`neg`, ZF/SF/CF are those of `Res{w, r}` |
| `lemma_cmov_ref` | `cmovcc`'s result is described by the join of the two refined operands |
| `lemma_setcc_ref` | as `lemma_cmov_ref`, for `setcc` |
| `lemma_win_val` | a windowed `Num` has one representative per concrete value; `val_ok` is preserved by `add`, `sub`, `inc`, `dec`, `neg`, `lea` |
| `lemma_win_ea` | `abs_ea` with a windowed index describes `ea` |
| `lemma_win_unsigned` | the unsigned view of a window inside `[0, 2^64)` is the value |
| `lemma_cong_alu` | the congruence transfer for `and`, `shl`, `add`, `sub`, `lea`, `mov` and constants |
| `lemma_cong_join_le` | `cong` join is above both sides |
| `lemma_rel_gen` | each generated fact holds after its instruction (one lemma per generator group: move/arith, shift, spill/reload) |
| `lemma_rel_kill` | the facts kept after a register write, slot store or call still hold |
| `lemma_rel_inc_rewrite` | the self-update rewrite is exact |
| `lemma_fm_comb` | `λ1*f1 + λ2*f2` of two true facts is true (`nonlinear_arith` on constants) |
| `lemma_rel_refine` | a `jcc`/`cmov`/`!=` edge's added fact holds on that edge (with N3 for `-2^t`) |
| `lemma_rel_le` | `rel_le(a, b)` and `rel_ok(a, s)` give `rel_ok(b, s)` |
| `lemma_rel_join` | intersection is `rel_le`-below both sides |
| `lemma_span_rel` | `span_rel` implies the access lies inside view `k` (or the frame) |
| `lemma_rep_rel` | a `rep` extent bounded by `span_rel` stays in its region |
| `lemma_seed_rel` | the seed's empty `rel` holds |

`theorem_cert_ct` is unchanged. Each lemma joins the existing step lemmas, and `rel_ok` is opaque behind `desc`, so
the lemmas that do not touch `rel` see one more opaque conjunct. The rlimit history (DOM-LEN: three merge-shifted
lemmas) says to keep it opaque and to reveal it only in `sound_rel*`.

### 15.5 Task split (for parallel dispatch)

| Part | Content | Files | After |
|---|---|---|---|
| NUM-T | C3 thresholds in infer (no proof change; the endpoint `!=` refine exists: `judge_ctl` `Rel::Ne`) | `infer.rs`, `infer_norm.rs` | none |
| NUM-F | N1 flag facts: `CmpFact` slot operand and `Res`, persistence, cmov/setcc refinement | `taint.rs` (CmpFact), `judge_ctl.rs`, `judge_post.rs` (cmp clearing), `post_ctl_x.rs`, `refine_ctl_x.rs`, `post_alu_mov_x.rs` (flag fact), `sound_ctl_ref.rs`, `sound_alu_mov*.rs` | none |
| NUM-W | N2 windows | `judge_mem.rs` (arith, `abs_ea`), `post_xm.rs`, `post_alu_mov_x.rs`, `sound_val.rs`, `sound_acc.rs`, `sound_alu_mov_val.rs` | NUM-F (they share the alu files) |
| NUM-R0 | N3+N4 foundation: `rel` types and semantics, `rel_ok` in `desc`, `rel_le`/join/widen and their lemmas, `lemma_fm_comb`, `check_cert`'s one-combination successor test, seed | new `rel.rs`, `rel_ops.rs`, `rel_x.rs`, `sound_rel.rs`; `taint.rs` (field), `sound.rs` (desc), `taint_ops.rs` (le), `judge.rs` (seed), `check_cert` | none (interface first: freeze `rel`'s types and `rel_ok` before R1-R4 start) |
| NUM-R1 | generators and kills for ALU, lea and shifts (with N3) | new `rel_alu.rs`, `sound_rel_alu.rs`; a call from `post_alu_mov`/`post_sh` | NUM-R0, NUM-W |
| NUM-R2 | spill, reload, store kill, push/pop, call/ret | new `rel_mem.rs`, `sound_rel_mem.rs`; calls from `judge_mem`/`post_ctl` | NUM-R0 |
| NUM-R3 | refinement facts (jcc, cmov, `!=` with N3) | new `rel_ref.rs`, `sound_rel_ref.rs`; a call from `refine` | NUM-R0, NUM-F |
| NUM-R4 | `span_rel` in `acc`, and `rep` extents | `judge_mem.rs` (acc), `post_xm.rs` (acc_x), `sound_acc.rs`, `sound_sse_rep.rs` | NUM-R0 |
| NUM-I | infer: fact and congruence generation, closure, widening (untrusted; tested against `check_cert`) | `infer*.rs` | NUM-R0's types; lands with or after R1-R4 |

NUM-T, NUM-F and NUM-R0 start in parallel. NUM-W follows NUM-F. R1 to R4 follow R0, in parallel. NUM-I can start on
R0's frozen types and finishes last. After each part lands, a re-survey with the debug patch is one command per root,
and it shows which sites have cleared.

### 15.6 Ruling (coordinator, COORD-CT20, 2026-12-14)

§15.2 to §15.5 are accepted, with three amendments that every NUM part must meet:

- **R-A1. The representative is part of a fact's meaning.** A fact on `G(r)` reads `r`'s representative, which
  depends on `r`'s kind and window. Any transfer that changes them other than through the tracked update kills every
  fact on `G(r)` (re-normalisation to `[0, 2^64)`, a kind change, widening a window, a reload whose slot kind
  differs). `join` keeps a fact on `G(r)` only when both sides have the same kind for `r` and the joined window
  contains both windows as integer intervals, with no re-normalisation. The same holds for `S(o)`. `lemma_rel_join`
  and `lemma_rel_kill` state this, and `lemma_win_val` gives the representative's uniqueness that they use.
- **R-A2. A call kills no fewer facts than `stk`'s existing call rule.** A slot fact survives a call only where
  `stk`'s own value for that slot survives it (a slot whose address escaped may be written by the callee).
- **R-A3. Every lemma of §15.4 is called** from a step lemma or from `check_cert`'s proof. None goes into
  `tools/proof-uncalled.txt`, and `rel_ok` is revealed only in `sound_rel*`.

NUM-K (keep-only arm, `rel_keep.rs`): SSE, `setcc`, `bt*`, `shld`/`shrd` on a register, one-operand `mul`/`div`, `xchg` of a register and
`rep movs`/`rep stos` keep every fact and congruence whose variables they do not write and that stays `compat` (R-A1). Written
GPRs are bounded per instruction (`wg`); an SSE store kills the slots `rel_mem::hit_at` says its span may overlap, at its own
width; `rep` kills the slots `post_rep` drops, `[rdi.lo, h)` of a Stack `rep_reg` (none for another region), and
every slot when the count guard or `rep_reg` fails (REP-FRAME, COORD-CT80; R-A2 killed every slot). A memory
destination of `bt*`, `shd` or `xchg` is not in the class and keeps nothing, as does any instruction without an arm
whose writes the model cannot bound.

NUM-B (COORD-CT34, roots first):
- `setcc` to memory joins the keep-only class: a one-byte store, which kills the slots `hit_at` says it may overlap
  (width 1). LLVM spills a flag with `sete 0x7(%rsp)` or writes one with `sete (%rdi)` (pem_shape_into's loop,
  pkcs8_fill_into's accept bit); without the arm each such step dropped every fact.
- `rel_ref::gen` reads a slice length as an unsigned variable (`uvl`): a `Len(k)` value whose offset window lies in
  `[0, 2^63)` has the representative `len_k + o`, which is its 64-bit value because `frame_ok` bounds a length by
  `user_top`. A `cmp` of an index against a length argument (a register or its spill slot) now gives its edge fact.

X1 (b64_dec, pem_text, pkcs8_fill, key_cert_fill, rsa_arith_ok reach the allocator) is a new task, A10c: `_into`
roots modelled on A10b. Their pending lines carry the tag `A10c`. X2 (the deleted `declassify` call in
p256_ecdsa_sign) is a new task, DECL-KEEP: an RCA in `docs/rca/` and a `crypto::ct::declassify` that the optimiser
must keep, with its class closed by a check.

## 16. CT-ASM GDOM: the general linear domain (COORD-CT44; interface first, rule 14)

The NUM rounds (CT17, CT34, CT35, CT43) each added a fixed-arity rule, and 2 of 29 pending roots passed. The NUM-A4
measurement (`.superpowers` report ctasm-numa4) ran a general domain: facts with any number of terms and one generic
transfer, untrusted infer, and a checked certificate. This is the VPL split (Fouilhé, Monniaux and Périn) and the result
checking of Besson, Jensen and Pichardie. Across three sweeps every gap it found was an infer precision operation:
contradiction pruning, octagon-seeded joins, and window links. The checker's lemma list stayed fixed. This section
freezes that checker; infer's precision is separate, unproved work. Code: `gdom.rs`, `gdom_prem.rs`, `gdom_cert.rs`
and `gdom_sound.rs`.

### 16.1 Representation

- **Variables.** `rel::Var` (`G(gpr)`, `S(off)`, `L(k)`). Their meaning is R-A1's `rel::val`: a number's value, a
  pointer's offset, and `len_k + o` for a `Len(k)` pointer.
- **Facts and congruences.**
  - A fact is `GF { ts: Vec<(Var, i128)>, c }`, meaning `Σ a·v + c <= 0`.
  - A congruence is `GC { ts, t <= 64, r }`, meaning `Σ a·v ≡ r (mod 2^t)`.
  - An entry holds `GRel { fs, cs }`.
  - Their spec forms are `LF<V>`, `LC<V>` and `GRelS`, with any number of terms. There are no `t0..t3` fields.
- **Premise vocabulary.** An edge's premises range over `EV::Pre(v)` (before the instruction) and `EV::Post(v)` (after
  it). The valuation `gdom_sound::nu2` reads `Pre` in the old state under the entry and `Post` in the new state under
  the successor.

### 16.2 Certificate form

- **`Cert` gains two fields.** `g: Vec<GEnt>` holds one entry per `at` entry: its `GRel` and one `EdgeWit` per successor
  of its instruction. `g0: Option<EdgeWit>` is the seed's witness.
- **The new conjunct.** `cert_ok` gains `gdom_cert::gcert_ok`, which holds when `g` is empty or when every entry and
  the seed meet their witnesses. `theorem_cert_ct`'s statement is unchanged.
- **An edge's witness is one of two forms:**
  - **`Dead { w, js }`:** the premises (with J's, §16.4) combine to `0 < 0` (`farkas_dead`).
  - **`To { k, j2, fw, cw }`:** all of the following hold.
    - Entry `k` is at the successor's pc.
    - It covers the successor in the window order (`le_cert`).
    - Each of its facts has a Farkas witness `fw[q]` from the premises, with j2's added (§16.4).
    - Each of its congruences has a congruence witness `cw[q]`.
    - Every variable of the target means in `k`'s state what it means in the successor (`tgt_ok`, R-A1).
- **The checker sums; it never projects.**
  - **Farkas (`farkas_ok`):** the witness gives `λ >= 0` on the inequalities, `ν` of any sign on the equalities, and
    `μ >= 1`. Then `Σλ·pi + Σν·pe - μ·g` must have every variable's coefficients cancel (`emod(_, 0)`), and
    `μ·g.c <= C + μ - 1`, where C is the combination's constant. That last condition is Chvátal–Gomory rounding: an
    integer `x` with `μx + C <= 0` has `x + g.c <= 0`.
  - **Congruence (`cwit_ok`):** integer `κ` on congruences of modulus `>= 2^t` and on equalities. Every coefficient of
    the combination minus the target is a multiple of `2^t`, and the constants agree mod `2^t`. The shl congruence
    (eliminate `x` from `y = 2^k·x`) and congruence crossing (a residue through an equality) are instances of this,
    not rules.
  - **Pre variables** are never eliminated by the checker. Infer picks a combination in which they cancel.

### 16.3 Premises (`gdom_prem::gprem`), one lemma each

| part | premises | lemma |
|---|---|---|
| `p_pre` | the entry's facts and congruences over `Pre` | L4 |
| `p_frame` | `Post(v) = Pre(v)` for each variable `gkill` spares whose window, of one kind, widens or narrows (`gdom_prem::gkeep`: `keep_v`, or `compat` the other way, as a compare's refinement narrows; either window holds the other, below `2^64` wide, so one raw value is one number in both; L6 takes the narrowed case from `desc` of the successor) | L6 |
| `p_xfer` | `Post(d) = sy·Pre(y) + sz·Pre(z) + c` for `rel_alu::aff` when `rel_alu::ex` (no wrap); spill and reload `Post(d) = Pre(x)` (`rel_mem::eq_mem`, same `AbsVal`); `rep`'s `rdi`/`rsi += w·rcx` when `ex` | L5 |
| `p_edge`, `ne_lin` | a `jcc` edge's `p rel q` (`rel_of`, both `uvl`); `x = 0` after `test`/`Res`; `cmovcc`'s weak relation; a carry fact's CF on a `jb`/`jae` edge (`p_car`, C1: after a 64-bit `add x, o`, `x < o`; after `sub x, o`, `x + o >= 2^64`; `o` a register or an immediate); `p_imm` (L7-IMM): after `cmp x, k` at any width but 16 bytes, `Pre(x) rel k` with `k` at its `w`-wide unsigned value, and `Pre(x) = 0` on the `==` edge of a narrower `test`/`Res`, over `Pre` so an infeasible edge (whose NUM-refined window of `x` is empty, so no frame equality) is killed by `x`'s `Pre` window; `ne_lin`: the `!=` form | L7 |
| `p_bound` | each variable's window before (from `a`) and after (from `b`): `[lo, hi]`, `lt`, a `Len(k)` pointer's `v - L(k)`, a view length's `lens`; a stack slot's window widened to hold 0 (a slot outside the stack reads as 0), with no `lt` or `Len` form. A `Len(k)` register at one offset (`lo == hi`) also gives the equality `r - L(k) = lo` (`beq`, COORD-CT68): congruence witnesses combine equalities, not inequality pairs, so a length's identity can enter a congruence | L8 |
| `p_link` (seed only) | C5: a view `At(Reg(r), z)`'s `z·Post(r) = Post(L(k))` (Post: seed targets are Post facts) at the root's entry (`seed::view_at`), when the seed reads `r` unsigned; `st_gseed` takes the entry (`entry_ok`, `frame_of`), which the seed's values cannot state | L8 (`lemma_links`) |
| `p_rem` | `and $2^q-1`: `d' <= d`, `d' <= 2^q-1`, `d' ≡ d (2^q)`; `shr $t`: `2^t·d' <= d <= 2^t·d' + 2^t-1`; an affine value mod 2^64 (`wrap_cong`: numbers and lengths, whose representative is the value mod 2^64, `mrep`; the affine forms include `neg`, `rel_alu::aff`, COORD-CT68); AND-EFF (NUM-C, COORD-CT104, `rem_and`, `gdom_edge_and::lemma_edge_and`): `and` by a register holding a known constant `m` gives `d' <= x`, `d' ≡ 0 (2^t)` for `m`'s `t` trailing zeros, and `x - d' <= 2^t-1` when `m | (2^t-1)` covers `x`'s window (`mcov`) | L9 |

The judge side of these (COORD-CT52, GDOM-X):
- **C1 `Car`.** A 64-bit `add`/`sub` of a register and another register or an immediate into it records `CmpFact::Car`
  (`judge_fact::gen`; `sound::car_ok`, opaque, ZF as `Res` and CF by `car_cf`; `sound_fact::lemma_car_gen`). The
  judge refines on it as on `Res`. An unsigned number moved by a constant whose window would cross zero gets the full unsigned
  window (`taint_ops::win8u`), so the immediate form's guard (`uvl`) holds where its carry is undecided.
- **`SlotImm`.** `cmpq $k, slot` on an exact 8-byte stack slot records `CmpFact::SlotImm { o, k }`
  (`judge_fact::gen`; `sound_fact::lemma_simm_gen`, the same `slot_cmp` as `Slot`). LLVM leaves a stack-passed length in
  its slot and tests it there. On a branch the judge cuts the length range of the view whose length the slot holds
  (`judge_ctl::refine_simm`, `sound_ctl_ref::lemma_refine_simm_ctl`); a slot of any other kind refines nothing. The slot
  keeps its claim, and the fact decides no condition (`fact_reg` is `rsp`). A store to memory drops it. Witness and
  controls: `tests/witness.rs::slot_imm`.
- **C3.** `post_alu` writes `alu_res`: a 64-bit `add` of a memory pointer and a length reads the length through `nvw`, so
  the sum is a pointer at that offset (`sound_alu_mov::lemma_alu_res_ok`).
- **C4.** `68 id` (`push imm32`, sign-extended) decodes as `Push { src: Imm }`; the push rule is unchanged.
- **NE-PT.** `x != y` with one side a point cuts the other as a compare with an immediate does (`judge_ctl::ne_pt`;
  `sound_ctl_ref::lemma_cut2_ctl`), so a constant-trip loop's `cmp %i, %n; jne` ends.
- **CAR-LEN.** After `sub $k, x` of a view's length (`len - k`, not `uvl`), `p_car` gives `len - k >= 0` on the
  no-borrow edge and `len - k <= -1` on the other (`gdom_prem::car_len_lf`, `gdom_edge::lemma_car_len_jcc`).
- **C7.** `x ^ y` of two numbers in `[0, 2^k)` is in `[0, 2^k)` (`judge_post::xor_hi`, `smear`;
  `sound_alu_mov_val::lemma_smear_xor`).

Every premise part and checker extension has a non-vacuity witness in `crates/ctasm/tests/witness.rs` (COORD-CT63
policy): a fixture `ginfer` certifies and `check_cert` accepts through gdom, and a control that lacks what the rule
needs and is rejected. The seed's premise has one builder, `gdom_cert::seed_prem_x`, for the checker and for infer.

### 16.4 j2, dead edges, Sh-as-Res

- **j2 (`gdom::j2_prem`).** On an edge whose `ne_lin` is `d`, `d != 0`. A witness of `±d <= 0` and of `d ≡ 0 (mod 2^t)`
  adds `±d + 2^t <= 0`. With `t = 0` this is the integer gap of a `!=`.
  `ne_lin` is a form with a constant (`LF`, COORD-CT65): L7-IMM adds `x - k` on the `!=` edge of `cmp x, k`.
- **WRAP-NE (COORD-CT65, `gdom::Wr`, `gdom_arith::lemma_wr_at`), j2's family.** From `d != 0`, `d ≡ E (mod 2^t)`
  (congruence witness), `E <= 0`, `E > -2^t` and `|d| < 2^t` (four Farkas witnesses), add `E + 1 <= 0`: `E = 0` would
  make `d` a multiple of `2^t` inside `(-2^t, 2^t)`, so 0. LLVM's strength-reduced bounds check (`neg len; add i;
  cmp $1; je`, der_shape_into) is the case. Infer: `infer_g::wrap_of` takes `E = d - C + r` from a congruence row `C ≡ r`
  meeting `d`, or from that row with one variable of `E` eliminated by another row naming it with coefficient ±1
  (`rax ≡ s + i`, `s ≡ -len`). Fixtures: `tests/infer.rs::wrap_ne_rule_fires` (the exec checker on the rule's
  premises) and `wrap_ne_cert` (an inferred cert `check_cert` accepts only through WRAP-NE; controls `cmp $2` and `not`
  for `neg`).
- **Congruences through the projection (COORD-CT68, infer only).** `infer_gfm::project` eliminates a `Pre` variable
  with no equality from the congruences by one naming it with coefficient ±1 (`cpivot`, the combination `cwit_ok`
  accepts) instead of dropping them; prefers an equality relating the variable to another over a constant one
  (`take_eq`), so `i` stays symbolic in `rax ≡ s + i`; and keeps each `Post` equality also as a congruence mod 2^64, so
  the next edge can pivot on it. `facts_of` stores congruences in one form (`canon_c`: terms sorted, first coefficient
  positive), so joins and covers match two paths' congruences. A join keeps one side's congruence when the other side's span it (`cspan`: Gaussian
  elimination on ±1 pivots; `s + s' ≡ 0` beside `s ≡ -L`, `s' ≡ L`), and a cover takes the combination as its witness.
- **J, a window snapped by a congruence (COORD-CT57, `gdom::jprem`, `gdom_arith::lemma_jprem_at`).** A witness
  `Snap` names a form `L` with `lo <= L <= hi` (two Farkas witnesses) and `L ≡ r (mod 2^t)` (a congruence witness),
  and ends `lo2`, `hi2` that are `≡ r` and less than `2^t` inside `lo`, `hi`. It adds `L <= hi2`, `L >= lo2`, and
  `L = lo2` when `lo2 == hi2` (an equality, usable by congruence witnesses; with `t = 0` a point window becomes one).
  An empty snap (`lo2 > hi2`) makes the edge dead. `jprem` is sequential (L7-IMM): J `k` is checked against the
  edge's premises plus J `0..k`'s (J `k` adds `pi` entries `2k`, `2k+1` past the edge's and `pe` entry `k`), so a J
  found before the projection can feed later ones. j2 comes after.
  - C8's no-wrap equality is an instance: after `sub x, o`, `x' ≡ x - o (mod 2^64)` (`p_rem`) with `|x' - (x - o)| <
    2^64` from the windows and a carry or compare fact snaps to `x' = x - o`.
  - **Window use (`Narrow`, `gdom_cert::wnar`).** A `To` witness may narrow the successor's unsigned number windows
    to bounds its premises prove (`nar_ok`) before the window order (`le_base`); `gdom_sound_cert::lemma_wnar_desc`
    shows the narrowed state still describes the step's result, so `st_gedge` also gives that `desc`. This is how a
    loop counter `add $4; cmp $256; jne` keeps the window `[0, 252]` that its `K[t]` load needs (sha256_block).
    - NUMB2: the narrowed window may also be signed, if it is narrower than 2^64. The premises read its
      representative, and a lower bound `>= 0` makes that the value itself (memcpy's `n - min(n, -dst & 7)` has the
      window `[-7, n]`, and its facts give `>= 0`). An upper end at or above the old window's needs no Farkas
      witness. Infer (`infer_g::sig_narrows`) narrows each such window that a projected row bounds below by `>= 0`.
    - PTR-NARROW: a pointer window into the image or one view may also narrow, of any width. Its premises read the
      representative, the least offset in the window that names the address; `val_ok`'s offset is at least that,
      so the representative meets the window's `lt` bound too, and it lies in the narrowed window. Infer
      (`infer_g::dnar`) narrows each such window that the edge's rows bound on both sides inside the old one, also
      from two-variable rows with the other variable's bound substituted (`one_step`: `x <= y + 4, y <= k`). This
      keeps copy_at's source pointer `rcx <= r13 + 4` bounded through `inc %rcx` (derive_secret, app_secrets,
      verify_data and hkdf_expand_label_into pass af275; master_secret's copy_at context does not yet).
    - NUMB3: the target's facts are compared (`tgt_cov`'s `compat`) with the narrowed successor `wnar(b, ws)`,
      not `b`, so a fact naming a narrowed register transfers (`gdom_sound_cert::lemma_wnar_nu2`: the narrowed
      successor reads every variable as `b` does). docs/rca/2026-12-18-ctasm-narrow-compat.md.
  - Infer's congruences (NUMB3): a variable with no ±1 congruence pivot leaves each congruence naming it with
    coefficient `2^z·odd` mod `2^min(t, z)` (`infer_gfm::cdrop`); an equality pivot with an even coefficient does the
    same for itself. `pair_snaps` also tries the sum and the difference of two disjoint small-modulus congruences.
    Together they carry memcpy's `rdi' ≡ dst + k (mod 8)` across `rep movsq` and snap `and $7`'s remainder to
    `rdx - 8·(rdx >> 3)`. No checker op: `cwit_ok` already admits both.
    - CONG3 (infer only): a join's unsigned number window widened to `2^64 - 1` is capped at the bound a fact
      `x <= L + c` and `L`'s window give, when the old and incoming windows lie under it (`infer_g::len_caps`, a
      widening threshold), so a loop counter's `inc` stays exact and keeps `x >= 1` (der_shape's `i + 1 <= L`
      load). An edge narrows each unsigned window that ends above its target's to the best one- or two-row bound
      (`infer_g::uns_narrows`, `infer_g::pick`); `nar_ok` checks them as before. NUM-C: a `cmov` destination's
      number window is narrowed by `dnar` too (`cmov_num`), from CMOV-MIN's facts, so memcpy's `cmovb` keeps the
      `[0, 7]` its cmp decided rather than the hull `[0, 176]` (`tests/witness.rs::cmov_min_narrow`). Caps can make an entry's facts
      lean on narrowed windows the edge's snaps do not see, so `ginfer` retries a root that fails after using
      them without them.
  - Infer (`infer_g::jsnap`): a J for each `Post`-only congruence row whose form has bound rows on both sides, and for
    each point window; joins carry a register's residue (two points or congruences, to their common power of two),
    and an entry's windows are snapped by its congruences. A congruence whose one-row snap fails is retried with a
    two-row bound (`snap_by2`, NUM-C: pkcs8's `r9 ≡ 0 (4)`, `r9 >= r8 - 3`, `r8 >= 4` give `r9 >= 4`). Infer's FM drops constants of `2^62` or more, so it finds
    C8's `2^64`-wide snap only when tighter bounds exist.
  - Infer before the projection (`infer_g::pair_snaps`, L7-IMM): for each congruence `L ≡ r (mod 2^t)` of the
    premises, a form `D` equal to `L` mod `2^t` coefficient-wise, bounded above and below by one premise or the sum of
    two, whose snap is a point: `D = lo2`. This is memset's tail (`and $7`: `x - 8·(x >> 3) - (x & 7) = 0`), which the
    projection loses because it drops the `Pre` congruence first. `jsnap` then runs on the projected rows.
- **Dead edge.** `Dead { w, js }` replaces the prototype's bot (`js`: J's premises first). Infer finds one from a constant premise
  (`const_dead`), a J snap, or (NUM-C, `infer_g::win_dead`) a refined register's two-row bounds that cross.
- **EMPTY (COORD-CT65, `gdom_prem::empty_w`).** A register's unsigned-number or pointer window with `lo > hi` describes
  no value (`sound::val_ok`); `bnd` gives it the premise `1 <= 0`, so an edge NUM refines to an empty window (an
  infeasible `jcc` edge) is `Dead` (infer: `infer_g::const_dead`). Fixture: `tests/infer.rs::empty_window_kills_edge`.
- **Sh-as-Res.** A shift's ZF read from its result is a judge rule (`judge_fact::gen` gives `Res` for a 32- or 64-bit
  SHL or SHR into a register by a constant count whose masked value is not 0; `sound_fact::lemma_res_sh`). Its gdom
  side is `p_edge`'s `Res` case. It belongs to L7's fill.

### 16.5 Lemmas (`gdom_sound::st_*`, frozen statements)

Each lemma's statement is an open spec predicate `st_X()` (`forall … requires ==> ensures`), and `st_gdom()` is the conjunction of L1 to L9. A fill proves `proof fn lemma_X() ensures st_X()`, and the composition is proved from `st_gdom()`. No escape is needed and nothing is unverified.

| lemma | statement | est. lines |
|---|---|---|
| L1 `lemma_glin_cat`, `_sc`, `_emod`, `lemma_prem_cat` | linear forms add, scale, vanish or divide when their coefficients do | 120 |
| L2 `lemma_farkas`, `lemma_farkas_dead` | premises holding and `farkas_ok` give the target; `farkas_dead` gives false | 150 |
| L3 `lemma_cwit`, `lemma_j2` | congruence combination; j2's premise holds | 150 |
| L4 `lemma_p_pre`, `lemma_gmean` | entry facts over `Pre`; a target's `Post` value is its value in the target entry (`sound_rel::lemma_val_eq`); `le_opaque` is this: a variable not `tgt_ok` carries no target fact | 100 |
| L5 `lemma_p_xfer` | exact effects (`sound_rel_alu::lemma_exact`, the spill and reload proofs of `sound_rel_mem`, `rep` from `sem_str`) | 250 |
| L6 `lemma_p_frame` | unwritten variables keep their value (the kill sets' proofs in `sound_rel_mem::lemma_rel_kill`, `sound_rel_alu`, `sound_rel_keep`) | 100 |
| L7 `lemma_p_edge` | compare outcomes (`sound_rel_ref`'s), test/Res, cmov, `ne_lin != 0`; Sh-as-Res's judge rule | 160 |
| L8 `lemma_p_bound` | windows as facts (`val_ok`, `lemma_rep_eq`, `lens_ok`) | 100 |
| L9 `lemma_p_rem` | remainder, quotient (`lemma_rel_gen_shift`), 64-bit wrap | 100 |
| `lemma_g_steps`, `lemma_gedge`, `lemma_gseed` | the obligation from L1 and L4 to L9; one covered edge from L2, L3 and L4; the seed | 200 |

The total is about 1430 lines, plus the exec checker (§16.8).

**L10 (call summaries) has no signature.** Calls are inlined into the judge's contexts, so `p_frame` and `p_xfer`
already carry callee-saved facts through the callee's body. It is added only if summaries land.

### 16.6 R-A1 to R-A3 for the general domain

- **R-A1 (meaning).**
  - A fact holds iff `glin(val, ts) + c <= 0`, with `val` read under the state's own `AbsVal`.
  - A target fact may name only variables that are `compat` from the successor to the target entry (`tgt_ok`), so its
    value is the same under both (`lemma_val_eq`).
  - Facts across classes are fine, because every variable is an integer.
- **R-A2 (transfer).** Every premise is one of these, each holding by its lemma:
  - an entry fact (by induction);
  - a frame equality (L6), only for variables outside the instruction's kill set;
  - an exact-effect equality (L5);
  - an edge fact (L7);
  - a window fact (L8);
  - a remainder fact (L9).
  A written variable with no equality appears only as a `Pre` variable that the witness must cancel. That is all
  "killed" means. A call kills what the kill sets say (R-A2 of §15.6, unchanged).
- **R-A3.** L1 to L9 (`st_gdom`) are used by `lemma_g_steps`, `lemma_gedge` and `lemma_gseed`, and those from the
  cutover's step lemma (§16.7). Nothing goes into `tools/proof-uncalled.txt`.

### 16.7 Loop bounds, cutover, retirement

- **Loop bounds** (NUM-A4 maxima).
  - Facts per entry: ≤ 300, and 1383 on pkcs8 with infer's octagon seeds.
  - Terms per fact: ≤ 4, and 6 on pkcs8.
  - Congruences: ≤ 35.
  - Premises per edge are ≤ facts + 2·|vars| (frame) + 2·(16 + |stk| + |lens|) (windows) + 6.
  - A witness has at most the premise count of entries.
  - The exec checker's sums are O(witness × terms) per target fact, in i128 with checked arithmetic. Overflow rejects
    the cert.
- **Cutover** (after the fills and infer's gdom certs).
  - `judge_mem::span_rel` and `judge_sse::rep_rel` read their span fact from the entry's `GRel`: a fact of the entry
    that dominates it. The span fact itself is what infer adds to the entry.
  - NUMB2: `span_rel`'s lower end may also come from a fact, `span_lo_fact` (`reg_lo - d - b - x·s <= 0`, i.e. the
    access starts at or above the region's start), when the windows leave it open: an index whose window reaches
    below `-d` but whose facts keep `x·s + d >= 0` (an `add $16` with no carry, then `-16(%rdi,%rax)`). Infer's
    `mirror` adds it as a candidate span fact beside the upper one. Proof: `sound_rel_acc::lemma_span_lo_lin`.
  - The soundness invariant `desc ∧ rel_ok` becomes `desc ∧ grel_ok`, using `lemma_gseed` at the root and
    `lemma_gedge` per step.
  - `gdom_sound::gctx` and `g_one`'s antecedent carry `rel_ok` until then (COORD-CT50): `judge_mem::acc` may bound
    a store's or a load's slot by a span fact of `a.rel`, so L5 and L6 need it. At the cutover that `rel_ok` becomes
    `grel_ok`, with the span facts read from `g`.
  - `GEnt.rel` moves into `AbsState.rel`.
  - **As built (CUTOVER, ruling CUT-R1).** Both domains stay until retirement; a cert picks one by `g`.
    - `g` empty: `cert_ok` is the NUM form (`covered`, `ok_at`) as before.
    - `g` nonempty: `cert_ok` drops `covered`/`ok_at` and rests on `gcert_ok`. `gedge_ok`/`gseed_ok` order states by
      `le_base` (windows, kinds, taint), and each entry also proves `rel_in(at[k].rel, g[k].rel)`: the entry's NUM
      facts are among its `GRel` facts (`fact_lf`) and it has no congruences. So `grel_ok ⇒ rel_ok`
      (`sound_gthm::lemma_rel_in`), which carries the span facts `span_rel`/`rep_rel` read, and L5/L6 keep their
      `rel_ok` antecedent unchanged.
    - Soundness for `g` nonempty: `sound_gthm::lemma_cert_ct_g`, the run induction over `desc ∧ grel_ok`.
    - Infer (`infer_g`, `infer_gfm`): the transfer is Fourier–Motzkin projection of `gprem_x`'s exact premises
      onto the Post variables, with provenance, so each kept row is its own Farkas witness (gcd-normalised, so the
      CG rounding is used). Join keeps the facts the other side entails, and widens after 6 joins. An entry whose
      memory operand fails on windows gets the strongest entailed span fact, in both `g` and `at.rel`. Emission
      checks every witness with the checker's own `farkas_x`/`cwit_x`/`dead_x`, drops the facts no witness
      covers, and repeats. `infer` tries the NUM path first and falls back to gdom when `check_cert` rejects it.
    - INF-7 (infer only). An entry records no stack slot more than 128 bytes below `rsp` (`infer_norm::live_x`), and
      the return chain that keys entries ignores return addresses there: dead frames neither fill the facts an entry
      keeps nor split its entries. A round of emission makes the witnesses only of entries that lost facts since; a
      dropped fact's witnesses into its entry go with it (`cut_all`). Emission has its own fuel and says when it is
      gone (docs/rca/2026-12-22-ctasm-dead-slots.md, docs/rca/2026-12-22-ctasm-emit-fuel.md).
      A join proposes the bound by a view length of each number that is a different point on each side (`point_links`),
      and an edge narrowed to its target's window is repeated when the join widens that window
      (docs/rca/2026-12-22-ctasm-point-links.md).
    - INF-8 (infer only). The link `L(i) + c <= L(j)` of two view lengths is derived at every conditional jump
      (`view_links`) and is the first fact an entry keeps, as no step can end it (docs/rca/2026-12-22-ctasm-view-links.md).
      The three hkdf roots it left open are §17's.
    - INF-9 (infer only). `cong0` also reads a congruence on the `!=` form's variables that two rows give together
      (`cong_in`), and a target fact's repeated variable is summed before its witness is searched (`post_of`)
      (docs/rca/2026-12-22-ctasm-cong-cancel.md). SUB-NB: `n = b - a` with no borrow becomes the equality `n + a = b`
      (`pair_snap`, by J: `n + a <= 2^64 - 1` and `n + a ≡ b` leave one multiple of 2^64), so `&s[a..b]` keeps
      `b <= s.len()` (docs/rca/2026-12-22-ctasm-sub-noborrow.md).
    - Octets out of line (source, no rule). `crypto::bytes::{byte_at, byte_or0, byte_put}` hold their bounds compare beside
      the one load or store, on the same index register, so a loop that uses them needs no relation between its counter
      and a length. `copy_at`, `gcm_sel`'s loops and `seal_ct_into`'s go through them; `sha256::load_block` and
      `gcm::ctr_block` are out of line for the same reason, since a judge that accepts one inlining and not another makes
      a root's verdict hang on LLVM's cost model.
    - Stops of pending roots, measured 2026-12-22 (check_nodes and the hkdf roots: §17). seal_ct_into: the header copy is
      vectorised (`byte_at` avoids it), then `w[0]` is guarded by `cmpq $0, slot`, for which `CmpFact` has no form.
    - LOADER2 (infer only). A span fact FM's capped component misses (many length facts) is found by `chain`, a
      goal-directed search: at most three non-window unit rows, windows first, then rows that shorten the residue,
      then two-term rows (16 tries a step). `mirror` uses it after FM, also with each two- or three-term congruence its
      windows hold within one period as an equality (`cong_rows`); `gap_of` (j2) and the cover test use it too. An
      edge snaps a `lea`'s three-window congruence by the sum of its terms' bounds (`sum_bound`, `len_sum`). A join
      that changes nothing is not queued again.
- **Retirement.**
  - **When:** once gdom's check is proved and infer's gdom certs pass every root that passes today (rsa_arith_ok
    included). This leaves one domain in the trusted checker.
  - **Goes:**
    - `rel.rs`'s `Term`, `Fact`, `Cong`, `NumRel`, `lin`, `holds`, `cong_holds`, `rel_ok`, `fact_compat` and
      `rel_post`;
    - `rel_ops.rs` whole;
    - `rel_x.rs` whole;
    - `rel_alu.rs`'s `Upd`, `upd`, `rw*`, `rest_keep`, `gen_eq`, `const_*`, `aff_cong`, `gen_cong` and
      `rel_post_alu`;
    - `rel_ref.rs`'s `keep_*`, `ne_*`, `gen`, `add_facts` and `rel_ref`;
    - `rel_mem.rs`'s `keep_f`, `kept`, `eq_facts`, `cong_copy` and `rel_post_mem`;
    - `rel_keep.rs`'s `rel_post_keep`;
    - `span_rel_x.rs`'s `unit_got_x` path;
    - the 3-term parts of `taint_ops::le_cert` (`rel_le_cert`) and `judge::covered`'s `r`;
    - `sound_rel.rs`'s `lemma_fm_comb`, `lemma_rel_le`, `lemma_rel_steps`, `lemma_cong_*` and `lemma_rel_join`;
    - `sound_rel_alu.rs`'s `lemma_rel_*`, `lemma_cong_alu` and `lemma_cong_and`;
    - `sound_rel_keep.rs`, `sound_rel_mem.rs` and `sound_rel_ref.rs`, except the helpers L5 to L7 call (moved
      beside them);
    - `sound_rel_acc.rs`'s `lemma_unit_holds`, `lemma_desc_rel` and `lemma_agree_rel`.
  - **Stays:** `Var`, `val`, `nu`, `rep`, `var_av`, `compat`, `win_le`, `aff`, `ex`, `wd`, `shr_t`, the kill sets,
    `eq_mem`, `cmp_vars`, `uv(l)`, `lemma_rep_eq`, `lemma_val_eq` and `lemma_exact`.

### 16.8 Exec checker and fill split

The interface stubs return "reject":
- `gdom_cert::gok_at_x` and `gseed_x` (SC-STUB `sc-ct-asm`).
- Each premise builder (`Option<PremX>`, `None` = reject) in its fill's file.

`gcert_x` is real. It accepts an empty `g`, which is all infer emits today.

| fill | files (sole owner) | lemmas and exec fns | calls (owner, status) | est. |
|---|---|---|---|---|
| G1 arith | `gdom_arith.rs` (new), `gdom_check_x.rs` | L1, L2, L3; `farkas_x`, `dead_x`, `cwit_x`, `j2_prem_x` | none | 420 + 250 |
| G2 effects | `gdom_eff.rs` (new), `gdom_eff_x.rs` | L5, L6, L9; `p_frame_x`, `p_xfer_x`, `p_rem_x` | `lemma_exact`, `lemma_rel_kill`, `lemma_rel_gen_shift`, `lemma_val_eq` (all exist) | 450 + 250 |
| G3 edge | `gdom_edge.rs` (new), `gdom_edge_x.rs` | L4, L7, L8; `p_pre_x`, `p_edge_x`, `ne_lin_x`, `p_bound_x`; Sh-as-Res in `judge_fact`/`fact_x` | `sound_rel_ref` helpers, `lemma_rep_eq`, `lemma_val_eq` (exist) | 360 + 250 |
| G4 compose | `gdom_sound_cert.rs` (new), `gdom_prem_x.rs`, `gdom_cert.rs` bodies | `lemma_g_steps` (`ensures g_steps(e)`), `lemma_gedge` (`st_gedge(e)`) and `lemma_gseed` (`st_gseed(e)`), each `requires st_gdom()`, so there is no wait on G1 to G3; `gprem_x`, `gok_at_x`, `gseed_x`; `lemma_st_gdom() ensures st_gdom()` once G1 to G3 merge | G1 to G3's lemmas through the trait; their exec builders after merge | 200 + 250 |

**Why predicates, not a trait.** A trait `GdomProof` holding the signatures was the first form. With it in the crate,
`seed_wit::lemma_loc_val_stack` (a `nonlinear_arith` proof, 1.76M) exceeded rlimit 4 (12.0M). Removing only the
trait restored 1.76M. The statements as spec predicates freeze the same content, with no such effect.

**What each fill finishes.**
- **Proofs.** It proves its `st_X` predicates. Its exec builders replace the SC-STUB bodies in its own `*_x.rs` file,
  with the ensures unchanged.
- **Dependencies.**
  - G1, G2 and G3 do not depend on each other.
  - G4's proofs depend only on the predicates.
  - G4's `gprem_x` calls G2's and G3's builders: it is written last, or against their signatures, which are frozen
    here.
- **G3 also owns Sh-as-Res.** That changes the judge's flag fact for shifts, in `judge_fact.rs` and `fact_x.rs`.
  Those are judge files outside gdom; that is G3's only file outside the gdom set.

## 17. Facts kept per call path (INF-10; infer only)

**The defect.** `byte_at`'s load, two calls below hkdf_expand_into, is in bounds only by `L1 + 33 <= L2` (`info.len() + 33
<= buf.len()`), which the root's own guard states before the first call. Every entry had it derivable once and lost it on
the way: (a) on the first path `L1`'s window is `[0, 0]` and gives the fact, so the edge dropped it as redundant, and the
later joins, which widen that window, had nothing to keep; (b) the projection wrote it over registers equal to the lengths,
which the next steps kill; (c) a class of `n` equal variables took up to `n(n - 1)` of the entry's 64 rows. Ranking the 64
differently, or doubling them, moves the stop and does not remove it: the relation has to be stated, not selected.

**What a fact is keyed by.** Entries are already one per `(pc, return chain)` (`chain_eq`), so a fact held at an entry is
held per call path. Inside an entry two shapes get a key of their own:

- *Zone*: an ordered pair `(i, j)` of views. The entry holds at most one offset `c` for it, `L(i) + c <= L(j)`, and states it
  also where the windows give it. A length never changes in a run, so no instruction ends the fact.
- *Star*: a class of variables equal up to constants is written by its longest-lived member (a length, then the highest
  stack slot, then a callee-saved register, then any other): two rows for each other member, and every other row names the
  class by that member. A fact between two frames is then over what outlives the callee, whatever registers carry it now.

**How a step keeps them.** Facts and congruences over variables the instruction does not write pass the edge as they are
(their frame equalities are the witness) and take no part in the projection.

**How a join keeps them.** Zone: the weaker offset of the pair, weakened at most `ZW` = 32 times and then dropped. Star: two
variables stay in one class where both sides have them in one class at one distance; a class can only split, at most once a
member, so this needs no widening and loses nothing. Any other fact is first written over the joined classes' names and
then kept when the other side entails it, so a fact is not lost for being spelt differently on the two paths. The windows
the join snaps to a congruence are taken only while they hold both sides.

**What bounds their number.** For `n` views and `v` live variables: at most `n(n - 1)` zone facts (30 for the six views of
the largest root) and `2(v - 1)` star rows. What is left of `FCAP` = 64 goes to the ranked facts as before. Termination:
each zone offset weakens at most 32 times, each class splits at most once a member, the rest is under the old widening
(`GW`) and the run's fuel.

**What the judge must check in addition: nothing.** Every row above is an ordinary fact of the certificate, with the Farkas
witness `gdom_cert` already demands on each edge into the entry; the statement, the rules and the certificate's form are
unchanged. A wrong inference is a reject.

**By hand, on hkdf_expand_into (the smallest of the four).** Views: `L0` = prk, `L1` = info, `L2` = buf, `L3` = out. The guard
`info.len() + 33 > buf.len()` returns, so its fall-through has `L1 + 33 <= L2`: zone `(1, 2) = 33`.

| step | facts at the entry | why it holds |
|---|---|---|
| call `copy_at(buf, at, info)` | zone 33; star `rcx = L1`, `rsi = L2`, slots of the root's frame `= L1`, `= L2` | the pushes and moves write neither length |
| `copy_at` loop head, first visit | `k = 0`, `L1` in `[0, 0]`: the window gives zone 33, and it is stated | zone facts are not dropped as redundant |
| loop head, back edge | `L1` in `[1, 2^47]`, zone 33 on both sides: the join is 33 | the weaker of 33 and 33 |
| call `byte_at(info, k)`, `k < L1` | zone 33, star in the caller's saved slots | the same entry key: chain root, `copy_at` |
| return, store `buf[at + k]`, `at <= 33`, `k + 1 <= L1` | `at + k + 1 <= 33 + L1 <= L2` | one zone row and two unit rows |
| the hmac and sha256_cat calls after it | zone 33 | no step ends it |

Two causes of loss are not joins, and were found on the way: LLVM merged `copy_at`'s redundant guard with the loop test into
`seta`/`sete`/`or`, and walked `lens_ok`'s two tables by `16 * k | 8`. Neither shape gives a linear fact. The guard is gone (each
store has its own compare), `copy_at` and `lens_ok`'s `range_len` are functions of their own; a rule for `or` would have been
new judge code for two sites.

**Other changes the roots needed** (all infer): one fixpoint is run, not two (its certificate is tried at the depth it needs,
and the second pass is the fallback); a queued entry is queued once, as it stands; the cover test reads a fact over the
other side's class names before any search, and bounds its chain search (`CFUEL`); two opposite rows with a positive sum make an
edge dead (`pair_dead`); a widened length window ends at 2^47 (`LEN_MAX`).

### 17.1 What `check_nodes` added (infer only)

`check_nodes` is trial arithmetic on 512-byte big numbers on the stack, over a list of ranges: long counted loops, copies by
`memset`/`memcpy`, and element pairs. Each item is a way a needed row was not found, or was found and lost.

*Which facts an entry keeps.*
- A definition (`d = a·x + c`, one variable by the others) stands outside `FCAP`; a sum of three or four terms that defines a
  pointer register does too, at most `SUMS` = 2 of them (`sum_pass`: `rdi + tail = dst + n` in memset).
- At most a few bounds on one set of variables (`few_bounds`): a projection leaves 91 slopes between two counters.
- The end of a `rep` span is stated from any sum over the pointer and the count, its other terms at their windows' ends or at a
  bound the facts give (`rep_fact`, `end_in`): rsa_arith_ok's `memset` has the count in `[1, 2047]` and the fact `<= 1537`, and with
  the window alone its span reached the root's stack arguments.
- A spilled base pointer at one offset is written as that offset in a fact of three terms or more (`less_bases`): the slot
  dies with its frame, and `p + n - base <= len` died with it.

*How a join keeps them.*
- A fact whose variables sit at points on the other side holds there without a search; so does one whose remaining terms do
  (`at_points`, `minus_points`). A widening join (depth `GW` and later) takes the successor's facts only this way.
- The first joins of an entry search (`ent_in`, at most `JFUEL` = 10,000 steps a fact); later ones look one row away (`near`). Of
  10,203 facts found on `prod_eq`, 99.9 % took under 5,500 steps, and a fact not found took 88,000: the cap is where the
  time was.
- `loose` facts wait for the later `turn`s of a join, so the exact ones fill the cap first.

*How a window grows.* Only over a backward jump. The thresholds are the constants of the loop's compares (`loop_consts`), the
ends the entry's own facts give (`fact_thr`, for pointers and slots too), the largest length, and 0; a counter that runs down
from 0 keeps its sign by two steps (`below_zero`).

*How the projection keeps an equality.* The pivot is an equality with coefficient ±1 and two terms before a longer one:
a longer pivot mixes its other variables into every row left, and `L5 = 16·n` came out as `L5 + L4 = 16·n + 16·m`.

*Which entry an edge goes to.* The emitted certificate may hold several entries for one path (points kept apart). An edge goes to
the first that covers it, and when none does to the one that covers most of its facts, not to the first tried.

### 17.2 Judge rules added with it

Each is a premise or a kept relation proved from the step's semantics; none changes the statement. Witness and control in
`crates/ctasm/tests/witness.rs`, named in brackets; the judge before the rule rejects each witness.

| rule | gives | lemma | witness |
|---|---|---|---|
| PUSH-MEM | `push m` of a named slot copies it | `sound_rel_keep` | `push_mem_copy` |
| AND-IMM | `and $-2^t, d`: `d' <= d`, `d' ≡ 0 (2^t)` | `gdom_edge_and::lemma_edge_and` | `and_imm_neg` |
| AND-32 | 32-bit `and $k` and `mov` are masks of the whole register | same | `and32_mask_loop`, `mov32_copy` |
| ADD-SLOT | 64-bit `add`/`sub` of a named slot, exactly | `gdom_eff_slot` | `add_slot` |
| ADD-MOD | an affine value mod 2^64 whose pointer bases cancel | `gdom_eff` | `add_mod_wrap` |
| BORROW | the sign of a difference on the `jb`/`jae` after its `sub` | `gdom_bor` | `borrow_sign` |
| CMP-KEEP | a compare that cuts nothing leaves a signed window | `sound_ctl_ref::lemma_putk_ok` | `cmp_keep_imm`, `_reg`, `_slot` |
| RMW-KEEP | a read-modify-write of memory writes no register | `sound_rel_keep::lemma_fk_rmw` | `rmw_keep` |
| NUMB5, CONG-MOD, BND-SIGNED | a narrowed window and a congruence over a number whose window starts below 0, by its representative | `gdom_sound_cert` | `numb5_down` |
| Dead with J2 | an edge dead by a disequality's two halves | `gdom_sound_cert` | `dead_ne` |

The shipped build turns LLVM's loop and SLP vectorisers and runtime unrolling off (`.cargo/shipped.toml`): a vector epilogue needs
residues of the trip count at every use, and each unrolled copy its own facts.
