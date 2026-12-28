# x86 model: tasks

One row is one session and one `docs/carryovers.tsv` id; the design is `docs/x86/design.md`. The contract of a task is
the signature, `requires`/`ensures` and doc comment of each fn marked `// SC-STUB: <id>` in its module.

**Rules**
- A session edits its own module, its own carryover row and nothing else in `crates/x86`. A task that outgrows its file
  adds `crates/x86/src/<module>_*.rs` and one `pub mod` line in `lib.rs`.
- The signatures are frozen. A contract that cannot be met, or that states the wrong thing, is reported, not edited.
- Filling a spec stub is writing the CPU's specification: each clause cites the SDM Vol. 2 page it transcribes. A form
  with no source to cite stays refused (`None`).
- "ctasm" is `origin/phase-sc-ctasm` at 18ce0032, directory `crates/ctasm/src/`. Move bodies, do not retype them.
- Counts are instructions in the binary of design §10. They set priorities inside a task, not its end. Section 9 of
  `docs/x86/inventory.md` lists every operand form a group must decode.
- `str` and `atomic` occur only in std and in `compiler-builtins`: do them last.
- `MState` has a field `df` that ctasm's has not: write moved literals as `MState { .., ..s }`.

**Every instruction group fills four stubs**: `dec_G` and `exec_G` (spec), `dec_G_x` (right when it answers) and `exec_G_x`
(equal to the spec). Done means: no marker left, every form of the group in the binary decodes, `scripts/quick.sh x86` ok.

## Status

Filled on `phase-x86-fill`: `prim`, `xstate`, the nine groups, `elf`, `sys`, and `entry_rel`/`exit_rel` of `abi`. The
differential test and the decoding of the shipped `.text` are `crates/x86/tests/diff.rs` and `decode_all.rs`. `mem` is proved, `check_mem` included.

Done on `phase-x86-rt` (`docs/x86/runtime.md`): `rt` and `doit`. The static executable imports nothing; the allocator, the system-call
wrappers and `_start` are proved on their bytes; `crates/x86/tests/image.rs` runs `check_mem`, `check_alloc`, `check_sys` and `check_boot` on it.
The std build is still the default.

Done on `phase-x86-mir` (`docs/x86/mir.md`): `mir`. `eff_run` is filled, agreement with `sem` is proved, and all 14351 functions that `rt_start`
reaches in the static executable have a meaning.

Done on `phase-x86-lead`: the stack bound (`stk`, `runtime.md` §7), the statement of the whole executable (`whole`, `landing.md` §1), the shipped flags.

Open: `tv`; rows for functions that allocate or make system calls (`landing.md` §2).

**Verus: `hide` costs.** Each `hide(f)` in a fn adds a disjunct to a quantifier that Z3 instantiates for every definition in scope, about 2,000 in this crate: up to
11,000,000 of rlimit for a fn whose proof needs none of it. Hide what makes a proof diverge, and nothing in a short lemma.

Findings on the frozen contracts, reported and not edited:
- `ecdsa::reduce_n` of the std build does not keep the psABI, and `der::tlv` leaves rax without the result area's address (design §8.5).
- `sys_post` of `exit_group` lets the run go on, so the image needs a UD2 after that SYSCALL. `tv_exit::check_exits` now finds every SYSCALL
  of a piece of code, at any byte offset, and lists those no UD2 follows; after the others a run with 231 in rax faults (`tv_exit::over`). The gate
  (`cl-x86-land`) must call it on every executable segment and accept no address but the general wrapper's (`rt_sys6`), whose callers must then
  be shown never to pass 231: that is the `eff` rows' part.
- `sys` has no row for mprotect, without which a position-independent image cannot become `loaded` (RELRO). The static image
  is therefore linked for fixed addresses and needs none (`docs/x86/runtime.md` §4).

- `zeroext`: rustc's callees read bits 8 to 31 of a `bool` argument, which the psABI leaves open. `abi_pass::extended` now makes clear bits the caller's
  obligation, as a clause of `entry_rel`, and so a fact at the callee's entry. `tv_zext::extended_x` is the caller's check: a CALL row that does not pass it is refused.
  rustc marks only `bool`-like scalars (`Scalar::is_bool`), on x86-64 no `u8`, `u16`, `i8` or `i16`.

## Order

1. `prim` and `xstate` first: every `dec_*_x` calls the one and every `exec_*_x` the other. The spec halves of the groups do
   not wait for them.
2. In parallel: the nine groups, `elf`, `sys`, `abi`; `rt` beside them.
   `mem` after `prim`, `mov`, `alu`, `ctl` and, if it copies by XMM, `sse`.
3. `diff`, one group at a time as it lands.
4. `tv`, once `abi` is filled. Its first step is an interface of its own (below).
5. `mir` can start at once, in `crates/ctmir`; `live` after `tv`'s interface; `land` last.

## Model

| Id | Module | Scope | Count | Source in ctasm (lines) |
|---|---|---|---|---|
| cl-x86-prim | `prim.rs` | exec twins of prefixes, ModRM/SIB, immediates; the specs are filled | all | `decode_core.rs` (552); add LOCK and FS |
| cl-x86-xstate | `xops.rs` | trait `XOps` implemented for `Ops`: exec twins of `ea`, `read_mem`, `write_mem`, `read_opnd`, `write_opnd`, the flag functions, `cond` | all | none |
| cl-x86-alu | `grp_alu.rs` | ADD OR ADC SBB AND SUB XOR CMP TEST | 35,276 | `sem_alu.rs` (102), `decode_alu.rs` (330) |
| cl-x86-mov | `grp_mov.rs` | MOV MOVZX MOVSX MOVSXD MOVABS LEA XCHG; FS loads | 85,603 | `sem_mov.rs` (66), `decode_mov.rs` (508) |
| cl-x86-ctl | `grp_ctl.rs` | PUSH POP CALL JMP Jcc RET UD2 SYSCALL NOP PAUSE ENDBR64 | 60,447 | `sem_ctl.rs` (117), `decode_ctl.rs` (467), `decode_call.rs` (99) |
| cl-x86-shift | `grp_shift.rs` | SHL SHR SAR ROL ROR RCL RCR SHLD SHRD | 3,232 | `sem_shift.rs` (74), `decode_shift.rs` (309), shift helpers of `sem_core.rs` |
| cl-x86-arith | `grp_arith.rs` | INC DEC NEG NOT BSWAP MUL IMUL DIV IDIV; new: CBW CWDE CDQE CWD CDQ CQO | 3,340 | `sem_arith.rs` (107), `decode_arith.rs` (467) |
| cl-x86-flag | `grp_flag.rs` | SETcc CMOVcc BT BTS BTR BTC; new: BSF BSR TZCNT | 3,422 | `sem_flag.rs` (147), `decode_flag.rs` (292) |
| cl-x86-sse | `grp_sse.rs` | the XMM moves, logic, integer lanes, shuffles, shifts; the last row of `isa::Sse` is new | 10,573 | `sem_sse.rs` (303), `decode_sse.rs` (388) |
| cl-x86-str | `grp_str.rs` | REP MOVS, REP STOS in both directions, CLD, STD | 48 | `sem_str.rs` (89), `decode_str.rs` (168) |
| cl-x86-atomic | `grp_atomic.rs` | LOCK with INC DEC XADD CMPXCHG and the ALU forms | 93 | none; reuse `grp_alu`'s and `grp_arith`'s effects |
| cl-x86-elf | `elf.rs` | ELF reader and its spec, `loaded`, `code_of` | 1 file | `elf.rs` (881), `elf_v0.rs` (98) |

Notes:
- **mov**: XCHG with memory locks by itself (SDM Vol. 2, XCHG); in one thread that changes nothing. Bytes through
  `byte_opnd` for AH, CH, DH, BH (61 uses).
- **arith**: `F6`/`F7` with /0 or /1 is TEST and goes to `alu` (`decode::fam`). DIV faults on zero and on overflow.
- **Prefixes**: std has MOV with redundant 66 prefixes and REX.W, which decides the width (SDM Vol. 2 §2.2.1.2).
- **atomic**: a failed CMPXCHG still writes the old value back (SDM Vol. 2, CMPXCHG), so it leaks a `Wr` either way.
- **leak.rs**: the group that adds a form reads it against Intel's list and changes its row there from `false` if the
  list names it. This is the one shared file. Take one row per change, and quote the list's mnemonic.
- **sse**: more than one session's work if the new row is included; split by `isa::Sse` lines into `grp_sse_*.rs`.

## Claim

| Id | Module | Contract | Needs |
|---|---|---|---|
| cl-x86-mem | `mem.rs` | our own `memcpy`, `memmove`, `memset`, `bcmp`: `mem_code`, `mem_leak`, `check_mem`; the contracts `mem_pre`, `mem_post`, `mem_row` are written | groups `mov`, `alu`, `ctl`, `loaded` |
| cl-x86-sys | `sys.rs` | `sys_pre`, `sys_post`, `sys_args`, `io_abs` for each system call of design §6; each `sys_post` satisfiable from `sys_pre` | |
| cl-x86-abi | `abi.rs` | `entry_rel`, `exit_rel`: value representation of `ctcore::sem::Val` at rustc's layouts, pass modes, disjointness, frame | pass modes and layouts in the dump |
| cl-x86-tv | `tv.rs` | `check_table`, `check_cert`, `leak_o`, `lemma_table_sound` | the model, `abi`, `mem`'s contracts |

**`mem`**: the code goes into the image by `global_asm!`; its source is not trusted, since `check_mem` reads the image. No
REP STOS, no early exit in `bcmp`, no stack use. Copy 16 bytes at a time with MOVUPS and the rest by bytes, or simpler; a
benchmark against glibc's on 1,200-byte datagrams goes into the report.

**`tv`**: the interface and the checker for `fn_refines` rows are in place (design §8). Left, each a module of its own:

| Work | Files | Needs |
|---|---|---|
| CALL to another row, direct and through a GOT slot, with aggregate results, exclusive regions and `&mut` parameters, and CALL to `memcpy`, `memmove`, `memset` with a constant length: done. Left: tail jumps (`calls.md` §4) | `tv_step_call.rs`, `tv_callee.rs`, `tv_call.rs`, `tv_back.rs`, `tv_wrote.rs`, `tv_memcall.rs`, `tv_words.rs`; `tv_run.rs`, `tv_kont.rs`, `tv_same.rs` | |
| results and parameters that are tuples, structs, enums; the indirect result area: done (design §8.5) but for arguments past the sixth register | `tv_layout.rs`, `tv_exact.rs`, `tv_par.rs`, `tv_entry_at.rs`, `tv_ret.rs`, `tv_res.rs`, `tv_fork.rs` | |
| `Box`, `Vec`, raw pointers, drops: rows over byte memory | `bytes.md` | `eff.rs` |
| jump tables and constants of the image: done | `tv_rom.rs`, `tv_step_ro.rs`, `tv_case.rs`, `tv_lows.rs` | |
| ADC, SBB, SAR, 128-bit MIR integers, MUL | done (design §8.4) | |
| SSE as pairs of terms | done for whole words; lanes stay refused (design §8.3) | the shipped flags, below |
| Done (design §8.4): DIV, `/` and `%`, LLVM's multiplications for them, shifts of `u128` by a variable and by CL, checked `u128` `*` | `tv_step_div.rs`, `tv_rule_div.rs`, `tv_mir_div.rs`, `tv_step_shcl.rs`, `tv_wide_sh.rs`, `tv_wide_mul.rs` | |
| `&mut` parameters and stores outside the stack: done but for stores at an index only bounded | `tv_mem.rs`, `tv_shape.rs`, `tv_mir_loc.rs`, `tv_step_wr.rs`, `tv_step_rmw.rs`, `tv_log.rs`, `tv_entry*.rs`, `tv_ret.rs` | |
| `eff` rows, over `sem_eff` (`calls.md` §2) | new files | cl-x86-mir |
| the producer | unverified, outside this crate's proofs | |

**What the checker takes of the static executable** (`tests/tv_forms.rs` by instruction, every state known, so a refusal is of the form;
`tests/tv_survey.rs` runs the checker). All 584 functions of our nine crates have accepted forms only, but for CALL, UD2 and indirect jumps; 474 have none of
those three either. Of all 798 functions of `.text` it is 793 and 642: the others have BSR (2), SYSCALL (2) and the two DOITM forms, all in proved assembly or in
`core`. Before ADC, SSE moves, DIV and the build without LLVM's vectorisers it was 318 of 640.

**The interface of `tv`'s ends**, for `tv_entry.rs`: a `&mut` parameter or the result area is a region `Rg` with `x: true` (`arg` the parameter's
number, for the result area the parameter count) and `len` `One` for a single int. `en_ok` must give `rgs_ok`, so also that an exclusive region is
writable, off the return address and apart from every other. Initial slots are terms over `Rho::mem`, the entry's memory there. `En::ends` names
the result's shape and one `Mu` per `&mut` parameter; `ex_ok` then has `ends_ok` to derive `exit_rel` from. `SV::Sel` is a value that depends on a term
(an enum parameter's variant), `SV::Upd` an array with one element replaced.

## Around the model

| Id | Work | Done when |
|---|---|---|
| cl-x86-diff | differential test: each form's bytes run natively and through `step_x` on random and edge states; flags the model calls undefined are skipped. Also: decode all of the shipped `.text` | every `Instr` form covered, under a minute, in `scripts/verify.sh` |
| cl-x86-mir | `ctmir::sem_eff::eff_run`: `ctmir::sem` with an environment and a heap, for the whole program: raw pointers, heap graphs, trait objects, drop glue, bodies of `core` and `alloc` | done (`mir.md`); then the source side, `source.md` |
| cl-x86-rt (done beside the std build: `runtime.md`; its boundary is §6 there) | the static executable without libc (design D8): `_start`, system-call wrappers, allocator, panic handler, `crates/os`'s part without std, `core` and `alloc` built from source | `nm -uD` lists nothing; the server passes its interop and load tests; a contract for the allocator's entry points like `mem`'s, given to `tv` |
| cl-x86-doit | the constant-time mode DOITM (design D9): the forms SETDOITM and RDDOITM, one state bit, the check in `_start` | start-up proves the mode on, at start-up, when RDDOITM reads 1; P-CPU's condition covers the rest of the run, and the server logs the reading |
| cl-x86-live | checking and proving `whole::main_refines`, for functions that loop for ever: a measure between exchanges | `check_table` accepts `main`'s row |
| cl-x86-land | the producer, the gate on the shipped executable, the `TRUSTED.md` rows of design §12 with P-CPU's DOITM condition (D9), ctasm moved onto this crate | gate in `scripts/verify.sh`; rows changed by the merge |

**`scripts/verify.sh`** runs `tests/image.rs` and `tests/stack.rs` on the static executable, and gives the other tests the build `ct-binary.sh` made. The SC-STUBs in
`crates/quic/src/api/p10a.rs` still stop it. What the landing changes, and in which order its gates run, is `landing.md`.

## Imports still in the binary

The static executable of `cl-x86-rt` has none of these; the std build, still the default, has them all. None gets an accepted
contract. The list is that of `docs/x86/inventory.md` §6.

| Imports | Leaves by |
|---|---|
| `memcpy`, `memmove`, `memset`, `bcmp` | our routines, proved (`mem.rs`) |
| `strlen` | gone with std's C strings |
| `malloc`, `calloc`, `realloc`, `free`, `posix_memalign` | our allocator over `mmap`, with rows |
| `recvfrom`, `sendto`, `poll`, `socket`, `bind`, `setsockopt`, `clock_gettime`, `read`, `open64`, `close`, `fstat64`, `write`, `syscall` | our wrappers of SYSCALL, with rows; `sys.rs` has the kernel's side |
| `mmap64`, `munmap` | the allocator's own system calls |
| `__libc_start_main`, `__cxa_finalize`, `__gmon_start__`, `_ITM_*`, `exit`, `abort`, `getauxval`, `sysconf` | our `_start` and exit |
| `sigaction`, `sigaltstack`, `signal`, `mprotect`, `pause`, `pthread_*`, `gettid`, `__cxa_thread_atexit_impl`, `__errno_location` | gone with std: one thread, no handler, a checked stack bound |
| `_Unwind_*`, `dl_iterate_phdr` | gone with `panic = "abort"` |
| `dup`, `fcntl`, `lseek64`, `stat64`, `statx`, `readlink`, `realpath`, `getcwd`, `getenv`, `writev`, `__xpg_strerror_r` | gone with std's files, environment and backtraces |

## Where the work stands (2026-12-27)

530 of the 877 functions are walked, 445 with all that they call (`ALL=1 SECS=2700` on `tests/walk.rs`; one run, all functions at once, 20 minutes). The count goes both ways between
runs: a function is lost where a cut that one more caller proposed says less than before. Runs that can be compared: 276 and 193, 277 and 190, 326 and 225, 331 and 199, 355 and 256, 377 and 273 (commit 174fce134), 413 and 274 (1a4aa0ce4, a new build of the file),
427 and 338, 444 and 367 (890684fe4), 456 and 377 (a8871a23d), 460 and 384 (704044b22), 461 and 380 (f07beed56), 475 and 399 (b85092e49), 480 and 402 (db049d7c0), 485 and 405 (3046521c7), 491 and 411 (65b509c88), 493 and 413 (17ae47d0e), 493 and 412 (bbeff25bc), 498 and 418 (1a0b61185), 505 and 426, 509 and 430 (before `ef_long` and the indexed arrays), 504 and 427 (5c99724b9, with them: five functions lost to the time bound of a round and to callees that asked for the place of a local; the commit after it repairs the latter), 507 and 428 (6d6b8cfb4), 489 and 400 (7709e1646: pushed before its survey had run; its rule for tables also took the compiler's jump tables, and one for masks took differences), 504 and 426 (the commit after it), 499 and 419 (b50c5e791, whose last changes had no survey: `slim` left out facts that others imply, which the rules need by their own words, and cuts bounded every variable where only arguments were meant; the next commit undoes both).

`RawVecInner::finish_grow` of the executable's own crate had `GlobalAlloc::realloc`'s default body inlined, so the machine called alloc, memcpy and dealloc where MIR has one step. `tools/ct-driver` keeps the allocator's
entry points from being inlined there now (`alias.rs`).

Survey of 5dac88eb2: 536 walked, 447 with all they call; `aes::expand_key` won, five lost to the time limit alone (single roots ran beside it). Since then 516 and 430 (f8b0f37f5), 517 and 432, 522 and 437, 524 and 441 (0946b251f), 530 and 445 (c6cc73127: `aes::encrypt_rk`, the terms that are equal bit by bit), 532 and 445 (beb6549f0, and 57f7f0209), 533 and 450 (e0d59304f: `gcm_tag_exec`, `ghash_padded`): facts a loop's count, a table's row and a flag that MIR has told two ways apart by (`docs/x86/calls.md` §2.4a; the flags are the producer's, `tests/walk.rs`:
a function that is lost where such ways had one cut is tried again with a cut for each). 552 and 461 (1a1c5fb14: numbers in kept registers, callers walked again, more fuel after a cut).

Open: a floor on the number of functions that walk, as a gate. Nothing fails today when a change loses functions; the survey is compared by hand.

The cold run (`COLD=1`, the first table by itself) had been broken since 65b509c88 and nobody saw it, for it is not part of the survey. `scripts/x86-cold.sh` runs it and its three refusals now; it is to run with every survey.

Of the builds with fewer changes by LLVM, two were tried on 26 December and not taken: without `argpromotion` and `deadargelim`, and without `ipsccp` and the function attributes too, each with arguments that are handed on made
copies by `ct-driver`. They walk 554 of 894 (455 with all they call, 8% more text) and 534 of 870 (432), against 540 of 877 (448) of the build as it was: the same share.

**Taken on 27 December: `-opt-disable=tailcallelim,function-attrs,rpo-function-attrs`** (`.cargo/static.toml`). A function that calls itself last was a loop in the machine, with one frame where MIR has one for each lap, and its private places
piled up in no place of the machine's; and a call that only reads was dropped, or two made one. Surveys: 306 of 851 functions lost (545 walk, 455 with all they call), against 330 of 877 (547 and 453); five are lost anew, 31 won, among them all nine `get_le_b`,
`size_b`, `walk_run_b`, `walk_b`, `use_next`, `is_local_tp_ok`. The text is 0.2% smaller. The other ways were loops in the source (no change to a crate that is not ours), or a rule by which one frame stands for many: more to trust or
to prove for the same functions. The price: a call where there was a jump, so `__rust_alloc` and `__rust_dealloc` push a word, call and return (`rt_al`), and every leaf of the allocator but `realloc` may use 16 bytes of stack. The time that costs is not measured.
Since then `em_swap` walks too, with the rules below.

**An argument that a function hands on is handed on as a copy** (`tools/ct-driver/src/alias.rs`, 27 December). MIR's `Move` is a `Copy` in the model, so the callee's local is a new object. rustc hands on the pointer that the
function got itself, and the machine had one place for two objects that are both there. The other way was a rule by which an object leaves its place while MIR still has it: it takes a proof that no pointer to it is left anywhere, in every
state. For `g(copy _1)` rustc makes the copy itself; the dump says the same, and the text grows by 48 bytes. `join_b` and `take_range_b` walk with it.

Open: a constant of MIR's that is not in the file, because LLVM has all its bytes as numbers in the code (129 of the 388), has no address, so a pointer to it is `CK::Any` and MIR cannot read through it.
`oid_code_b` and `oid_code_b2` go through such strings in a loop. It takes a chunk that names the constant and an offset, whose reads give the numbers that the dump has; `ef_reads::placed` knows today only of the
constants with a copy that they are frozen.

Open: two pointers compared (`<Vec<Frame> as Clone>::clone`: `slice::Iter` asks whether it is at its end). MIR compares its own addresses, and those say something of the machine's only where both pointers are of
one object. `CK::Word` does not say of which object a word is; it takes a fact that two words are of one, which `Offset` gives for its result and its operand.

Open: `ptr::offset_from_unsigned` (three functions) is a difference divided by a size, defined only for two places of one object. As a term it would have a value where MIR has none, so it needs a step with a fact of its own.
That MIR has no value for some pairs is no obstacle (`ef_prim::gave` allows undefined behaviour, and a fact can say that the division is exact). The obstacle is the pair with one address: MIR gives 0 for it whatever the two
objects are, as Rust does, and MIR's addresses are not the machine's, so the two words may differ: the end of one object may be the start of the next in MIR's layout alone. This is the comparison of pointers again, and both rows
close with one invariant of the simulation: MIR's address of a seen object is the machine's, or lies where no other object begins or ends. A pointer without an object, a plain number, has to be kept off such addresses too.
Calling the pair undefined in `sem_eff_leaf::ptr_dist` would hide it and is not what Rust says.

A second: `packet_len` builds a `Vec` to ask for its length, and LLVM removed the allocation, the writes and the release. The walk pairs each `__rust_alloc` of MIR with one of the machine. It takes a step of MIR alone that gets a block from the
model's allocator, never null, and a check that nothing of the block is left at the next cut.

Survey g184 (28 December, commit b5a435e4a; 849 functions, 573 walk, 484 with all they call), the 276 others by where they stop:

| Class | Functions | What it takes |
|---|---|---|
| The two sides are at different calls, or one calls and the other does not (`T Call`) | 45 | drop glue that LLVM inlined or merged; recursion; `offset_from_unsigned` |
| MIR has returned and the machine has not (`T Return`) | 37 | constants known but not used in addresses |
| The two results differ | 36 | term rules; writes to the callee's result area |
| One side panics and the other does not, yet (`a panic`) | 21 | facts that rule the way out |
| No fuel, joins that do not come to rest, or too long | 55 | a function whose ways double at every test needs joins; time |
| An operation of MIR's that has no value on this side (`BinaryOp`, `Use`, `Ref`, `Cast`, `Discriminant`) | 44 | permissions; bounds of numbers; what a cut lost |
| An argument elsewhere, another routine, a routine's arguments: LLVM changed the convention of an internal function | 30 | entry cuts from what all callers pass, more of them |
| No MIR or no body (`__rust_alloc` and the like) | 10 | the stubs' own rows |

**Aliasing.** `CapVec::push` stores an element and reads its own length back; the machine kept the length in a register over the store, for rustc tells LLVM `noalias` of a `&mut` parameter. The MIR semantics
has no aliasing rule (`mir.md` §2), so nothing showed that the element does not lie over the length: about 20 stops, now gone. `-Zmutable-noalias=no -Zbox-noalias=no` in `.cargo/static.toml` trust nothing
and add 1% of text. The same of `&T` arguments, for which rustc has no flag: `tools/ct-driver/src/alias.rs` takes it off (32 bytes of text). With it and with the bound of a pointer's
offset as a fact (`ef_off::fits`) the walk accepts 384 functions, 278 with all they call; before, 377 and 273.

Not run at this head: the crate as a whole since `ef_copy` (its last run: 5483 verified, 0 errors; modules touched since were verified one by one, seed 0), five seeds, `tests.sh` in full, `quick.sh`.
The crate does not verify as a whole beside anything else on 16 GB.

## Where the work stands (28 December, the session was archived)

- **Last full survey**: g185, commit 43e7bfb14: 575 of 849 functions walked, 478 with all they call. It ran beside other work, and five functions (`mont_mul`, `p256_public_key`, `fe_to_be`, `compress`, `shift_sel`) are
  "out of time" in it; whether that is only the load has not been checked. No survey has been run since, so what the later commits win or lose over all functions is not known.
- **`draw::put_spare` walks** since `tv_whole` and `tv_signed`. **`draw::draw` does not**: at the head of its loop (20b58d) a cut is made with MIR inside of `same8` (`[(14153, 3), (14149, 11), (14143, 1)]`), where the machine has found
  the first byte to differ and MIR takes it to be the same. `ef_twice` is to end that way. Its test passes (`one_comparison_asked_twice`), but in the walk the way is still there; why has not been found. First to look at: whether
  `twice` sees the fact at all (`ef_walk::side_x` calls it through `told_more` with the index of the first new fact). A second bad cut there has MIR at `[(14153, 8), (14154, 2)]`.
- `RouteTable::lookup` stops at 24e0a0 (634:1, after a call) and 24e1bb (592:0, fuel); it is called by `draw`.
- **Verified on seed 0 only**: `tv_whole`, `tv_signed`, `ef_twice`, and `tv_lin`, `tv_gap`, `tv_ret`, `tv_eqc`, `ef_cans`, `ef_same`, `ef_apart` as they are now. Not run since: seeds 1 to 4 of these, the other modules that use them, the whole crate,
  `tests.sh`, `quick.sh`, the tests of ct-driver. The static image has not been built again since `Asm::sys6` became `inline(always)`.
- Next: `draw`, a survey alone on the machine, the other stops at a panic (`RecSpaces::new_b` 24e5a0, `reap_b` 23c773, `key_cert_fill` 217dd8, `gctr_write` 25ee15), `on_new_cid` (241c6b), `idle_deadline`, the order of two pointers (`offset_from_unsigned`).
