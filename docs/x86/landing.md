# Landing: the shipped file runs as its MIR says

What merging the x86 work into the server's branch changes, what it proves by then, and what `TRUSTED.md` may lose. The design is
`design.md`; the runtime is `runtime.md`; the open rows are in `tasks.md`.

## 1. The theorem

`x86::whole::theorem_whole(img, m, t, i, stk)`. `img` is the static executable, `m` the MIR of its crates, `t` the addresses of `_start`,
`rt_start` and the allocator's records, `m.insts[i]` the body of `rt_start`, `stk` its stack. It ensures `runs_as_mir(img, m, t, i, stk)`:

> However the kernel starts the file (`started`) and whatever it answers to its system calls, `rt_start`'s MIR body, given the same answers, makes the
> same exchanges with it: each prefix of the one is a prefix of the other, up to a panic, and as long as the MIR run has a meaning.

An exchange is a system call's number, its scalar arguments, the bytes sent, the result and the bytes received (`eff::io_of`); `mmap` is none.
`theorem_exact` removes the last condition: if no honest run of the MIR body comes to undefined behaviour (`defined(m, i)`, which speaks of the MIR alone), the
claim is `runs_exactly`.

**What a reader takes from it** is `whole_keep::theorem_keeps`: a property `p` of exchange histories that every run of `rt_start`'s MIR body keeps
(`keeps(m, i, p)`, which speaks of the MIR alone and rules undefined behaviour out) the file keeps at every step (`file_keeps`): however it is started, whatever the kernel answers, until a
panic, which it reports before it exits. The proof also shows that some environment answers as the kernel did, so `same_io`, which speaks of each such
environment, is never empty.

| Hypothesis | Meaning | Who shows it of the shipped file |
|---|---|---|
| `boot_ok(img, t)` | `_start` reaches `rt_start` in a loaded image, with the records zero | `whole::check_start`, proved, run by `tests/image.rs`: **holds** |
| `main_refines(img, m, t, i, stk)` | the row of `rt_start`: from every entry `_start` can make, the exchanges of its MIR body | open, and the only one: no function that makes system calls has a row yet, and the server loops for ever (`cl-x86-live`) |
| `defined(m, i)`, for `runs_exactly` only | the MIR of `rt_start` never comes to undefined behaviour | open: Verus shows it for the verified crates' source, not for the MIR of `core`, `alloc` and the glue |

`check_start` returns true only if all of this holds of the file but the two open hypotheses (`start_right`). It takes the row of `rt_start` in either form:
`main_refines`, or `ef_begin::begin_ok`, which `check_begin` decides on the dump, with `ef_begin::stepped`, which a check of all pieces is to give. It also proves that the kernel can start the file so
(`started` is satisfiable, for up to 16 MiB of stack), so the claim is about something.
That `m` is the dump of the build and `m.insts[i]` its `os_static::rt_start` is for the gate to check that will run the rows (§2).

The rest of the claim is in the definitions, to be read as part of it:

- **`started`** is the premise on the kernel: the file's bytes at its addresses with its segments' permissions, DF clear, `rsp` a multiple of 16, and
  `stk` writable bytes below it, apart from the image. `sys::sys_post` is the premise on its answers.
- `stk` is to be the bound of `stk` (`runtime.md` §7): 244,264 bytes for today's file. Linux gives 8 MiB unless `RLIMIT_STACK` says less.
- **Where objects lie** is chosen after the machine's run (`same_io`: for every `me` that answers as the kernel did there is a `Places`), so a proof may
  take the addresses the machine used (constants the linker merged share one, and there the proof must take others). A `Places` also holds which
  allocations fail, the answers to `mmap`, the addresses of functions and the number `compare_bytes` returns. A choice that breaks the semantics' contract
  (`Er::Env`) does not count, nor one that puts a function at 0 or above 2^64 (`honest`), and neither does `Er::Unsup`.
- **After a panic** the machine may only write to stderr and exit with 101 (`dying`), as the panic handler does. So a panic excuses no binary that goes on to
  serve, and neither does an allocation the choice of `Places` lets fail. What is written to stderr then is not in the claim. A panic can happen: a failed
  allocation is one (`source.md` §1).
- **After undefined behaviour the claim is empty**, which is why `defined` is a hypothesis of its own.
- **The number that a pointer's bytes show is a choice, like the address itself** (`EEnv::num`, `Places::num`). A program may read an integer from memory that holds a
  pointer. The file has another address there than MIR, so the claim is that the exchanges are those of MIR for some numbers. It is never silent about such a read, and no hypothesis
  excludes one. One case is undefined: an enum whose tag is itself read from the bytes of a pointer, if the number changes which fields are pointers (`sem_eff_ev::shown`).
- **`step::run` is the CPU** (P-CPU), one thread, no signal handler.

**What the theorem does not need**, and so is no part of this landing: rows for functions that only a panic reaches, the std build, position-independent
images, and `vector` lanes in our crates (the shipped flags turn LLVM's vectorisers off).

**Why this shape.** quiche, quinn and ngtcp2 test the source and trust compiler, allocator and libc; none makes a claim about its binary, so
there is no practice to follow. seL4's binary proof (design §13) is the nearest: it too states the claim as "the binary refines the source semantics",
so that every source theorem carries over without being stated again.

## 2. The plan

| Step | State |
|---|---|
| One tree: model, rows, MIR semantics, runtime | done; each branch is merged again when it names a commit that passed |
| The file has no libc, loader or std start-up; allocator, wrappers, byte routines, `_start` proved on its bytes | done (`runtime.md`) |
| No lanes in our crates | done (design §8.3) |
| The stack bound | done, under `fair` (`runtime.md` §7): the rows discharge it |
| Every instruction form of our crates is one the checker takes | done but for CALL, UD2 and indirect jumps (design §8.3) |
| `sem_eff` gives `mmap` a row, without an exchange | done: `sem_eff_sys::map_leaf`; the answers are a choice of `Places`, checked against `sys::mmap_ok` |
| One simulation for everything below `rt_start` that allocates, makes system calls or never returns | the theorem is proved: `ef_sim::theorem_main` gives `main_refines`, and `ef_begin` its first pair, from a relation closed under finite pieces of both runs, and `check_start` hands it on. The checker of pieces is stages E2 to E7 of `calls.md` §2.1. There is no claim per function with effects: it would need a call rule, joined environments and an account of functions that never return |
| Every function `main` reaches, as a row or as pieces | open. The census (design §8) is the measure: 14 of 851 are accepted. 651 stop at a signature, for which entry and exit of heap owners and `&mut` structs are the line above |
| The producer of cuts and certificates, and the gate that runs `check_table` on the file | open (`cl-x86-land`) |
| The system calls of the server's branch | open. On `phase-cl-stage` the shell runs over a trait `shell::sys::Sys` with `sigaction`, `rt_sigprocmask`, `signalfd4`, `ppoll`, `recvmsg` and `sendmsg` (an answer leaves from the address it was sent to). `rt::{io,start,sockaddr}` go there, and `x86::sys`, `sem_eff_sys` and `rt_call` need rows for these calls. `recvmsg` and `sendmsg` pass a `msghdr` with pointers inside, which no row has: their exchange has to follow the pointers |
| From the server's theorem to `keeps(m, i, p)` | `rt_start` does not return, so `ctmir::contract::meets` says nothing of it: `ensures` is never reached. What Verus does show of an endless program is that each call's `requires` holds when it is made. That is now a statement about the MIR: `whole_ask::asks(m, i, q)`, no step of a run is undefined and each exchange a step makes is one that the rule `q` allows after the exchanges before it. `whole_ask::theorem_rule` proves that the file then keeps to `q`. Open: a `q` that says more than `x86::sys`'s rows. It has to stand in the `requires` of the one wrapper that makes system calls (`rt::sys::Wrap::sys6`), whose token `Kern` holds the log. Two things are in the way. `Kern::new` gives anyone a token with an empty log (`sys::say`, for the panic message, makes one), so `q` must allow a new token its writes to fd 2 and nothing else. And `shell::io::Io` has no `requires`, on purpose; giving it one, `q` of the history and the datagram, is a change to the server's crates and the coordinator's to order |

**The static build becomes the shipped one before the rows are complete.** It removes std, libc and the loader from what runs, whatever the state of the
rows, and the rows are of its bytes. That is the coordinator's switch (§3).

**`TRUSTED.md` changes one function set at a time.** The compiler leaves a "Timing of ..." row when every function that row names has an accepted row with
its leakage clause. It leaves the guarantee line only with `theorem_whole`'s last hypothesis.

## 3. What changes, file by file

New and self-contained: `crates/{x86,rt,heap,nostd}`, `docs/x86/`, `scripts/{static-build,static-interop,x86-mir,x86-inventory,eff-check}.sh`,
`tools/{mir-subset,ct-fixtures/eff}`, `tools/x86_inventory.py`, `tools/h3-load.py`, `.cargo/static.toml`.

| File that exists on the server's branch | Change |
|---|---|
| `.cargo/shipped.toml` | `-Cno-vectorize-loops -Cno-vectorize-slp` in every flag list |
| `scripts/ct-lib.sh` | `shipped_check` requires the two flags; `verdicts` works with mawk |
| `rust-toolchain.toml` | `rust-src`, for `-Zbuild-std` |
| `Cargo.lock`, the verified crates' `Cargo.toml` | features `std` (default) and `nostd`; the new crates |
| `crates/ctmir` | `sem_eff*.rs`: the semantics with a heap and system calls. `sem.rs` is as it was; `thm_agrees_plain` relates the two |
| `tools/ct-driver/src/{dump,raw,main,alias}.rs` | `CT_LAYOUTS=all` adds layouts, statics and std bodies. Without it the dump is as before. `alias.rs`: with `--cfg ct_refs_may_alias`, which only `.cargo/static.toml` sets, rustc gives LLVM no `noalias` for a `&T` argument or one passed by pointer to a copy, the allocator's entry points are not inlined, and an argument that a function hands on is copied |
| `scripts/verify.sh` | the static build, and the image and stack tests on it |
| `scripts/{escape-gate,gate-demos,acceptance,rlimit-*,quick}.sh`, `scripts/wallclock-allow.txt` | the new crates; `RS_JOBS`. `docs/carryovers.tsv` has the `cl-x86-*` rows |
| `tools/{test-floor,deps-allow,gates-unwired,proof-uncalled}.txt`, `tools/proof_callers.py` | the new crates' lines. `MAX_UNCALLED` falls to 228 |
| `docs/crypto-binary-digests.txt`, `tools/ct-binary-shape.txt` | to be written again under binutils 2.47: §6 |

No source file of a verified crate that the server's branch has changes, but for two items of `ctmir::eval_tab` made `pub`. The rest of the
difference to `main` came with the server's own branch.

**The switch of the shipped binary**, one commit of its own: `scripts/ct-lib.sh` (`shipped`) builds `-p rt` with `.cargo/static.toml` instead of `-p os`; its flags differ from `shipped.toml`'s (`runtime.md` §1), among them no `noalias`, no unrolling at run time, no loop made a call of `memcpy`, no tail calls and no function attributes that LLVM infers (measure the byte loops of `crypto` and `wire` before the switch), so the timing gates run on the new code;
`scripts/{interop,ct-binary,verify}.sh` read that file; `crates/os` and `libc` go, and with them E9's exception and its escape-gate lines.
The duvet exceptions in `crates/os/src/lib.rs` move to `crates/rt/src/sys.rs`, whose socket options are contracts.

## 4. The gates, in order

Each stops the landing. 1 to 6 take minutes; 7 and 8 most of an hour.

1. `scripts/clean-tree.sh`, `conflict-markers.sh`, `lint-scripts.sh`, `gates-wired.sh`, `gate-demos.sh`, `deps-gate.sh`.
2. `scripts/escape-gate.sh`, `proof-callers.sh`, `acceptance.sh`. `scripts/stub-gate.sh`: the x86 crates hold
   no stub; the four it still lists are in `crates/quic/src/api/p10a.rs`, and `verify.sh` fails on them until the server's branch fills them.
   `scripts/rfc-quantity.sh` fails, and needs a ruling: `acceptance.sh` asks an error clause of the form `allowed_*err` of `rt::io` and `rt::sys`, and
   `rfc-quantity.sh` asks an RFC section for what such a clause reads, here a Linux error number, which has none.
3. `cargo build --release --workspace`, then `scripts/static-build.sh`.
4. `X86_STATIC=<os-static> cargo test --release -p x86 -p rt -p heap -p ctmir`: the proved checks on the file, the stack bound, the model against this CPU.
   And `scripts/static-build.sh dump`, then `scripts/x86-cold.sh`: the first of the two tables holds of the file. At the landing both go into `verify.sh`, and the line of
   `tools/gates-unwired.txt` goes.
5. `scripts/static-interop.sh <os-static> <os>`.
6. `scripts/ct-check.sh`: the MIR verdicts are those of the build with the new flags.
7. `scripts/rlimit-seeds.sh` for `heap`, `ctmir`, `rt` and `x86`, 5 seeds, 8,000,000 per fn. `x86` needs 3.5 GB for each run: `RS_JOBS=3` on 16 GB.
8. On the machine with binutils 2.47: `scripts/ct-binary.sh --update`, the fresh read of §6, then `scripts/verify.sh`.

## 5. `TRUSTED.md`, sentence by sentence

Nothing here is edited by this branch. **A** is what the switch of §3 alone allows, **B** needs the rows of the functions named, **C** needs every
hypothesis of `theorem_whole`.

| Sentence today | Becomes | When |
|---|---|---|
| "If rustc, Verus and Z3 are correct and these seven premises hold" | "If Verus and Z3 are correct": and the checker is itself compiled by rustc, which has to be said in its place (design §12) | C |
| P-CPU: "the CPU executes the compiled code as compiled, including timing below MIR" | "the CPU behaves, and leaks, as `x86::step` says" | C. DOITM's condition enters only then, with the model proved |
| P-OS 1: "the length std passes" | the length `rt::sys` passes, which is proved | A |
| P-OS 2: "a sufficient stack ... the stack holds the deepest call chain" | "at least 1 MiB of stack": the chain is bounded by a check on the file | B: `fair` needs the rows; until then "tested" |
| P-OS 2: "the loader maps the binary as built and starts `main`" | "the kernel maps the file as `rt_boot::handed` says and starts `_start`": no dynamic loader | A |
| P-OS 3: "the allocator's contract: each allocation returns disjoint memory ... or the process aborts" | goes; `mmap`'s row in P-OS 5 takes its place | A for the entry points (`alloc_contract`), B for the calls to them |
| P-OS 4: "the adapter's one `unsafe` `setsockopt`" | "whether the kernel sets the bit on every datagram": the call and its arguments are proved | A |
| P-OS 5: "each adapter method's syscall does what its name says" | "each SYSCALL instruction does what its row of `x86::sys` says" | A |
| (iv) "the MIR channel" | stays | |
| (vi) "the allocator's byte accounting" | shrinks: `heap::model` states each class's block size, so bytes follow from lengths; that vstd shows a `Vec`'s length and not its capacity stays | A, after a lemma that adds them up |
| Trusted base: "rustc, Verus ..., Z3, and vstd's specs of std" | rustc's code generation goes; vstd's specs of `alloc` stay, as the MIR rows of `Vec` are not compared with them | C |
| Trusted base: "The OS UDP stack, the clock, and getrandom" | stays | |
| Trusted base: "The adapter `crates/os` ... with no proof" | "the glue of `runtime.md` §6", five calls, four with a theorem about the file's bytes | A |
| "libc =0.2.191 (crates/os only: the DF setsockopt)" | goes | A |
| "The shipped artifact is built by `... -p shell -p os`" | the static build's command and flags; "Bit-equality with `cargo verus build`'s output is not claimed" stays | A |
| The three "Timing of ..." rows: "compiler/CPU rows", and in the last column "what LLVM and the CPU do is gated for change and timed by hand, and Verus cannot state it" | "what the CPU does"; the digest and `dudect` sentences go with the row's last function | B |
| Timing of RSASSA-PSS: "`ct_mask`'s `#[inline(never)]` is a barrier LLVM respects today" | goes | B |
| "Compiler and CPU preserve MIR-level CT" | "The CPU leaks as `x86::leak` says": speculation, frequency and contention stay as they are written there | B for crypto's roots, C for "every non-crypto secret path" |
| "CT check scope", "CT front end ...", "CT semantics" rows | stay; the front end gains `CT_LAYOUTS=all`, read only by `eff` rows | |
| "Duvet exceptions resting on the unverified shell": "these are claims about the shell, not premises" | the shell's half is a contract in `rt::sys`; the kernel's half stays | A |

**What the MIR semantics says since this branch, for the reader who weighs C.** The refinement is claimed of runs that `sem_eff` defines, and three changes make more MIR undefined, each as the Rust reference has it: a typed copy of a wide
pointer to a slice or `str` drops the provenance of its length word (`norm_ptr`); an enum whose tag is outside the layout's `valid_range` is no value (`active`); a typed read or write of a place that is not aligned for its type
is undefined (`Pl::bad`). So "the server's MIR is defined on every run" says more than it did, and it stays a hypothesis of `main_refines` until the claims about the MIR are shown to imply it.

**One more hypothesis, for P-OS 2.** That the stack holds the deepest chain of calls is computed from the binary, and a function that calls itself counts there with at most 127 activations at once (`ef_act::LEVELS`). The theorem
takes as a hypothesis that no run of the MIR goes deeper. Where the recursion is over AVL trees, `byteq::avl::wf` bounds the height by 126; other recursive functions have not been looked at. The step from the claim about the source to the run is not proved.


New rows the landing brings, all statements to be read and none an assumption about our code: the model (`isa`, `state`, `prim`, `decode`, `grp_*`, `step`,
`leak`), `elf_image` and `handed`, the rows of `sys`, `refine` and `eff`'s relations, `ctmir::sem_eff`.

**The stack does not begin at address 0.** The proof that no object of the machine lies at 0 takes `0 < rsp - stk` at `_start`, a premise on the kernel beside those of `started`: Linux maps nothing at page 0 unless `vm.mmap_min_addr` is set to 0, and puts the stack at the top of the user addresses.

**`main_refines` rests on `ef_tame::main_tame(m, i)`**, which speaks of the MIR alone: no run of `rt_start`'s body, in any environment, goes deeper than the stack is measured for, makes a copy that cuts a pointer in
two, or sends the kernel a byte of a pointer. The third says also that the server never tells the kernel, or a peer, a part of an address. Nothing shows it yet; it goes beside `defined` in the table of §1.

## 6. The digests that move

Without the vectorisers, `scripts/ct-binary.sh` finds the same 222 functions of `crypto`. 41 digests move, and two import lines (`I anon.…`) change
their hash. Compared under objdump 2.42, the flags being the only difference. The tracked files are to be written under 2.47.

**Only crypto's crate hash inside a relocation's name (15)**: `ecdsa::{serialize_ecdsa_der, serialize_ecdsa_der_cap, ecdsa_der_len}`, `sha256::{sha256_block,
sha256}`, `aes::{sub_bytes_exec, expand_key}`, `gcm::aes128_gcm_open`, `p256::scalar_mult_ct`, `gcm_sel::{aes128_gcm_open_sel, aes128_gcm_seal_sel}`, `rsa::rsasp1`,
`hkdf::hkdf_extract`, `hmac::{hmac_sha256, hmac_sha256_core}`.

**Code (26), to be read again**, with the lines of the digested text before and after:

| Function | Lines | Function | Lines |
|---|---|---|---|
| `ecdsa::push_der_uint_cap` | 120 → 72 | `bignum::pad_be` | 113 → 80 |
| `ecdsa::p256_ecdsa_sign` | 1061 → 1041 | `bignum::cond_sub` | 134 → 110 |
| `sha256::sha256_cat` | 219 → 192 | `bignum::select_n` | 89 → 65 |
| `sha256::compress` | 302 → 204 | `bignum::mont_mul_n` | 140 → 127 |
| `p256::SpecPoint::arrow_Affine_0` | a label only | `bignum::limbs_to_be_n` | 213 → 207 |
| `p256::point_add_ct` | 287 → 294 | `gcm_sel::sel_block` | 33 → 231 |
| `p256::sel_pt` | 47 → 71 | `rsa::rsa_pss_sha256_sign` | 945 → 1015 |
| `p256::p256_ecdh` | 357 → 358 | `hkdf::hkdf_expand_work` | 268 → 257 |
| `gcm::gctr_write` | 200 → 193 | `mont::eq4` | 16 → 17 |
| `gcm::gcm_tag_exec` | 279 → 258 | `mont::select4` | 21 → 27 |
| `gcm::ghash_padded` | 450 → 426 | `mont::is_zero4` | 12 → 10 |
| `gcm::aes128_gcm_seal` | 79 → 79 | `aes::encrypt_rk` | 347 → 433 |
| `gcm::tag_ne` | 63 → 125 | `bytes::copy_at` | 49 → 22 |

What a first look found. The selectors have no conditional jump, before or after: `select4`, `sel_pt`, `sel_block`, `is_zero4`, `eq4`,
`point_add_ct`. `tag_ne` has 16
both times, `cond_sub` 8 and then 7, `select_n` 5 and then 4. `encrypt_rk` has 17 and then 18: the new one counts
the 16 bytes of a block. `scripts/ct-structure.sh` passes. This is no fresh read.
