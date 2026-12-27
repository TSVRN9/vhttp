# The static executable: runtime, allocator, start-up

Tasks `cl-x86-rt` and `cl-x86-doit`; the design is `docs/x86/design.md` D7 to D9. The std build is still the shipped one.
This executable is built beside it and holds the same server.

```sh
scripts/static-build.sh        # target/static/x86_64-unknown-linux-gnu/release/os-static; fails on any import or relocation
X86_STATIC=$PWD/target/static/x86_64-unknown-linux-gnu/release/os-static cargo test --release -p x86 --test image --test stack
scripts/static-interop.sh target/static/x86_64-unknown-linux-gnu/release/os-static target/release/os   # needs aioquic
```

| What | Where | Status |
|---|---|---|
| Byte routines | `crates/x86/src/mem*.rs`, bytes in `crates/rt/src/mem.s` | proved on `step::run` |
| Allocator, model | `crates/heap/src/model.rs` | proved |
| Allocator, entry points | `x86::alloc`, bytes in `crates/rt/src/rt.s` | proved on `step::run`, refines the model |
| System-call wrappers | `x86::rt_sys` | proved on `step::run` |
| `_start`, constant-time mode | `x86::rt_boot`, `x86::rt_boot_x`, bytes in `start.s` | proved on `step::run` |
| Start-up, allocator set-up, system calls, `Io`, the message of a panic | the library `crates/rt` | proved with Verus over the wrappers' contracts (`x86::rt_call`), as is the rest of the server |
| The calls into the assembly, the entry and the panic handler | `crates/rt/src/glue.rs`, `main.rs` | **not proved**: the boundary, §6 |
| The stack is bounded | `x86::stk`, `x86::stk_ck`; the certificate from `crates/x86/tests/stack.rs` | proved on `step::run`, under `fair` (§7) |
| The four checks on the built file | `crates/x86/tests/image.rs` | run by `scripts/verify.sh` |

**The assembly files are not trusted.** `check_mem`, `check_alloc`, `check_sys` and `check_boot` read the linked file and compare
its bytes with the ones the proofs ran. The addresses come from the symbol table; a wrong one makes a check fail.

## 1. The build

- `.cargo/static.toml` adds `-nostartfiles -nostdlib -static -no-pie`, `panic = "abort"` and `-Zbuild-std=core,alloc` to the
  shipped flags. The code is still compiled position-independent, as for the std build.
- It also adds `-Zmerge-functions=disabled` and `-Zmutable-noalias=no -Zbox-noalias=no`, which change the code: LLVM gives no function another's code, and is not told that
  a `&mut` or a `Box` has no alias, which the MIR semantics does not say either (`mir.md` §2, §9). 4% and 1% of text.
- `-Cllvm-args=-unroll-runtime=false`: a loop whose count is not constant is not unrolled, so one lap of the machine is one of MIR. It takes 1% off the text; what it costs in speed is not measured.
- `-Cllvm-args=-disable-loop-idiom-all`: a loop of single stores is not made one call of `memcpy` or `memset`, for the same reason. It changes ten functions (`big::mul`, `load_be64`, `cond_sub`, the two signers, `sha256_cat`, four of the shell)
  and adds 0.3% to the text. The copies of packets are `copy_from_slice` and stay calls. What it costs in speed is not measured.
- `--cfg ct_refs_may_alias` is for `tools/ct-driver`, the compiler of this build: LLVM is not told that a `&T` argument, or one passed by pointer to a copy, has no alias,
  and does not inline `__rust_alloc`, `__rust_dealloc`, `__rust_realloc` and `__rust_alloc_zeroed` in the crate that has them: MIR's step is the whole call.
  An argument that a function hands on, `g(move _1)`, it hands on as a copy, as the MIR semantics has it (`mir.md` §1): the pointer that the function got itself would be one place for two objects.
- `crates/rt/static.ld` is the whole linker script: one segment for constants, one for code, one for data, from 0x200000 up. A
  section it does not name is an error.
- **The verified crates keep their source.** They name `std::..` paths that `core` and `alloc` also have. Feature `nostd` links
  `crates/nostd`, which re-exports those, under the name `std`. Feature `std` is the default, and the proofs run on it.
- `crates/os` is the std build's adapter, as before. `crates/rt` is the static one: a library, all of it verified, and the
  binary `os-static`, which is the glue of §6 around it. Verus sees `rt` with feature `model`, which links `crates/x86` for its specs;
  the executable is built without it, since ghost code is erased there.
- The executable is `ET_EXEC` and has no relocation; `static-build.sh` fails on one.

## 2. The allocator

**Shape.** A request goes to class `b`, the highest set bit of `(size-1) | (align-1) | 15`, whose blocks have `2^(b+1)` bytes.
Each class has its own area and its own stack of free blocks. An allocation pops the stack, or else takes the next block of the area.

| Question | Choice | Why |
|---|---|---|
| Cost per call | at most 25 instructions, proved (`alloc::prompt`), whatever the heap holds | the task asks for O(1) with nothing amortized |
| Splitting and joining blocks | none | joining needs a search or marks inside blocks; a class is never short because of another |
| Bookkeeping | 64 records of 64 bytes and the free stacks, all outside the blocks | the answers cannot depend on what a block holds, freed ones included, and a stray write to a freed block cannot corrupt the lists |
| Order of reuse | last freed, first reused | cache-warm, and a function of the requests alone |
| Waste | under half of a block above 16 bytes, the least size, and freed blocks stay resident | the price of the two rows above |

**The contract** (`alloc_contract`, a `Contract` as `mem`'s, for `tv`):

- *Before*: `heap_ok`, a request of at least one byte, for a free a live block of the same class, and the stack slot outside the records.
- *After*: `heap_ok` again. The heap took `heap::model::step`. Only the allocator's own bytes changed. `served`: the block is live, long
  enough, aligned, and meets no block that was live before; the null answer comes only when the class has no block left.
- **The address is a function of the requests**: `answer(h0, rs, r)` over the heap `h0` at start-up and the requests `rs` since.
  Nothing a block holds enters it.
- *Trace*: `alloc_leak`, a function of the arguments and of the class's record, which are themselves functions of the requests.

**Memory is reserved once**, one `mmap` per class at start-up; no call to the allocator enters the kernel.

- Each area is 2^36 bytes, or the largest smaller power of two, down to 2^22, that the kernel grants. Start-up exits with a message if
  a class of blocks up to 64 KiB gets less. A larger class may stay empty, and then its requests fail.
- This is address space. A page costs memory from its first use on.
- `sys_post`'s `mmap` row allows no `MAP_NORESERVE`. So the kernel's overcommit heuristic, strict mode (`vm.overcommit_memory` = 2)
  or `RLIMIT_AS` may refuse the first sizes. That is what the halving is for; `cl-x86-sys` could add the flag.
- With transparent huge pages set to `always`, the first touch of an area may cost 2 MiB.
- **Start-up is proved.** `rt::alloc::init` ends with `x86::rt_call::makes_heap`: whichever state holds the records it wrote, and has
  mapped what the kernel gave, is an empty heap (`heap_ok`), where the entry points' contracts start.
- `realloc` is the trait's own: allocate, copy, free.

## 3. System calls

- `rt_sys6(nr, a0..a5)` moves its arguments to the kernel's registers, makes one SYSCALL and returns rax. Its row says so, with
  the state before and after the call, so `sys_post` can be applied to it. Its trace is that of the call.
- `rt_exit` calls `exit_group`. **A UD2 follows its SYSCALL**: `sys_post` of `exit_group` says nothing of the state it leaves, so
  a run would go on into whatever bytes come next. `check_sys` compares the UD2 with the rest, and `exit_ok` says that every
  run entered there ends `Faulted` after exactly that one call.
- SYSCALL occurs twice in the executable: in `rt_sys6` and in `rt_exit`. `tests/image.rs` searches every byte
  offset of the code for others.

## 4. Start-up

`_start` takes the address of the allocator's records, asks for the constant-time mode, reads it back and calls
`rt_start(records, mode)`: seven instructions, 28 bytes. The return address is that of a UD2. It makes no system call and changes no byte
but its return address.

**The arguments are read from `/proc/self/cmdline`**, not from the stack. Reading argc and argv would take a raw pointer in the
Rust code and one more premise, the layout of the initial stack; a file is read by calls that already have rows. The price: the server needs
`/proc`, and stops with a message without it. A container and a systemd unit have it; a bare chroot may not.

**The image is linked for fixed addresses**, so the kernel's mapping already is what every row starts from.

- The linker fills in every address. There is no relocation code to prove, no relocated page to protect, and nothing to
  promise about mprotect: `sys.rs` has no row for it.
- **Constants that hold addresses are never writable.** `.data.rel.ro` and `.got` lie in the read-only segment, so `MState::wr`
  does not contain them, and in the model a store of ours to one of them faults. Nothing is left for `tv` rows to show.
- The writable segment holds one page, `.bss`: the allocator's records.
- **What is lost: address randomisation of the image.** Code, constants and `.bss` are at the same addresses in every run and
  on every host. The kernel still places the stack and the allocator's areas at random. Randomisation makes an exploit
  harder; it is no part of the claim, and code that meets the model has nothing to exploit. It would matter for a bug
  outside what is proved: the boundary of §6, the kernel, the CPU.

**`boot_ok`**, what `check_boot` establishes, for every state the kernel can hand over (`handed`):

- The run reaches `rt_start` without a system call, in a state that is `elf::loaded`, the premise of every row. rdi is the
  address of the allocator's records, 4096 bytes that are writable and zero. rsi is 1 exactly if the mode reads as on. Memory but for one stack slot, and what is writable, are
  as the kernel left them.
- A state that satisfies `handed` exists, so the statement is not empty.

**`handed` is what the kernel is trusted for** (P-OS item 2, "maps the binary as built"): the file's bytes at the file's addresses,
each page with its segment's permissions, DF clear, and 8 bytes of stack below rsp apart from the image.

**`check_boot` reads from the file** what the assembly takes from the linker: that there is no relocation and no RELRO, that no page
belongs to a writable and to another segment, and that `_start`'s bytes are the proved ones. `elf::Image::fixed` says that the file is
`ET_EXEC`, and `loaded` then holds at base 0 only.

## 5. The constant-time mode

- `isa` has `Setdoitm` and `Rddoitm`, decoded from F3 0F 1E FC and F3 0F 1E F0 to F7 (Intel document 370550-001, §7.1 and §7.2).
- `MState::doitm` is `Nop`, `Off` or `On`. `Nop` is a CPU or kernel without the control: both instructions then do nothing, and
  RDDOITM leaves its register.
- **What start-up proves**: the register is zeroed before RDDOITM, so 1 is read only in the state `On`.
- **It shows the mode at start-up only.** `sys_ret` says nothing of the mode: in the model a system call may bring it back changed.
  For the rest of the run the claim rests on P-CPU's condition as the owner approved it, "the kernel enabled DOITM, or the CPU
  does not enumerate it" (D9). The reading catches a host where that is plainly false; it does not replace the condition.
- The server logs the reading, and goes on where it is 0, since 0 is also what a CPU without the control gives.
- **Not observed as on**: no machine at hand has the control. The test of the two forms skips the mode and says so.

## 6. The boundary of the runtime

**Every function of the library `crates/rt` is verified**, under the same flags as the other crates (`--no-cheating`): it has no
`external_body`, no `assume_specification` and no `unsafe` (`#![forbid(unsafe_code)]`). What it needs from outside is the trait `rt::sys::Wrap`, as the
shell needs `Io`. The five items below have no Verus body of their own. Each is one call, and for four of them the call is now a theorem about the
image's bytes: the function the compiler made is walked by `tv`'s own steps (`tv_glue::walk`) to the assembly's entry, where the proved contract takes over.
`crates/x86/tests/glue.rs` runs the checks on the static executable, and on it with bytes changed.

| Item, in `crates/rt/src` | Theorem of the image | What it says |
|---|---|---|
| `glue.rs`: `Asm::sys6` | none by itself: the walk's step for a system call (`ef_routine_x::Rou::Sys`, `calls.md` §2.5), in each caller | It is inlined, so each call of `rt_sys6` has its number there. `rt_glue6::calls6` says of a wrapper with a body of its own what it does with six references; the build has none since 27 December. **Open** until every caller walks: `clock_us`, `send`, `random`, `read_file`, `say`, the receive loop |
| `glue.rs`: `Asm::exit` | `rt_glue_end::gone`, by `check_gone` | the run makes one system call, `exit_group` with the argument, and gets no further |
| `glue.rs`: `Heap::alloc`, `Heap::dealloc` | `rt_al::{al_row, fr_row}`, by `check_alloc`, `check_dealloc` | `__rust_alloc` and `__rust_dealloc` push a word, call `rt_alloc` or `rt_free` on the records with Rust's arguments, and return. (`rt_glue::tails_ok` says it of a build in which they jump; no proof uses it.) |
| the same, with MIR's step | `rt_al::al_row`, `de_row`, by `check_alloc`, `check_dealloc` | a jump into `rt_alloc` or `rt_free` with the records and the arguments; `ef_al.rs` and `ef_piece_heap.rs` make of it a step of the simulation (`calls.md` §2.5) |
| `main.rs`: `rt_start` | `rt_boot_main::main_ok`, by `check_main` | from every state the kernel hands over, the run comes to `rt::start::main` with the records zero, mapped and writable, and the ABI's alignment |
| `main.rs`: the panic handler | none | it hands the place to `rt::sys::die`, which is verified and exits. No row is needed once `tv` shows that no panic is reached |

What still joins these rows to the Rust above them is the CALL rule of `tv`: a row that calls `Asm::sys6` has to show `passed`, that is, how rustc lays
out the enum `A` and that the slices are off the callee's frame. `Wrap` stays a trait until then.

- **Two hypotheses of `main_ok`** (`main_stack`): `rsp` is a multiple of 16 when the process starts (psABI §3.4.1), and the 24 bytes below it are stack and
  not the records. `rt_boot::handed` says it of 8 bytes and does not say the alignment. `TRUSTED.md` was not changed: its P-OS row speaks of "a sufficient stack".
- **The frame of `Asm::sys6`** (`frame_ok`), were it not inlined: the 16 bytes from `rsp`, the return address and the seventh argument, are writable, and the next 8 are mapped.
  They are the caller's frame, which every caller has.
- **The kernel writes in the `Out` slices and nowhere else** (`rt_glue6::lemma_outs`), from `sys6_may` alone: the precondition holds in every state the wrapper is
  entered in, so also in the one where nothing but those slices is writable.
- `__rust_realloc` and `__rust_alloc_zeroed` are `GlobalAlloc`'s default bodies, compiled from `core`. They call the two above and `memcpy` or `memset`, and go on
  after the calls. `rt_mid::check_leap` walks such code from the middle of a function to its next call or its return; `rt_re::thm_re` and `thm_ze` join the walks
  and the routines' theorems to one run, whose effect on memory they state. `check_realloc` and `check_zeroed` find the pieces in the image. They say nothing about the leaks.
- **Words of the image that are code addresses.** The compiler calls through constant words in `.got`. In an image for fixed addresses they have no relocation, and `tv_rom`
  now reads such a word as "load base plus offset" when it lies in an executable segment (the base is 0). Before, every indirect call of the static image was refused.
- **How the contract crosses.** `x86::rt_call` reads `sys6_contract` at the states in which the registers hold the caller's numbers and
  slices: `sys6_may` is its precondition in every such state, `sys6_did` its postcondition from one of them. `lemma_may` and
  `lemma_told` turn the two into statements about bytes. They are proved, not believed.
- **It is not empty.** A new token's contract says so (`rt_call_wit::answers`): whatever fits a row can be passed, and an answer can come back.
- **`Kern`** is a ghost token: which memory was mapped through it, and what was exchanged. The records are in it from the start, so
  the regions that `mmap` grants cannot meet them.
- **What the proofs say of `Io`**, beyond the absence of panics and of stray accesses: `send` makes one call, with exactly the datagram
  and its address. What `recv` returns is the last receipt's bytes, and its address is the one the kernel wrote; `sockaddr::lemma_round`
  says that an answer goes back there. `random` returns what `getrandom` gave, in order, and nothing else, or stops the process.
- `scripts/escape-gate.sh` fails if a proof token is made from nothing (`assume_new`), or `Wrap` is implemented, outside those two files.
- **Compared with `crates/os`**: that adapter is 126 unverified lines of code, with std and libc below them. Here it is 45, with
  proved assembly below them.

## 7. The stack

`x86::stk::lemma_bounded`: a run of the loaded image from `_start`, entered with `rsp >= bound`, never has `rsp`, or the lowest byte a step
touches relative to `rsp`, under `rsp - bound`. The certificate lists, for each address and depth of frame the run can be at, the stack still
needed there; `stk_ck::check_stack` reads the bytes of the image and refuses a point whose step leads to one not listed or listed with too
little. Who writes the certificate does not matter. For the present build, vectorisers off:

| | |
|---|---|
| Points, jump tables, functions that call themselves | 100,030, 53, 102 |
| Bound | 244,264 bytes, against the 8 MiB Linux gives the first thread |
| Deepest chain | `on_datagram` → `gc` → `avl::split` 127 deep → `join` → `bal` → `handle_alloc_error` → `die` → `rt_exit` |

**What `fair` assumes of the run**, step by step, because the stack's contents are not followed:

1. A RET goes back behind its CALL, with rbx, rbp and r12 to r15 as they were. The rows of `tv` prove this of each function (`ret_ok`).
2. A jump through a table lands on one of the targets the certificate lists for it. The rows prove this too (jump tables).
3. A function that calls itself is active at most 127 times at once. `byteq::avl::wf` proves a height of at most 126 for each tree
   these functions walk; the machine code follows the source by its row.

So the bound is unconditional only once those rows are there. Until then a wrong assumption 2 or 3 would show as a stack the run overruns.
Recursion that walks no tree is refused by the test, and a cycle through two functions by the check itself, as no finite number fits.
The guard page is reached only if the kernel gives less than the bound; the test refuses a bound over 1 MiB.

## 8. What stays open

- The rows of the verified Rust above those of §6, as of any other function: `tv`.
- Making this build the default is the coordinator's decision (`cl-x86-land`). `scripts/ct-binary.sh` reads the std build until then.
- **`docs/crypto-binary-digests.txt` has to be written again.** The features `std` and `nostd` of §1 moved crypto's crate hash, which
  the mangled names in the digested text contain. Built with one objdump (2.42), crypto at b8436aea and with the features has the
  same 222 functions, equal modulo the crate hash and the `anon` hashes, and the same shape file; 28 digests move. The tracked file
  was written with objdump 2.47, so `scripts/ct-binary.sh --update` has to run where that is installed.
