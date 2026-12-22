# MIR semantics of the whole program (`ctmir::sem_eff`)

Task `cl-x86-mir`. `ctmir::sem` runs the constant-time subset on value trees, without memory. This semantics runs every function
`main` reaches: raw pointers, heap graphs, trait objects, drop glue, the bodies of `core` and `alloc`, system calls. It is the MIR side
of `x86::eff`. `sem` and its theorems are unchanged.

| File (`crates/ctmir/src`) | Content | Trusted |
|---|---|---|
| `sem_eff.rs` | outcomes, bytes, memory, environment, configurations | yes |
| `sem_eff_ty.rs` | sizes, offsets, tags, which bytes are a value of a type (`norm`) | yes |
| `sem_eff_ev.rs` | constants, places, operands, rvalues | yes |
| `sem_eff_leaf.rs`, `sem_eff_sys.rs` | intrinsics, the allocator, system calls | yes |
| `sem_eff_run.rs` | statements, calls, the step relation, `eff_run`, `prog_run` | yes |
| `sem_eff_val.rs` | the same at `sem`'s values, for `x86::eff` | yes |
| `sem_eff_agree*.rs` | the relation to `sem`, the statement of agreement and its proof (`theorem_agrees`, `thm_agrees_plain`) | the statement |
| `sem_eff_strict.rs` | proof that the `strict` checks only stop runs (`thm_strict`) | no |
| `sem_eff_ok.rs` | the subset: which bodies have a meaning for every construct (`fn_ok`, `closed`) | no |
| `sem_eff_okp.rs`, `sem_eff_okr.rs`, `sem_eff_oks.rs` | proof that no run of a closed set ends in `Unsup` (`thm_prog_ok`) | no |
| `sem_eff_okx.rs` | the checker of the subset, with reasons, verified against `sem_eff_ok` | no |
| `sem_eff_x*.rs` | the executable twin, proved equal to the semantics where it answers | no |

## 1. Choices

- **Memory is bytes**, as in MiniRust: a sequence of objects (the dump's allocations first, then locals and heap blocks). An index is an
  object's identity and is never reused. A byte is uninitialised or a `u8` with the provenance it was stored with. The value trees of `sem`
  cannot say what a raw pointer reads, a transmute gives or a union holds, and the machine has bytes.
- **Undefined behaviour is an outcome**, `Er::Ub(kind)`. It is not a panic (`Er::Panic`), nor a construct without semantics (`Er::Unsup`),
  nor an environment that breaks its contract (`Er::Env`). No access, cast or operation returns a made-up value.
- **Layouts come from the dump only.** A type without a row is `Unsup`. `CT_LAYOUTS=all` makes the driver write a row for every local.
- **An ill-typed statement is `Unsup`**: the type of an assigned value is the type of its place, and a projected field has the type the
  projection names, by type id. The dump of the whole server meets this at every one of its assignments, projections, arguments and
  returns, so nothing is lost, and the proofs need no separate typing hypothesis.
- **Every free choice is a parameter** (`EEnv`): the kernel's answers and the addresses of heap blocks, locals, globals and functions, and the
  number `compare_bytes` returns: Rust fixes only its sign, so a number of the other sign is `Er::Env`.
- **One step is one basic block** and the stack of frames is explicit, so a run that never returns is a sequence of configurations.
- **`CallPolicy` has no part**: `sem` lets a policy or a std row stand for a body; here the body runs. Less is trusted.
- Leaves are only what has no body: the compiler's intrinsics, `compare_bytes`, the allocator's four symbols and the runtime's two
  wrappers of SYSCALL, `os_static::glue::rt_sys6` (the number and six arguments, all `u64`, to the value of rax) and `os_static::glue::rt_exit`
  (one `exit_group`, and the run ends as `EOut::Exit`). libc's functions are not leaves.
- `Move` is `Copy`: the bytes stay. The program has one thread, so an atomic operation is the plain one.
- A panic ends the run: the shipped build aborts on one. Calls that panic are recognised by path (`panics`) and only where the call
  has no return target.

## 2. Validity

A typed read or write goes through `norm`: the bytes must hold a value of the type, padding becomes uninitialised, integers lose
provenance. A `bool`, a `char`, a tag, a `NonZero` range, a null or misaligned reference are checked. A reference is also checked for live
memory of its pointee's size when it is made. A field or an aggregate of a variant without layout is `Ub(Invalid)`: no value has it.

A field of a packed struct whose alignment is above the struct's is `Unsup`: the semantics has no unaligned place, and calling the read
misaligned would be false. An aggregate of a union type is `Unsup` too. The server uses neither.

Not modelled: Rust's aliasing rules (Stacked or Tree Borrows). A program that breaks only those is given its plain meaning in memory.
`EEnv::strict` adds a simple form of them: reads through a shared reference of bytes written since, writes through one, `&mut`
arguments that overlap or point to no live object, the following of a dangling pointer, a pointer into an enum's payload after the enum
changed variant. It is a device of the agreement theorem, and `eff_run`'s claims are made without it. `thm_strict`: a run with it is
the run without it, or stops as `Ub` or `Unsup`.

## 3. System calls

`sem_eff_sys` restates the rows of `x86::sys` at the program's memory. The kernel gets addresses and ignores provenance. A failed
precondition is `Ub(Sys)`. An answer the row forbids is `Env`. The part of a buffer past what was delivered becomes uninitialised, since
`sys_post` lets the kernel change it.

`mmap` is no exchange: what comes back is an address and says nothing of the world outside. The environment chooses it (`EEnv::map`) from the
lengths asked so far and their results, refusals included. An address in an earlier area is `Env` (`map_ok`, as
`sys::mmap_ok`). The area is no object: MIR only stores its address in the allocator's records, whose blocks are the heap's objects, and an access
through the number is `Ub(Pointer)`. The twin gives up at an `mmap`, so no test covers this row.

## 4. What the driver adds under `CT_LAYOUTS=all`

- a layout row for the type of each local and each constant, for each type argument of an intrinsic, and for what these hold: fields,
  captures, elements, pointees;
- a `calls` row for the type of each function or closure that a body turns into a fn pointer, with the instance it becomes. A type that is
  also called keeps the row of its call;
- a `VTable` row for each (type, trait object type) that a body unsizes or a constant points to, both as type ids, followed by the
  vtable's memory;
- a static's initial value as `Memory`. A thread-local or foreign static stays `Static`;
- a row in `insts` for each function an allocation points to;
- the body of a tuple struct's or variant's constructor that is used as a function.

The dumps that `ct-check` reads are made without it and do not change.

## 5. Agreement with `sem`

**Proved** (`sem_eff_agree_y::theorem_agrees`), for every function of `sem`'s subset. `agrees_at` is the statement for one run, `agrees` for
all: for any arguments, any environment and `strict`, if `mir_run` completes then `eff_run` in some number of steps

- returns the same result and leaves the same `&mut` pointees, with no system call; or
- is undefined, stops on an unusable address (`Env`), or on an `Unsup` construct. It is not a panic and not a run without end.

`sem_eff_agree_x::thm_agrees_plain` carries this to the run without `strict`, for a function of a closed set (§8): it returns the same,
or is undefined or `Env`, never `Unsup`; or the `strict` checks stop the other run as undefined.

- **`Ub` is in the conclusion.** `sem` has no memory, so it gives a value to some bodies that Rust calls undefined. The theorem does not say
  that a body of the subset has no undefined behaviour.
- The arguments are related by `args_rep`, the globals must be in memory (`mem_ok`), and the result and the pointees must hold no
  reference to the frame that ends (`fr_free`). `sem` asks the last of its own callers (`return_to`).
- Calls that `sem` answers from its std table or policy are outside (`plain`): there `sem` has an axiom and this semantics runs the body.
- The hypotheses on the dump (`lay_ok`, `const_mem`) are decidable from its tables.
- `sem`'s `Panic` covers undefined behaviour, a panic and a value of the wrong shape, so it claims nothing.

## 6. The twin and the differential test

`sem_eff_x*` are executable twins of the semantics, function by function; `sem_eff_xr::x_prog_run` is `prog_run`. An answer other than
`XOut::Gave` is proved to be the semantics' own, up to the list of system calls made before an `Er`. The environment is concrete: a bump
allocator, and a script of the kernel's answers. `Gave` means a number past the twin's machine types (an address past 2^64, an object past
2^32 bytes, a niche in a 16-byte tag), or a path given to `openat` that is not one object's bytes.

`scripts/eff-check.sh` runs `tools/ct-fixtures/eff` natively and through the twin, with and without `strict`: 91 programs, none differs.
This is a test, of the semantics against rustc and the CPU. It takes over two minutes and is in no gate.

- `good` and `real` (the server's hashes, AEAD, HPACK and ClientHello parsers): the digests are equal;
- `bad`: undefined behaviour, each program stopped with its kind of `Er::Ub`. No program reaches `Uk::Index`;
- `gap`: valid programs that end in `Unsup`. None of these constructs is in the server's static build: the fields of packed structs, the
  unsizing of a pointer to a struct (`Rc<dyn T>`, `[T; N]::into_iter`), `Box<dyn FnOnce>`, and the intrinsics `rotate_left`, `bitreverse`,
  `cttz`, `ctlz_nonzero` and the signed `ptr_offset_from`.

## 7. For the sessions that use this

- **`x86::whole` states the program's claim** on `sem_eff_run::eff_run`: `rt_start`, from the globals and the allocator's records, with a pointer to them. Before it only
  `_start` runs, so the dump's statics have their initial values. The addresses of objects and the number of `compare_bytes` are chosen after the machine's run
  (`Places`), so a proof may take the machine's own.
- **`Frame` and `Val` cannot carry a `Box`, a `Vec` or a raw pointer**, so `val_run` is `Unsup` for a function that takes or returns one. State other
  rows with effects on `sem_eff::Mem` and `EV` too.
- **A leaf is found by its path.** `os_static::glue::rt_sys6` and `rt_exit` are named in `sem_eff_leaf`, `sem_eff_xl` and `sem_eff_okx`. If they
  move, `x86-mir.sh` reports their callers as outside; it does not give a wrong meaning.
- `sys::io_got` gives the delivered prefix only. Code that reads a buffer past it has no MIR meaning.

## 8. The subset, and what is outside it

`sem_eff_ok::closed(m, w)` is a static predicate on the dump. The witness `w` lists functions, their reachable blocks, the globals and the
functions that pointers may name, and the types whose values can be read. Each construct of these must have a meaning, and each
function called, dropped or pointed to must be in the list.

- `thm_prog_ok`: a run from a function of a closed set does not end in `Unsup`, for any environment and any number of steps, `strict` or
  not. `thm_eff_run_ok` says it for arguments and memory that name only what the witness lists.
- A call through a fn pointer or a vtable can reach any function that a pointer may name, so all of these are in the set.
- It does not exclude `Ub`, `Panic` or `Env`.
- `sem_eff_okx` decides it for each function and gives every reason, not only the first. `Ok` of the checker implies the predicate.

`scripts/x86-mir.sh` dumps the static executable and runs `tools/mir-subset`. It walks from `os_static::rt_start` and leaves out the calls of
`panics` that do not return. The list for each function is in `target/x86-mir/subset.txt`. It is a measurement and not a gate. The walk is
not verified, but the checker of its result (`x_runs_ok`) is.

**Of the 14348 functions reached from `rt_start`, all 14348 are in the subset**, and `x_runs_ok` accepts the set: no run
of `rt_start` in that dump ends in `Unsup`, for any arguments and memory that name only what the witness lists.

Before the leaves `rt_sys6`, `rt_exit` and `compare_bytes`, 11 of 14410 were outside: 9, 1 and 1 (counted on an earlier runtime). The std build
(`scripts/x86-mir.sh std`, from `os::main`), counted before those leaves too, had 49 of 16306 outside, and its set is not closed.

| Reason, std build | Functions | What it needs |
|---|---|---|
| a foreign function, by the C ABI | 37 | one wrapper of SYSCALL in place of libc |
| a thread-local static | 7 | its value when `main` starts |
| a constant that points to a `TypeId` or a foreign static | 3 | a value of a `TypeId`; the foreign symbol's memory |
| an intrinsic: `catch_unwind`, `compare_bytes` | 2 | a leaf that calls a function; `compare_bytes` is a leaf now |
| an unsizing from trait object to trait object | 1 | the target's vtable, from the source's |

- libc's functions get no meaning here. The number is that of functions that call one.
- `os::main` is called by std's runtime, which writes statics and thread-locals first (the current thread, the signal stack).
- A global whose memory points to a `TypeId` or a foreign static is a dead object. A read of it is `Ub(Pointer)`, though the program's is
  defined. The subset leaves such a global out.
- A type that is called and also made a fn pointer keeps the instance of its call. They differ for `#[track_caller]` functions and virtual
  methods, where the pointer's is a shim.

## 9. The symbols of the executable

`scripts/static-build.sh dump` builds the static executable as it ships, and its dump in the same build: `target/static/mir/mir-os_static-bin.json`
and `image.txt`, a line `<address> <size> <symbol> <insts id or ->` for each code symbol. The driver writes the symbol of each instance as rustc
mangles it, so no name is matched by its demangled form. `-Zmerge-functions=disabled` keeps LLVM from giving one function another's code.

Of 853 symbols, 818 have a body in the closed set of §8 and 23 have a body that only a panic reaches. 12 have none:

- `_start`, `memcpy`, `memmove`, `memset`, `bcmp`, `rt_alloc`, `rt_free`, `rt_exit`, `rt_sys6`: our assembly, with proved contracts.
- `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc_error_handler`, `__rdl_alloc_error_handler`: rustc's allocator glue.

The other 13587 functions of the closed set are inlined and have no symbol. `image.txt` is a table of names, not a proof: a wrong line makes `tv` refuse a
row or compare the wrong bodies, and `fn_refines` then speaks of the instance that the row names.

## 9. A run and what is around it

For a caller of a function, whose claim is about that function's run alone:

- `sem_eff_same::thm_same`: **a call that returned is the same run under any environment that agrees with its own on the shapes of memory below the last
  one** (`agree`). Memory only grows, and a request for a block that is refused leaves a dead, empty object, so no question is asked twice. The places that
  the claims about successive calls choose therefore join into one environment (`joined`, `lemma_joined`).
- `sem_eff_nest::thm_nested`: a call above other frames runs as `eff_run` of the function, step for step until it returns. `thm_no_return`: a function whose
  body has no return ends no run with `Ret`.
- `sem_eff_keep::thm_keep`: a call that returned left every object of before at its place, of its size and kind; read-only ones hold what they held; only
  blocks of the heap died; and memory is well formed if it was. **Which objects it wrote is not in it**: a system call takes an address as a number, and the
  number may be any object's. That is a clause of the row (`x86::eff_abi::unseen`).
