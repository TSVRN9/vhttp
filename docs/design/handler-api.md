# The handler API: an application supplies request handling

Design only (cl-api-design). To be built once `assembly::unproved` is empty: every step below changes proofs that are being written now.

## The goal

An application writes how requests are answered, proves a few things about it, and gets the master theorem of the whole server, with its own
responses in clause A. The server's proof is done once, for every handler; the application never opens it.

## What is there now

- `shell::handler::Handler` asks only for cost, size and memory. No functional `ensures`.
- The server does not use the trait generically: `answer`, `tail` and `UnitsG` name `StaticHandler`.
- The theorem names its response function: `theorem::reply` calls `spec_answer`, which calls `static_response`.
- The server answers by itself: CONNECT (501), a scheme that is not http or https (421), a header section too large (431), an authority the
  certificate does not name (421). The handler never sees these. This stays.
- The handler gets the request head when it arrives. The request body and trailers are read and dropped (`units_g/events.rs`).
- One response, whole, at most `RESP_MAX` = 1024 bytes of fields and body. While one waits to be sent, the connection takes no further request.

## Stage 1: a response is a function of the request head

Names and types in the sketches are not final.

```rust
pub trait Handler: Sized {
    /// What is assumed of the handler's own data: established by `boot`, kept by `respond`.
    spec fn wf(&self) -> bool;

    /// The application: the response to each request. All the theorem says of it.
    spec fn app(&self) -> spec_fn(SpecRequest) -> SpecResponse;

    /// `app` of a process started with these arguments and files.
    spec fn app_of(argv: Strs, files: Files) -> spec_fn(SpecRequest) -> SpecResponse;

    fn boot(argv: &Vec<Vec<u8>>, files: &Loaded, Tracked(b): Tracked<&mut Budget>) -> (r: Option<Self>)
        ensures r matches Some(h) ==> h.wf() && h.app() == Self::app_of(argv_view(argv), files@);

    proof fn lemma_lawful(&self, q: SpecRequest)
        requires self.wf(),
        ensures lawful_response(q, (self.app())(q));

    fn respond(&self, req: &SecRequest, Tracked(b): Tracked<&mut Budget>) -> (r: Response)
        requires self.wf(), req.wf(), old(b).n() >= C_RESP,
        ensures
            r@ == (self.app())(req@),
            old(b).n() - final(b).n() <= C_RESP,
            sized() ==> final(b).asked() <= old(b).asked() + M_HANDLER;
}
```

`&self`, not `&mut self`: with state, the response is no function of the request and `r@ == app(req@)` cannot hold (stage 2).
`C_RESP`, `M_HANDLER` and the size cap stay the server's constants. A handler meets them; it cannot raise them, so `cost_ok` and `peak_ok` keep
one statement for all handlers.

### What the handler must prove

| Obligation | Why the server needs it |
|---|---|
| `respond` returns `app(req@)` | clause A: the bytes on the stream are those of this response |
| `lawful_response`, below | the response is one HTTP/3 sends, and no server lemma about responses depends on which handler it is |
| no overflow, no index out of bounds, `decreases` on every loop and recursion | a panic or a loop without end ends the service; Verus asks for this by default |
| a `tick` for every step, an `ask` for every allocation, within `C_RESP` and `M_HANDLER` | `cost_ok`, `peak_ok` |
| `boot` meets its `ensures` and its memory stays within an `M_APP` | `BOOT_MEM`, `mem_bounded` |
| one value that meets the trait (`sat_`) | the repo's rule against a contract nothing can meet |

`lawful_response(q, r)`, one open spec fn in `shell`, each line with its RFC sentence:

- `valid_response_f(r, q.method == HEAD, true)`: status 200 to 599; legal field names and values; no pseudo-header, connection-specific field or
  `te`; a `content-length` equals the body (except HEAD and 304) and is absent on 204; no content for HEAD, 204, 205, 304.
- fields and body within `RESP_MAX`, and at most `MAX_RESP_LINES` lines.
- what a status obliges by itself: 405 has `allow` (RFC 9110 §15.5.6), 401 has `www-authenticate` (§15.5.2), 407 is never sent by an origin,
  206 and 416 are refused until there is a ruling on ranges.

### What the server must still hold, whatever the handler does

The server keeps judging scheme and authority first. Without verified code it cannot keep:

- no I/O: there is no `Io` handle in the trait, and verified code can call no unspecified function. The process statement `served` accounts for
  every system call only because of this;
- no secrets: no key or connection state is reachable from the trait;
- no trusted line: the gates that refuse `assume`, `admit`, `external_body`, `assume_specification` and axioms in the server's crates, and
  `ctmir`'s reading of which fns allocate, must run over the application's crate too.

A plain Rust `impl Handler` outside `verus!` compiles and is checked by nobody. **The theorem is of a build that Verus and the gates have passed
with the application's crate in it**, and the build script must refuse to produce a binary otherwise.

### What the theorem then says

`SpecConfig` gets one field, `app: spec_fn(SpecRequest) -> SpecResponse`, and `spec_answer` calls it in place of `static_response`:

    reply(cfg, q) = CONNECT: 501 | foreign scheme: 421 | authority not in the certificate: 421 | else (cfg.app)(q)

`master(h, cfg, ls, r)` keeps its text. `params_ok(cfg)` gets one conjunct, `forall q. lawful_response(q, (cfg.app)(q))`.

One clause must be added or the result is empty. `host::served_by` has `cfg` under an `exists`, which pins `cfg.chains` alone, so some other
application would satisfy it. It must also say:

    cfg.app == H::app_of(b.argv, b.files)

So, for `program::<S, H>`: **every STREAM byte on a request stream is a piece of one HTTP/3 encoding of `app(q)`, where `q` is the request that the
client's authenticated bytes encode (or of one of the server's own answers above); every such request is answered within the bounds and excuses of `moves`,
unless the client resets it, refuses its size, or the server turns it away with GOAWAY.** All other clauses are unchanged and do not mention `H`.

It does not say that `app` is the application anyone meant: `app` and `app_of` are part of the claim and are read by whoever trusts it, like the
RFC specs.

### What stops being proved of RFC 9110

Today many rows of `crates/shell/src/rfc9110.rs` are exceptions "Vacuous: a response carries at most ...", and method and precondition sentences
are proved of `StaticHandler`. For a general handler:

- sentences about the form of a response move into `lawful_response`, and stay proved;
- sentences about meaning (what a method does, §13 preconditions, a `content-type` that is true, validators, dates) become the application's.
  The server cannot know which representation the handler selects. Their annotations stay proved of `StaticHandler` and become exceptions for
  others. **The owner must rule on this list**: it narrows what "the server conforms to RFC 9110" means.

Verified helpers (`with_preconditions(h)`, `method_gate(h)`) let a handler take those proofs over for one line.

## Stage 2: dynamic content and state

Stage 1 covers static sites and pure computations. A counter, a clock or a database in memory needs:

```rust
spec fn allows(app: Self::App, q: SpecRequest, r: SpecResponse) -> bool;
fn respond(&mut self, req, ..) -> (r: Response)
    ensures allows(old(self).app(), req@, r@), final(self).app() == old(self).app(), final(self).wf();
```

- `Act::Reply { id }` carries the response; `owed_reply` becomes "the recorded one, and `app` allows it". `replied` becomes an `exists`.
- The theorem says: every response sent is one the application allows for that request. It says nothing of order or of what earlier requests did.
  Stage 1 is the case `allows(q, r) == (r == f(q))`.
- A response can be computed and never arrive (the client resets, or its SETTINGS refuse the size). A handler with side effects must be told
  this: **a call is at most once per request, delivery is not guaranteed.** 0-RTT is declined, so no request is replayed.

**Stage 2b**, only if asked for: a state machine `step(s, q) -> (s', r)` with the theorem "there is a list of calls, one per request at most, in
turn order, whose fold by `step` gives every response sent". The server has one thread, so the order exists. It puts a run-wide list into the
witness, while every clause today reads one life at a time.

## Stage 3: request bodies and streamed responses

Separate from the two above, and larger than both.

- **Request body** (up to `BODY_MAX`): the server collects it and calls the handler at the request's end; `SpecRequest` gets `body` and
  `trailers`. `Duty::Reply` begins at the end of the stream, not at the head; a client that never ends it gets no response, and the idle timeout
  and stream limits bound it. Memory: `BODY_MAX` for each open request stream of each connection, unless a smaller shared pool is used, which
  then needs its own refusal (413) and excuse in the statement.
- **Streamed response**: `respond` gives the head and a `chunk(offset, n)` over a spec body; `quic` already has `send_body`. `response_wire`
  must accept any split into DATA frames (RFC 9114 §4.1), `holds_owed` becomes "a prefix, and FIN only on the whole", each chunk is a duty, and
  the glue's `parts == {}` invariant goes. Not needed for bodies up to about 960 KiB (below).

## Costs

### At run time

None for stage 1: the handler is a type parameter, so the call is direct, and the response is the same `Vec`s as now.

### The size cap

`RESP_MAX` is the only server bound an application will notice. HTTP/3's glue already takes a whole response of up to `H3S_PIECE_CAP`
(0xF_0000, 960 KiB, with its frame headers) and charges 1 MiB of queue to every connection whatever the response. Proposed: `RESP_MAX` = 64 KiB.

| | at 1 KiB (now) | at 64 KiB | note |
|---|---|---|---|
| memory held per connection | unchanged | unchanged | the queue is already charged |
| memory asked in a turn (`m_respond`: about 4n) | 4 KiB | 256 KiB | `TURN_MEM` (987 MB) is restated and re-proved |
| step bound of the answer (`x_q(RESP_MAX + B_PUMP)`) | about 3.1e11 | about 2.5e12 | under `c_turn_unit` (1.4e14); `x_tail`'s numeric lemma is restated. MC-7: these bounds are loose |
| requests behind a slow response | wait | wait longer | one connection only (`clogged`) |

The figures are read off the constants, not run.

### In the proof

| Change | Where |
|---|---|
| `H: Handler` as a type parameter, in place of `StaticHandler` | `units_g/{state,tail,impl_units,costs}`, `server`, `host` |
| `cfg.app`, and `cfg.app` pinned to `app_of` | `theorem`, `master/http`, `host::served_by` |
| facts now read off `static_response` (`plain_answer`, `<= 0x1000`, valid headers) restated from `lawful_response` | `not_cut`, `said`, `home_sent`, and their users |
| cost and memory sums with the new `RESP_MAX` | `handler`, `mem_ask`, `peak`, `units_g/costs` |
| `StaticHandler` as the first instance; the critics stay on it | `handler`, `critic/` |

The risk is the type parameter: it reaches the largest functions of `shell`, several near the rlimit. A spec fn in `cfg`, and not a generic
`master::<H>`, keeps it out of every lemma that only reads the statement.

Verification time of an application: its own crate, plus a re-check of the shell's generic code only if Verus does not verify it once for all
`H` (it should; try this first, on a second trivial handler).

## Order of work

1. `lawful_response` and `cfg.app`, with `StaticHandler` still the only handler: statement and lemmas change, no generics. Critics: a handler
   response that is not lawful is refused; `served_by` with another `app` is refused.
2. The type parameter, `boot`, and a second example handler in its own crate, which proves the API is usable without opening the server.
3. The gates over the application's crate, and the build that refuses without them.
4. `RESP_MAX` = 64 KiB.
5. Stage 2, then 3, each on the owner's word.

## For the owner

1. Is stage 1 (pure function) enough to start, or is state (stage 2) needed from the first release?
2. Which RFC 9110 sentences may become the application's?
3. `RESP_MAX`: 64 KiB, or the 960 KiB the glue allows?
4. Do request bodies (uploads, POST) matter? Without stage 3 a handler answers a POST on its head alone.
5. Where does application data come from: compiled in, or files named on the command line (then the loader reads them, within `MAX_FILE`)?
