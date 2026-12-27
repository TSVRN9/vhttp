# cl-falsify: where the premises of the master theorem are false

Runs of our own server for which a conjunct of `assembly::unproved` is false, found before somebody tries to prove it. mm-idle-endless is run on the whole server (crates/shell/tests/respond_g.rs), the other faults of the server on quic's `Connection` alone; `critic::cut_short` has a lemma for each fault of the statement, whose premises say what the run gives (no whole history is built).

| Row | At fault | The run |
|---|---|---|
| mm-idle-endless | **server** | a client vanishes with a packet unacknowledged: its connection is never closed, and 102 such clients fill the table. First to be ruled on |
| mm-validation-endless | **server** | a client moves and is silent: the validation never fails, the server never goes back (RFC 9000 §9.3.2) |
| mm-earlier-answer | **server** | the answer to an earlier PATH_CHALLENGE is passed over (§8.2.3) |
| mm-may-close-settled | statement | a close that a server MAY make, with an ACK behind the reason |
| mm-close-from-new-path | statement | a close for the very packet that would have moved the connection |
| mm-stop-no-budget | statement | a stop closes a handshake whose client may be sent nothing more |
| mm-return-given-up | statement | a client comes back to an address before the challenge sent there meanwhile is too old |
| mm-both-given-up | statement | a client's PATH_RESPONSE is lost, and the last validated address was challenged too |
| echo-held-records | **server** | a PATH_RESPONSE waited for a record though the window had room (§8.2.2); mended from 992 records on, left with all 1024 in use, which needs a ruling |

## By premise
- `acts_allowed`: seven rows above (all but mm-idle-endless and echo-held-records), all but two of clients with several addresses. Whoever proves row mm-rec-paths needs `current_path`, `given_up` and `last_valid` corrected first.
- `lives_asleep`: echo-held-records. mm-idle-endless was one too until `idle_at` took the PTO's backoff (MM-170, cl-wake); now the statement lets the server keep a silent client for ever, and only the tests show it.
- `replies_due`: nothing new. phase-cl-replies found it false, mended the server and proved it.
- `packets_opened`, `errors_answered`, `resets_answered`, `given_answered`: read against the corners that branch claude/http3-recv-verification-yc7v5e lists (rows gate-walk-errors, cl-reset-corners, e4-*); no run found beyond those. No test was made to attack them.

## Attacked, and it held
Read in the code only: an ID given again after it was retired (`LocalCids::on_retire` takes it out of the queue); MAX_STREAM_DATA for a stream only named (credit follows bytes read); STOP_SENDING for a stream of which nothing was read; the timers of paths while the connection closes. The delay in ACK frames and the burst limit are proved on phase-cl-actok.

## Not attacked
A window reset at the late answer of row mm-earlier-answer, by recovery's own acts (`Acked`, `Lost`, `Persist`) over several addresses; a table full of connections that end in one turn; key discards beyond what the closes above touch.
