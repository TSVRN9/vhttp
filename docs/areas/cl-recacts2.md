# cl-recacts2: what stands between recovery's acts and `acts_allowed` (brief row mm-rec-acts)

Branch `phase-cl-recacts2`, on `phase-srv-int`.

| Row | Was | Now |
|---|---|---|
| audit-late-initial | `keys_gone` proved of `Opened` acts only | `acts_heard` says it of each `Refused` act too, of every life, ended ones included |
| mm-loss-sat | the model had a loss time where the code had none | `lost_at` names no time of u64::MAX or more |
| mm-persist-anew | of a `Persist` only that two packets show it | and that none was counted for the two before (`ruled_right` asks `lasts_anew`) |

## A refused Initial packet (RFC 9001 §4.9.1)

> a server MUST discard Initial keys when it first successfully processes a Handshake packet.

A packet in error is refused only if it passes the gate on the state the datagram's packets left (`close_on_error`), so our server
never refused a late one. The fact was missing on the way up: quic's `refused_new` spoke of the state before the datagram. Now it says it
of the state after (Initial is still live), quictls' `bad_ok` says it of the log before the entry, and `heard_fold::lemma_refused_live`
takes it to the acts. `critic::received::lemma_refused_initial_late_rejects` refuses the server without it.

## A loss time past the clock (RFC 9002 §6.1.2, §6.2.1)

> The PTO timer MUST NOT be set if a timer is set for time threshold
> loss detection

`rfc_loss_time` gives no time where `sent + delay` saturates, so no timer is set for it and the probe timeout is; the model barred that
probe timeout. `lost_at` now asks `t < u64::MAX` (`critic::timers::lemma_loss_time_unread_rejects`). The near case is refused as before:
a probe timeout while a readable loss time is set (`lemma_pto_beside_loss_rejects`, `critic::lawful::lemma_pto_beside_news_rejects`, which
now asks that its packet's loss time be readable).

`pto_due` still judges no time past 2^62 microseconds: that comes from the arithmetic bounds of the proof, not from saturation
(row mm-pto-late; closed since: a run reads no clock past it).

## Persistent congestion counted once (RFC 9002 §7.6.2)

The controller judges a lost batch after it has taken its last packet (B.8). cl-actok had proved the same fact when this came in, and its proof
stands: a batch's packets are taken to the last before one of the next batch (`ld_anew::theorem_batch_unbroken`), so none was counted for an
earlier `Persist` (`home_lasting::counted_anew`), and `theorem_persistent` says that its two packets are of the batch it judges.
