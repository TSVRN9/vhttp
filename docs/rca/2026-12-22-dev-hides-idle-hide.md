# `dev.sh` passed a tree that crashes Verus

**What.** From 7b063799 to db887916, `QuicServerG::pump_refeed` had `hide(qs_ensures_feed)`, though it sees that spec fn only
through an opaque one. Verus prunes the definition from the fn's query and then crashes on the hide ("use of undeclared
variable fuel%..."), so all of quictls failed `quick.sh` and `rlimit-seeds.sh`. Found by prepush's seeds; the merge was
not offered.

**Why it got that far.** `tools/dev.py` drops such a hide and goes on, because its slice of the crate can make a hide idle that is
not idle in the whole crate. It did so silently and remembered it, so every later fast run passed too.

**Fix.** The hide is gone. `dev.py` now names every hide it leaves out and says that `quick.sh` may crash on it.

**Class.** The fast loop departing from the real check without saying so. Its other departures (users of a changed contract,
other crates, assumed fns) were already printed; this one was the exception.
