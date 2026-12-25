# The clock could stand where no deadline is a time

- **Bug**: `host::micros` gave any u64 the system's clock did. Within a loss delay or a probe timeout of 2^64 us `rfc_loss_time` saturates and says "no time", so a packet behind an acknowledged one would never have been declared lost by time, and a probe timeout never have expired.
- **Class**: a number from outside whose range the code below bounds by an exception in each statement that uses it, here `pto_due`'s "or the clock is past 2^62 us".
- **Why it was not caught**: the exception was written into the statement, so the proof passed; no caller had to say that the clock is lower.
- **Fix**: the clock is held below 2^62 us where it enters (`io::CLOCK_END`, `Io::clock`'s ensures, `host::micros`); `theorem::observe_ok` and `master::clock_ok` say it of every history, and `pto_due` lost its exception (row mm-loss-sat).
- **Closes the class**: a clock read reaches the server through `Io::clock` alone, whose ensures has the bound; every statement over a history may use `clock_ok`. For other numbers: skill theorem-clauses, "a numeric exception belongs where the value enters".
