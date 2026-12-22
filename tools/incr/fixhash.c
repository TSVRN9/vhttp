/* fixhash.c: the same HashMap order in every run of the compiler, preloaded by tools/incr/incr.sh (never by scripts/verify.sh).
   Verus's macro for enums (verus_builtin_macros, enum_synthesize.rs) writes an enum's `arrow_*` accessors in the order of a
   std HashMap, whose keys are random per process, so one source gives different SMT text run by run. std asks for those keys,
   and only for them, with getrandom(.., GRND_INSECURE): that call gets fixed bytes here, every other one goes to the kernel. */
#include <string.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <unistd.h>

ssize_t getrandom(void *buf, size_t n, unsigned flags) {
    if (flags == 4 /* GRND_INSECURE */) {
        memset(buf, 0x5a, n);
        return (ssize_t)n;
    }
    return syscall(SYS_getrandom, buf, n, flags);
}
