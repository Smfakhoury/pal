/* Time (POSIX gettimeofday, clock_gettime; C11 7.27.2.4 time). errno as in
   pal_unistd.h. */
#include <sys/time.h>
#include <time.h>

/* POSIX: always returns 0. tz must be NULL (non-NULL is unspecified). */
_requires(tz == NULL)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == 0)
_ensures(tv->tv_usec >= 0 && tv->tv_usec < 1000000)
extern int gettimeofday(_out struct timeval *tv, _plain void *tz);

/* 0 (tp written, tv_nsec in [0, 1e9)) or -1 (EINVAL: unsupported clock, tp
   not written, hence initialised ownership rather than `_out`). */
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == 0 || return == -1)
_ensures(return == 0 ==> tp->tv_nsec >= 0 && tp->tv_nsec < 1000000000)
_ensures(return == -1 ==> errno != 0)
extern int clock_gettime(clockid_t clock_id, struct timespec *tp);

/* The calendar time or (time_t)(-1). C also stores it to *timer when timer
   is non-null; PAL rejects `*timer` in a contract for a `_nullable` timer,
   so only the footprint is stated. */
_requires(_live(errno))
_ensures(_live(errno))
extern time_t time(_nullable time_t *timer);
