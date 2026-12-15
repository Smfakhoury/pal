#include <errno.h>
#include <signal.h>
#include <stdlib.h>
#include <sys/time.h>
#include <time.h>

/* Clients of the process and time contracts. */

/* exit/abort are dead ends: code after them needs no proof. */
int checked(int v)
  _ensures(return > 0)
{
  if (v <= 0)
    exit(1);
  return v;
}

int must_positive(int v)
  _ensures(return == v && v >= 0)
{
  if (v < 0)
    abort();
  return v;
}

int signal_self(int sig)
{
  return raise(sig);
}

/* raise: a nonzero result comes with errno set (POSIX). */
int raise_status(int sig)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == 0 || return == errno && errno != 0)
{
  if (raise(sig) == 0)
    return 0;
  return errno;
}

/* gettimeofday always succeeds; the stored fields are not constrained. */
int sample_time(void)
  _ensures(return == 0)
{
  struct timeval tv;
  return gettimeofday(&tv, NULL);
}

/* Monotonic nanoseconds within the second, or -1 on failure. */
long nsec_part(struct timespec *ts)
  _ensures(return >= -1 && return < 1000000000)
{
  if (clock_gettime(CLOCK_MONOTONIC, ts) != 0)
    return -1;
  return ts->tv_nsec;
}

/* time() with an out-pointer (the stored value is not modelled). */
time_t time_into(time_t *t)
{
  return time(t);
}

time_t now(void)
{
  return time(NULL);
}
