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

/* Elapsed microseconds between two samples, with the usec field in range
   (no carry overflow in the subtraction). */
long usec_part(void)
  _ensures(return >= 0 && return < 1000000)
{
  struct timeval tv;
  gettimeofday(&tv, NULL);
  return tv.tv_usec;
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
