#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <sys/time.h>
#include <time.h>

/* Clients of the tier 4 process/time/thread contracts. */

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

int join(pthread_t th)
  _ensures(return >= 0)
{
  return pthread_join(th, NULL);
}

int make_key(pthread_key_t *key, _plain const void *v)
  _ensures(return >= 0)
{
  int r = pthread_key_create(key, NULL);
  if (r != 0)
    return r;
  return pthread_setspecific(*key, v);
}

int name_thread(pthread_t th, _array const char *name)
  _requires(_exists(size_t i, i < name._length && name[i] == 0))
  _ensures(return >= 0)
{
  return pthread_setname_np(th, name);
}
