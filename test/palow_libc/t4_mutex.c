#include <pthread.h>
#include <stddef.h>

/* Clients of the tier 4 pthread mutex contracts. */
#define MX PL_T4_MUTEX_LAYOUT

/* Lock, touch data the caller already owns, unlock (memcached's
   lock/unlock pattern: no ownership comes from the lock). */
int bump(_plain pthread_mutex_t *m, int *x)
  _ghost_arg(pl_t4_perm p)
  _preserves(_inline_pulse(PL_T4.mutex $(m) MX $(p)))
  _requires(*x < 1000)
  _ensures(return == 0 ==> *x == _old(*x) + 1)
{
  int r = pthread_mutex_lock(m);
  if (r != 0) {
    _ghost_stmt(PL_T4.not_acquired $(m));
    return -1;
  }
  _ghost_stmt(PL_T4.acquired $(m));
  *x = *x + 1;
  pthread_mutex_unlock(m);
  return 0;
}

/* trylock: EBUSY (or any nonzero result) means not acquired. */
int try_bump(_plain pthread_mutex_t *m, int *x)
  _ghost_arg(pl_t4_perm p)
  _preserves(_inline_pulse(PL_T4.mutex $(m) MX $(p)))
  _requires(*x < 1000)
  _ensures(return == 0 ==> *x == _old(*x) + 1)
  _ensures(return != 0 ==> *x == _old(*x))
{
  int r = pthread_mutex_trylock(m);
  if (r != 0) {
    _ghost_stmt(PL_T4.not_acquired $(m));
    return r;
  }
  _ghost_stmt(PL_T4.acquired $(m));
  *x = *x + 1;
  pthread_mutex_unlock(m);
  return 0;
}

/* Two holders of half the mutex each (what two threads get), then the
   halves are gathered back to destroy it. */
void halves(_plain pthread_mutex_t *m, int *x, int *y)
  _preserves(_inline_pulse(PL_T4.mutex $(m) MX 1.0R))
  _requires(*x < 1000 && *y < 1000)
{
  _ghost_stmt(PL_T4.share $(m));
  bump(m, x);
  bump(m, y);
  _ghost_stmt(PL_T4.gather $(m));
}

/* Init / use / destroy of a local mutex with default attributes. */
int lifecycle(int *x)
  _requires(*x < 1000)
{
  pthread_mutex_t m;
  _ghost_stmt(unfold (union_pthread_mutex_t_anon_1_pts_to_uninit $&(m)); PL_T4.storage_intro $&(m) MX);
  if (pthread_mutex_init(&m, NULL) != 0) {
    _ghost_stmt(PL_T4.init_failed $&(m); PL_T4.storage_elim $&(m); union_pthread_mutex_t_anon_1_claim_uninit $&(m));
    return -1;
  }
  _ghost_stmt(PL_T4.init_ok $&(m));
  bump(&m, x);
  pthread_mutex_destroy(&m);
  _ghost_stmt(PL_T4.storage_elim $&(m); union_pthread_mutex_t_anon_1_claim_uninit $&(m));
  return 0;
}

