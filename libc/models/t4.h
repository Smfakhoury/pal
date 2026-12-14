/* Tier 4 trusted glibc declarations (inside #ifdef C2PULSE). */
#include <pthread.h>

_type(pl_t4_perm, perm)

/* Predicates of the tier 4 contracts. Their definitions and the ghost steps
   are checked by F*; only the contracts that use them are trusted. They are
   transparent: nothing but discipline stops a client folding PL_T4.mutex
   from raw storage, which the contracts do not license (docs/t4.md, trusted
   assumptions); the ghost steps here are the sanctioned ways to make one. */
_include_pulse(PL_T4,
  module SZ = FStar.SizeT
  (* Storage for a pthread object: sz bytes at alignment al, any contents. *)
  let storage ([@@@mkey] m: ptr) (sz: nat) (al: SZ.t) : slprop =
    exists* (b: bytes). mem_pts_to m 1.0R b ** pure (len b == sz /\ aligned m al)
  (* A fraction p of an initialised mutex. Its bytes belong to the pthread
     runtime; the client never reads or writes them. *)
  let mutex ([@@@mkey] m: ptr) (sz: nat) (al: SZ.t) (p: perm) : slprop =
    exists* (b: bytes). mem_pts_to m p b ** pure (len b == sz /\ aligned m al)
  (* The calling thread holds the mutex, acquired through fraction p. *)
  let held ([@@@mkey] m: ptr) (sz: nat) (al: SZ.t) (p: perm) : slprop =
    exists* (b: bytes). mem_pts_to m p b ** pure (len b == sz /\ aligned m al)
  let init_result ([@@@mkey] m: ptr) (sz: nat) (al: SZ.t) (r: int) : slprop =
    if r = 0 then mutex m sz al 1.0R else storage m sz al
  let lock_result ([@@@mkey] m: ptr) (sz: nat) (al: SZ.t) (p: perm) (r: int) : slprop =
    if r = 0 then held m sz al p else mutex m sz al p

  ghost fn init_ok (m: ptr) (#sz: nat) (#al: SZ.t) (#r: int)
    requires init_result m sz al r ** pure (r == 0)
    ensures  mutex m sz al 1.0R
  { rewrite (init_result m sz al r) as (mutex m sz al 1.0R) }
  ghost fn init_failed (m: ptr) (#sz: nat) (#al: SZ.t) (#r: int)
    requires init_result m sz al r ** pure (r <> 0)
    ensures  storage m sz al
  { rewrite (init_result m sz al r) as (storage m sz al) }
  ghost fn acquired (m: ptr) (#sz: nat) (#al: SZ.t) (#p: perm) (#r: int)
    requires lock_result m sz al p r ** pure (r == 0)
    ensures  held m sz al p
  { rewrite (lock_result m sz al p r) as (held m sz al p) }
  ghost fn not_acquired (m: ptr) (#sz: nat) (#al: SZ.t) (#p: perm) (#r: int)
    requires lock_result m sz al p r ** pure (r <> 0)
    ensures  mutex m sz al p
  { rewrite (lock_result m sz al p r) as (mutex m sz al p) }

  ghost fn share (m: ptr) (#sz: nat) (#al: SZ.t) (#p: perm)
    requires mutex m sz al p
    ensures  mutex m sz al (p /. 2.0R) ** mutex m sz al (p /. 2.0R)
  {
    unfold mutex m sz al p;
    mem_share m;
    fold mutex m sz al (p /. 2.0R);
    fold mutex m sz al (p /. 2.0R);
  }
  ghost fn gather (m: ptr) (#sz: nat) (#al: SZ.t) (#p #q: perm)
    requires mutex m sz al p ** mutex m sz al q
    ensures  mutex m sz al (p +. q)
  {
    unfold mutex m sz al p;
    unfold mutex m sz al q;
    mem_gather m;
    fold mutex m sz al (p +. q);
  }
  (* Raw bytes <-> storage: how a client turns its own object (a local, a
     malloc block, a struct field, revealed to bytes) into mutex storage. *)
  ghost fn storage_intro (m: ptr) (sz: nat) (al: SZ.t) (#b: bytes)
    requires mem_pts_to m 1.0R b ** pure (len b == sz /\ aligned m al)
    ensures  storage m sz al
  { fold storage m sz al }
  ghost fn storage_elim (m: ptr) (#sz: nat) (#al: SZ.t)
    requires storage m sz al
    ensures  exists* (b: bytes). mem_pts_to m 1.0R b ** pure (len b == sz /\ aligned m al)
  { unfold storage m sz al }
  (* PTHREAD_MUTEX_INITIALIZER: in glibc it is all-zero bytes (checked by
     tests/conformance/t4_pthread_mutex.c), so zeroed storage is an
     initialised default mutex. *)
  ghost fn static_init (m: ptr) (sz: nat) (al: SZ.t)
    requires mem_pts_to m 1.0R (zeroed sz) ** pure (aligned m al)
    ensures  mutex m sz al 1.0R
  { fold mutex m sz al 1.0R }
)

PL_PTHREAD_MUTEX_INIT_CONTRACT(mutex, attr)
extern int pthread_mutex_init(_plain pthread_mutex_t *mutex, _plain const pthread_mutexattr_t *attr);
PL_PTHREAD_MUTEX_DESTROY_CONTRACT(mutex)
extern int pthread_mutex_destroy(_plain pthread_mutex_t *mutex);
PL_PTHREAD_MUTEX_LOCK_CONTRACT(mutex, p)
extern int pthread_mutex_lock(_plain pthread_mutex_t *mutex);
PL_PTHREAD_MUTEX_TRYLOCK_CONTRACT(mutex, p)
extern int pthread_mutex_trylock(_plain pthread_mutex_t *mutex);
PL_PTHREAD_MUTEX_UNLOCK_CONTRACT(mutex, p)
extern int pthread_mutex_unlock(_plain pthread_mutex_t *mutex);

#include <fcntl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

PL_READ_CONTRACT(fd, buf, nbytes)
extern ssize_t read(int fd, _array void *buf, size_t nbytes);
PL_WRITE_CONTRACT(fd, buf, n)
extern ssize_t write(int fd, _array const void *buf, size_t n);
PL_RECV_CONTRACT(fd, buf, n, flags)
extern ssize_t recv(int fd, _array void *buf, size_t n, int flags);
PL_SEND_CONTRACT(fd, buf, n, flags)
extern ssize_t send(int fd, _array const void *buf, size_t n, int flags);
PL_OPEN_CONTRACT(file, oflag)
extern int open(_array const char *file, int oflag, ...);
PL_CLOSE_CONTRACT(fd)
extern int close(int fd);
PL_SOCKET_CONTRACT(domain, type, protocol)
extern int socket(int domain, int type, int protocol);
PL_CHDIR_CONTRACT(path)
extern int chdir(_array const char *path);
PL_FSTAT_CONTRACT(fd, buf)
extern int fstat(int fd, struct stat *buf);

#include <stdio.h>

PL_SNPRINTF_CONTRACT(s, maxlen, format)
extern int snprintf(_array char *s, size_t maxlen, _array const char *format, ...);
PL_FPRINTF_CONTRACT(stream, format)
extern int fprintf(_plain FILE *stream, _array const char *format, ...);
PL_FPUTS_CONTRACT(s, stream)
extern int fputs(_array const char *s, _plain FILE *stream);
PL_FWRITE_CONTRACT(ptr, size, n, s)
extern size_t fwrite(_array const void *ptr, size_t size, size_t n, _plain FILE *s);
PL_FGETS_CONTRACT(s, n, stream)
extern _plain char *fgets(_array char *s, int n, _plain FILE *stream);
PL_PERROR_CONTRACT(s)
extern void perror(_array const char *s);
PL_FCLOSE_CONTRACT(stream)
extern int fclose(_plain FILE *stream);
PL_FOPEN_CONTRACT(filename, modes)
extern _nullable _plain FILE *fopen(_array const char *filename, _array const char *modes);
PL_FILENO_CONTRACT(stream)
extern int fileno(_plain FILE *stream);

#include <signal.h>
#include <stdlib.h>
#include <sys/time.h>
#include <time.h>

PL_EXIT_CONTRACT(status)
extern void exit(int status);
PL_ABORT_CONTRACT()
extern void abort(void);
PL_RAISE_CONTRACT(sig)
extern int raise(int sig);
PL_GETTIMEOFDAY_CONTRACT(tv, tz)
extern int gettimeofday(_out struct timeval *tv, _plain void *tz);
PL_CLOCK_GETTIME_CONTRACT(clock_id, tp)
extern int clock_gettime(clockid_t clock_id, struct timespec *tp);
PL_TIME_CONTRACT(timer)
extern time_t time(_nullable time_t *timer);
PL_PTHREAD_JOIN_CONTRACT(th, thread_return)
extern int pthread_join(pthread_t th, _plain void **thread_return);
PL_PTHREAD_KEY_CREATE_CONTRACT(key, destr_function)
extern int pthread_key_create(pthread_key_t *key, _plain void (*destr_function)(void *));
PL_PTHREAD_SETSPECIFIC_CONTRACT(key, pointer)
extern int pthread_setspecific(pthread_key_t key, _plain const void *pointer);
PL_PTHREAD_SETNAME_NP_CONTRACT(target_thread, name)
extern int pthread_setname_np(pthread_t target_thread, _array const char *name);
