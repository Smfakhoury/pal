/* Tier 4: trusted-only: pthread mutex, fd I/O, stdio, process, time.
   No reference implementations: these are OS/runtime boundaries. Every clause
   is a trusted assumption about glibc/Linux, checked by tests/conformance/t4_*.c.
   The F* predicates PL_T4.* are defined in models/t4.h. errno uses the
   tier 2 model (contracts/t2.h); see the errno section below. */

/* ---- pthread mutex (POSIX.1-2017 pthread_mutex_*; glibc nptl) ----
   Concurrency model: no lock invariant. A mutex is held through
   PL_T4.mutex m sz al p (a fraction p of an initialised mutex, shareable
   between threads); lock/unlock move NO ownership of the data the mutex
   protects -- a client must already own what it touches (data-race freedom
   is a trusted assumption, docs/t4.md). What lock adds is PL_T4.held, the
   capability to unlock, so unlock-without-lock and destroy-while-locked
   (undefined for PTHREAD_MUTEX_DEFAULT) are refused. Only attr == NULL is
   allowed: robust mutexes can acquire and still return EOWNERDEAD, and
   protocol attributes add EINVAL paths; the default mutex has neither. */
#define PL_T4_MUTEX_LAYOUT (SizeT.v $(sizeof(pthread_mutex_t))) $(_Alignof(pthread_mutex_t))

/* POSIX pthread_mutex_init: returns 0 on success, else an error number
   (EAGAIN, ENOMEM, EPERM) and the storage is still the caller's. */
#define PL_PTHREAD_MUTEX_INIT_CONTRACT(mutex, attr) \
  _requires(attr == NULL) \
  _requires(_inline_pulse(PL_T4.storage $(mutex) PL_T4_MUTEX_LAYOUT)) \
  _ensures(_inline_pulse(PL_T4.init_result $(mutex) PL_T4_MUTEX_LAYOUT (Int32.v $(return)))) \
  _ensures(return >= 0)

/* POSIX pthread_mutex_destroy: destroying an initialised, unlocked mutex no
   other thread references (full fraction, so no PL_T4.held is outstanding)
   is defined; it returns 0 or an error number. The storage goes back to the
   caller either way (after a failed destroy the object is not promised to
   be usable, so it is returned as raw storage). */
#define PL_PTHREAD_MUTEX_DESTROY_CONTRACT(mutex) \
  _requires(_inline_pulse(PL_T4.mutex $(mutex) PL_T4_MUTEX_LAYOUT 1.0R)) \
  _ensures(_inline_pulse(PL_T4.storage $(mutex) PL_T4_MUTEX_LAYOUT)) \
  _ensures(return >= 0)

/* POSIX pthread_mutex_lock: returns 0 when the calling thread now owns the
   mutex, else an error number (EINVAL, EAGAIN, EDEADLK, ...) and it is not
   acquired. No termination claim (relocking a default mutex may deadlock). */
#define PL_PTHREAD_MUTEX_LOCK_CONTRACT(mutex, p) \
  _ghost_arg(pl_t4_perm p) \
  _requires(_inline_pulse(PL_T4.mutex $(mutex) PL_T4_MUTEX_LAYOUT $(p))) \
  _ensures(_inline_pulse(PL_T4.lock_result $(mutex) PL_T4_MUTEX_LAYOUT $(p) (Int32.v $(return)))) \
  _ensures(return >= 0)

/* POSIX pthread_mutex_trylock: as lock, but returns EBUSY instead of
   blocking when the mutex is held; it is acquired iff it returns 0. */
#define PL_PTHREAD_MUTEX_TRYLOCK_CONTRACT(mutex, p) \
  _ghost_arg(pl_t4_perm p) \
  _requires(_inline_pulse(PL_T4.mutex $(mutex) PL_T4_MUTEX_LAYOUT $(p))) \
  _ensures(_inline_pulse(PL_T4.lock_result $(mutex) PL_T4_MUTEX_LAYOUT $(p) (Int32.v $(return)))) \
  _ensures(return >= 0)

/* POSIX pthread_mutex_unlock: the caller holds the mutex (PL_T4.held). The
   hold is given up; the result (0, or an error number) is not promised to
   be 0. */
#define PL_PTHREAD_MUTEX_UNLOCK_CONTRACT(mutex, p) \
  _ghost_arg(pl_t4_perm p) \
  _requires(_inline_pulse(PL_T4.held $(mutex) PL_T4_MUTEX_LAYOUT $(p))) \
  _ensures(_inline_pulse(PL_T4.mutex $(mutex) PL_T4_MUTEX_LAYOUT $(p))) \
  _ensures(return >= 0)

/* ---- errno (tier 2 model, contracts/t2.h) ----
   Every function below that C11 7.5p3 / POSIX allow to modify errno
   requires and returns the calling thread's errno cell, PL_ERRNO_LIVE(), with
   its value havocked (`_live` in _ensures is a fresh existential: nothing is
   promised about errno, in particular not that it is unchanged). Where POSIX
   says the failure result comes "with errno set to indicate the error", the
   link `failure ==> errno != 0` is stated (POSIX errno: error numbers are
   positive; "No function in this volume shall set errno to 0"). pthread_*
   return error numbers and do not use errno (POSIX 2.3); exit/abort do not
   return. */
#define PL_T4_ERRNO _requires(PL_ERRNO_LIVE()) _ensures(PL_ERRNO_LIVE())

/* ---- file descriptors (POSIX.1-2017 read/write/open/close; socket API) ----
   fd validity is not required: an invalid fd is an EBADF error, not UB.
   Buffers are `_array void *` (PAL: an array of initialised unsigned char;
   docs/t4.md on uninitialised storage). */

/* POSIX read: "shall attempt to read nbyte bytes ... into the buffer pointed
   to by buf"; returns the number of bytes read (0 at end of file, never more
   than nbyte) or -1. Only buf[0..nbyte) may be written; bytes at and beyond
   nbyte are untouched. Which of buf[0..nbyte) are written is not promised
   (on -1 the buffer is unspecified), so nothing is said about them. */
#define PL_READ_CONTRACT(fd, buf, nbyte) \
  _requires(nbyte <= buf._length) \
  _ensures(return == -1 || (return >= 0 && return <= nbyte)) \
  _ensures(buf._length == _old(buf._length)) \
  _ensures(_forall(size_t k, nbyte <= k && k < buf._length ==> \
           ((unsigned char *)buf)[k] == _old(((unsigned char *)buf)[k]))) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX write: reads buf[0..nbyte) (const: unchanged); returns the number
   of bytes written, at most nbyte, or -1. */
#define PL_WRITE_CONTRACT(fd, buf, nbyte) \
  _requires(nbyte <= buf._length) \
  _ensures(return == -1 || (return >= 0 && return <= nbyte)) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX recv/send: read/write on a socket with flags. MSG_PEEK etc. do not
   change the footprint; recv with MSG_TRUNC on a datagram socket returns the
   real datagram length, which can exceed len, so MSG_TRUNC is excluded. */
#define PL_RECV_CONTRACT(sockfd, buf, len, flags) \
  _requires(len <= buf._length) \
  _requires((flags & MSG_TRUNC) == 0) \
  _ensures(return == -1 || (return >= 0 && return <= len)) \
  _ensures(buf._length == _old(buf._length)) \
  _ensures(_forall(size_t k, len <= k && k < buf._length ==> \
           ((unsigned char *)buf)[k] == _old(((unsigned char *)buf)[k]))) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)
#define PL_SEND_CONTRACT(sockfd, buf, len, flags) \
  _requires(len <= buf._length) \
  _ensures(return == -1 || (return >= 0 && return <= len)) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX open: path is a string (NUL inside the array); returns a new
   (non-negative) descriptor or -1. The variadic mode is read only with
   O_CREAT/O_TMPFILE; PAL drops variadic arguments (docs/t4.md), so the
   contract cannot see it. */
#define PL_OPEN_CONTRACT(path, oflag) \
  _requires(_exists(size_t i, i < path._length && path[i] == 0)) \
  _ensures(return >= -1) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX close: 0 or -1. */
#define PL_CLOSE_CONTRACT(fd) \
  _ensures(return == 0 || return == -1) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX socket: a new non-negative descriptor or -1. */
#define PL_SOCKET_CONTRACT(domain, type, protocol) \
  _ensures(return >= -1) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX chdir: path is a string; 0 or -1. */
#define PL_CHDIR_CONTRACT(path) \
  _requires(_exists(size_t i, i < path._length && path[i] == 0)) \
  _ensures(return == 0 || return == -1) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* POSIX fstat: 0 (buf filled) or -1. On success st_size >= 0 (Linux: i_size
   is a non-negative loff_t for every file type; POSIX only defines it for
   regular files and symlinks). buf is taken initialised (default
   ownership): on failure glibc leaves it unwritten, so an `_out` contract
   would claim bytes that were never stored. */
#define PL_FSTAT_CONTRACT(fd, buf) \
  _ensures(return == 0 || return == -1) \
  _ensures(return == 0 ==> buf->st_size >= 0) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* ---- stdio (ISO C11 7.21; POSIX.1-2017) ----
   FILE * is an opaque trusted handle (`_plain`: no ownership; that the
   stream is open is a caller obligation, docs/t4.md). Format strings are
   terminated `_array const char *`; the variadic arguments are dropped by PAL
   (no ownership, no type check): format/argument agreement is a trusted
   caller obligation. C locale. */

#define PL_T4_STRING(s) _exists(size_t i, i < s._length && s[i] == 0)

/* C11 7.21.6.5 snprintf: writes at most n bytes (incl. the NUL) to s;
   if n > 0 the output is NUL-terminated (at s[r] if it fits, else at
   s[n-1]); returns the would-be length r (not counting the NUL) or a
   negative value on an encoding/overflow error. Bytes at and beyond n are
   untouched. Embedded NULs (%c with 0) mean s[0..r) need not be NUL-free,
   so nothing is said about it. */
#define PL_SNPRINTF_CONTRACT(s, n, format) \
  _requires(n <= s._length) \
  _requires(PL_T4_STRING(format)) \
  _ensures(s._length == _old(s._length)) \
  _ensures(_forall(size_t k, n <= k && k < s._length ==> s[k] == _old(s[k]))) \
  _ensures(return >= 0 && return < n ==> s[return] == 0) \
  _ensures(return >= 0 && n > 0 && return >= n ==> s[n - 1] == 0) \
  PL_T4_ERRNO \
  _ensures(return < 0 ==> errno != 0)

/* C11 7.21.6.1 fprintf: bytes transmitted or a negative value. */
#define PL_FPRINTF_CONTRACT(stream, format) \
  _requires(PL_T4_STRING(format)) \
  PL_T4_ERRNO \
  _ensures(return < 0 ==> errno != 0)

/* C11 7.21.7.4 fputs: nonnegative on success, EOF on error. */
#define PL_FPUTS_CONTRACT(s, stream) \
  _requires(PL_T4_STRING(s)) \
  _ensures(return >= 0 || return == EOF) \
  PL_T4_ERRNO \
  _ensures(return == EOF ==> errno != 0)

/* C11 7.21.8.2 fwrite: reads size*nmemb bytes of ptr; returns the number of
   elements written, at most nmemb. */
#define PL_FWRITE_CONTRACT(ptr, size, nmemb, stream) \
  _requires(size * nmemb <= ptr._length) \
  _ensures(return <= nmemb) \
  PL_T4_ERRNO

/* C11 7.21.7.2 fgets: reads at most n-1 chars into s and NUL-terminates;
   returns s, or NULL (EOF with nothing read: s unchanged; read error: s
   indeterminate). Bytes at and beyond n are untouched. */
#define PL_FGETS_CONTRACT(s, n, stream) \
  _requires(n > 0 && n <= s._length) \
  _ensures(s._length == _old(s._length)) \
  _ensures(_forall(size_t k, n <= k && k < s._length ==> s[k] == _old(s[k]))) \
  _ensures(return == NULL || return == s) \
  _ensures(return != NULL ==> _exists(size_t i, i < n && s[i] == 0)) \
  PL_T4_ERRNO

/* C11 7.21.10.4 perror: reads the string s. C also allows s == NULL;
   the model takes a non-null `_array` (PAL cannot call a `_nullable _array`
   parameter with NULL, docs/t4.md), which only restricts callers. */
#define PL_PERROR_CONTRACT(s) \
  _requires(PL_T4_STRING(s)) \
  PL_T4_ERRNO

/* C11 7.21.5.1 fclose: 0 or EOF; the stream is closed either way. */
#define PL_FCLOSE_CONTRACT(stream) \
  _ensures(return == 0 || return == EOF) \
  PL_T4_ERRNO \
  _ensures(return == EOF ==> errno != 0)

/* C11 7.21.5.3 fopen: a stream or NULL. POSIX also sets errno on NULL;
   that link is not stated: PAL mis-scopes an ensures mentioning both a
   `_nullable` return and errno ("Identifier not found: gval___pal_errno'"). */
#define PL_FOPEN_CONTRACT(filename, mode) \
  _requires(PL_T4_STRING(filename)) \
  _requires(PL_T4_STRING(mode)) \
  PL_T4_ERRNO

/* POSIX fileno: the descriptor or -1 (EBADF). */
#define PL_FILENO_CONTRACT(stream) \
  _ensures(return >= -1) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* ---- process (C11 7.22.4, 7.14.2; POSIX) ----
   exit/abort do not return: `_ensures(0)` (no `_noreturn` in PAL; a call is
   a dead end for the verifier). exit runs atexit handlers and flushes
   streams: trusted to touch no memory the caller owns. */
#define PL_EXIT_CONTRACT(status) \
  _ensures(0)
#define PL_ABORT_CONTRACT() \
  _ensures(0)

/* C11 7.14.2.1 raise: 0 on success, nonzero otherwise; may not return
   (default action of the signal), which partial correctness covers. */
#define PL_RAISE_CONTRACT(sig) \
  PL_T4_ERRNO \
  _ensures(return != 0 ==> errno != 0)

/* ---- time ---- */

/* POSIX gettimeofday: "shall return 0 and no value shall be reserved to
   indicate an error"; tz must be NULL (obsolescent; non-NULL is
   unspecified). tv_usec is in [0, 1000000). */
#define PL_GETTIMEOFDAY_CONTRACT(tv, tz) \
  _requires(tz == NULL) \
  _ensures(return == 0) \
  _ensures(tv->tv_usec >= 0 && tv->tv_usec < 1000000) \
  PL_T4_ERRNO

/* POSIX clock_gettime: 0 (tp written, tv_nsec in [0, 1e9)) or -1 (EINVAL:
   unsupported clock; tp not written, hence initialised ownership, not
   `_out`). */
#define PL_CLOCK_GETTIME_CONTRACT(clock_id, tp) \
  _ensures(return == 0 || return == -1) \
  _ensures(return == 0 ==> tp->tv_nsec >= 0 && tp->tv_nsec < 1000000000) \
  PL_T4_ERRNO \
  _ensures(return == -1 ==> errno != 0)

/* C11 7.27.2.4 time: the calendar time or (time_t)(-1); "if timer is not a
   null pointer, the return value is also assigned to the object it points
   to". PAL rejects `*timer` in a contract when timer is `_nullable`
   ("contract is weakened"), so the store is not stated: footprint only
   (*timer owned and left initialised). */
#define PL_TIME_CONTRACT(timer) \
  PL_T4_ERRNO

/* ---- other threads API (POSIX.1-2017) ---- */

/* pthread_join with retval == NULL writes nothing; transfers nothing back
   from the joined thread (no thread-ownership model). 0 or an error number. */
#define PL_PTHREAD_JOIN_CONTRACT(thread, retval) \
  _requires(retval == NULL) \
  _ensures(return >= 0)

/* pthread_key_create: *key written on success only (initialised
   ownership); only a NULL destructor (PAL cannot call function pointers
   from a contract). */
#define PL_PTHREAD_KEY_CREATE_CONTRACT(key, destructor) \
  _requires(destructor == NULL) \
  _ensures(return >= 0)

/* pthread_setspecific stores value (never dereferenced: `_plain`). */
#define PL_PTHREAD_SETSPECIFIC_CONTRACT(key, value) \
  _ensures(return >= 0)

/* pthread_setname_np (GNU): name is a string; ERANGE if longer than 15
   bytes (an error, not UB). 0 or an error number. */
#define PL_PTHREAD_SETNAME_NP_CONTRACT(thread, name) \
  _requires(PL_T4_STRING(name)) \
  _ensures(return >= 0)
