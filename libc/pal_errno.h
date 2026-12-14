/* <errno.h> (C11 7.5, POSIX errno, glibc).

   `errno` is a modifiable int lvalue with thread storage duration; glibc
   spells it `(*__errno_location ())`. Here it is redefined as the mutable
   global `__pal_errno`, so `errno` in code and in contracts names the calling
   thread's errno cell and `_live(errno)` owns it. A function that reads or
   writes errno, or calls one that may, carries `_live(errno)` in its
   _requires/_ensures; `errno` / `_old(errno)` in a contract is its value.

   Trusted: there is one cell where C has one per thread, which is sound for a
   single thread's proof as long as each thread's entry point (main, a
   pthread_create start routine) assumes `_live(errno)` and never hands it to
   another thread.

   <errno.h> is included first so that its own `#define errno` is consumed by
   its include guard and the redefinition below sticks. Writing through
   `*__errno_location()` is rejected by PAL (a store through a computed
   pointer); code must use `errno`. */
#include <errno.h>
extern int __pal_errno;
#undef errno
#define errno __pal_errno

/* glibc: the address of the calling thread's errno; needs no ownership. */
_ensures(return == &errno)
extern int *__errno_location(void);
