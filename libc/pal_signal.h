/* <signal.h> (C11 7.14.2.1 raise). 0 on success, nonzero otherwise; may not
   return (the signal's default action), which partial correctness covers. */
#include <signal.h>

_requires(_live(errno))
_ensures(_live(errno))
_ensures(return != 0 ==> errno != 0)
extern int raise(int sig);
