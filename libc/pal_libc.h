#ifndef PAL_LIBC_H
#define PAL_LIBC_H
/* Canonical trusted contracts for common glibc functions (string/mem, ctype,
   errno, strto*, realloc/strdup, fd I/O, stdio, pthread mutexes, time).
   Force-include it into every translation unit: pal --include pal_libc.h.
   Under C2PULSE each glibc declaration carries one PL_<FN>_CONTRACT from
   contracts/; for a normal compiler only the macros are defined. See
   README.md for scope and trusted assumptions. */
#include "pl_contracts.h"

#ifdef C2PULSE
#include "models/t1.h"
#include "models/t2.h"
#include "models/t3.h"
#include "models/t4.h"
#endif

#endif
