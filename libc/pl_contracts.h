#ifndef PL_CONTRACTS_H
#define PL_CONTRACTS_H
/* Canonical libc contracts. Each PL_<FN>_CONTRACT is attached both to the
   verified reference implementation pl_<fn> (src/) and to the trusted glibc
   declaration <fn> (pal_libc.h), so the trusted boundary is exactly
   the contract that was proved implementable. Every clause must hold for
   glibc (checked by tests/conformance) and be no stronger than ISO C/POSIX. */
#include "pal.h"
#include <stddef.h>

#include "contracts/t1.h"
#include "contracts/t2.h"
#include "contracts/t3.h"
#include "contracts/t4.h"

#endif
