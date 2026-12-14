/* Tier 2 trusted glibc declarations (inside #ifdef C2PULSE). */

/* errno: see contracts/t2.h. The calling thread's errno cell is modelled as
   the mutable global __pal_errno (bring-your-own-permission: _live(errno)).
   <errno.h> is included first so that its own `#define errno` is consumed
   by its include guard and the redefinition below sticks. */
#include <errno.h>
extern int __pal_errno;
#undef errno
#define errno __pal_errno

PL___ERRNO_LOCATION_CONTRACT()
extern int *__errno_location(void);

/* <ctype.h>: the classification functions as calls (glibc otherwise expands
   them to lookups in the __ctype_b_loc() table, which PAL cannot model). */
#define __NO_CTYPE 1
PL_ISDIGIT_CONTRACT(c)
extern int isdigit(int c);
PL_ISSPACE_CONTRACT(c)
extern int isspace(int c);
PL_ISALPHA_CONTRACT(c)
extern int isalpha(int c);
PL_ISALNUM_CONTRACT(c)
extern int isalnum(int c);
PL_ISXDIGIT_CONTRACT(c)
extern int isxdigit(int c);
PL_ISUPPER_CONTRACT(c)
extern int isupper(int c);
PL_ISLOWER_CONTRACT(c)
extern int islower(int c);
PL_ISPRINT_CONTRACT(c)
extern int isprint(int c);
PL_TOLOWER_CONTRACT(c)
extern int tolower(int c);
PL_TOUPPER_CONTRACT(c)
extern int toupper(int c);

/* <stdlib.h> integer conversions (LP64). endptr is required non-null: PAL
   cannot state a postcondition about *endptr for a _nullable pointer. */
PL_STRTOUL_CONTRACT(nptr, endptr, base)
extern unsigned long strtoul(_array const char *nptr, _out char **endptr, int base);
PL_STRTOULL_CONTRACT(nptr, endptr, base)
extern unsigned long long strtoull(_array const char *nptr, _out char **endptr, int base);
PL_STRTOL_CONTRACT(nptr, endptr, base)
extern long strtol(_array const char *nptr, _out char **endptr, int base);
PL_STRTOLL_CONTRACT(nptr, endptr, base)
extern long long strtoll(_array const char *nptr, _out char **endptr, int base);
PL_ATOI_CONTRACT(nptr)
extern int atoi(_array const char *nptr);
