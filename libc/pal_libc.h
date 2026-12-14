#ifndef PAL_LIBC_H
#define PAL_LIBC_H
/* Trusted PAL contracts for common libc functions (glibc, LP64, "C" locale).
   Force-include into every translation unit:
     pal --include libc/pal_libc.h -I libc foo.c
   Each pal_<header>.h redeclares the functions of that libc header with
   their contracts; a plain compiler sees nothing. See README.md for the
   trusted assumptions. */
#include "pal.h"

#ifdef C2PULSE
#include <stddef.h>
#include "pal_errno.h"
#include "pal_string.h"
#include "pal_ctype.h"
#include "pal_stdlib.h"
#include "pal_unistd.h"
#include "pal_socket.h"
#include "pal_stdio.h"
#include "pal_time.h"
#include "pal_signal.h"
#endif

#endif
