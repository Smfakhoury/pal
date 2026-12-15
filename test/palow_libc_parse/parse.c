#include <ctype.h>
#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>

/* errno is written and read as in C; the function carries the thread's errno
   cell (memcached safe_strtoull: `errno = 0; ... if (errno == ERANGE)`). */
int errno_roundtrip(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(errno == 0 && return == 0)
{
  errno = ERANGE;
  int saw = errno == ERANGE;
  errno = 0;
  return saw ? errno : 1;
}

/* A callee that may write errno hands the cell back to its caller. */
void errno_callee(void)
  _requires(_live(errno))
  _ensures(_live(errno))
{
  errno = EINVAL;
}

int errno_caller(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(errno == 0)
{
  errno_callee();
  errno = 0;
  return 0;
}

/* memcached xisspace(c) == isspace((unsigned char)c) on a string's characters
   (safe_strtoull_len skips leading space). Returns the index of the first
   non-space character. */
size_t skip_space(_array const char *s)
  _requires(_exists(size_t i, i < s._length && s[i] == 0))
  _ensures(return < s._length)
  _ensures(_forall(size_t k, k < return ==> libc_isspace((unsigned char)s[k])))
  _ensures(!libc_isspace((unsigned char)s[return]))
{
  size_t n = 0;
  while (isspace((unsigned char)s[n]))
    _invariant(n < s._length)
    _invariant(_exists(size_t i, n <= i && i < s._length && s[i] == 0))
    _invariant(_forall(size_t k, k < n ==> libc_isspace((unsigned char)s[k])))
    n++;
  return n;
}

/* Every classification is usable on EOF and on any unsigned char value, and
   its result is the C-locale class. */
int classify(unsigned char ch)
  _ensures(return == (libc_isdigit(ch) ? 1 : 0))
{
  int c = ch;
  int eof_alpha = isalpha(-1);
  _assert(eof_alpha == 0);
  if (isdigit(c)) {
    int an = isalnum(c), xd = isxdigit(c), pr = isprint(c), sp = isspace(c), al = isalpha(c);
    _assert(an != 0 && xd != 0 && pr != 0 && sp == 0 && al == 0);
    return 1;
  }
  return 0;
}

/* Case mapping in the C locale. */
int case_fold(void)
  _ensures(return == 1)
{
  int a = tolower('Q');
  int b = toupper('q');
  int e = tolower(-1);
  int d = toupper('7');
  return a == 'q' && b == 'Q' && e == -1 && d == '7' && isupper(b) && islower(a);
}

/* mcmc/proto_parser pattern: accumulate decimal digits with isdigit. */
unsigned digits_prefix(_array const char *s)
  _requires(_exists(size_t i, i < s._length && s[i] == 0))
  _ensures(return < s._length)
  _ensures(_forall(size_t k, k < return ==> libc_isdigit(s[k])))
{
  unsigned n = 0;
  while (isdigit((unsigned char)s[n]))
    _invariant(n < s._length)
    _invariant(_exists(size_t i, n <= i && i < s._length && s[i] == 0))
    _invariant(_forall(size_t k, k < n ==> libc_isdigit(s[k])))
    n++;
  return n;
}

/* memcached safe_strtoull: decimal parse that rejects overflow and input
   without digits. */
bool safe_strtoull(_array const char *str, _out unsigned long long *out)
  _requires(_exists(size_t i, i < str._length && str[i] == 0))
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return ==> *out == libc_strtou_value(_inline_pulse((reveal val_str)), 10, 18446744073709551615))
  _ensures(return ==> !libc_strtou_erange(_inline_pulse((reveal val_str)), 10, 18446744073709551615))
  _ensures(return ==> libc_strto_end(_inline_pulse((reveal val_str)), 10) != 0)
{
  char *endptr;
  errno = 0;
  unsigned long long ull = strtoull(str, &endptr, 10);
  if (errno == ERANGE || str == endptr) {
    *out = 0;
    return false;
  }
  *out = ull;
  return true;
}

/* memcached safe_strtoll / safe_strtol: signed decimal parse. */
bool safe_strtoll(_array const char *str, _out long long *out)
  _requires(_exists(size_t i, i < str._length && str[i] == 0))
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return ==> *out == libc_strtos_value(_inline_pulse((reveal val_str)), 10, -9223372036854775807 - 1, 9223372036854775807))
  _ensures(return ==> !libc_strtos_erange(_inline_pulse((reveal val_str)), 10, -9223372036854775807 - 1, 9223372036854775807))
{
  char *endptr;
  errno = 0;
  long long l = strtoll(str, &endptr, 10);
  if (errno == ERANGE || str == endptr) {
    *out = 0;
    return false;
  }
  *out = l;
  return true;
}

/* Hex parse (memcached safe_strtoull_hex); a literal string pins the value. */
unsigned long hex_ff(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == 255)
{
  char buf[5] = {'0', 'x', 'f', 'F', 0};
  char *endptr;
  _assert(buf[0] == '0' && buf[1] == 'x' && buf[2] == 'f' && buf[3] == 'F' && buf[4] == 0);
  return strtoul(buf, &endptr, 16);
}

/* atoi on a small literal: the caller discharges the int-range precondition. */
int atoi_42(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == -42)
{
  char buf[5] = {' ', '-', '4', '2', 0};
  _assert(buf[0] == ' ' && buf[1] == '-' && buf[2] == '4' && buf[3] == '2' && buf[4] == 0);
  return atoi(buf);
}

/* Spec-completeness witnesses. */

/* __errno_location is the address of errno (glibc). */
int errno_location_is_errno(void)
  _ensures(return == 1)
{
  return __errno_location() == &errno;
}

/* strtol (C11 7.22.1.4p5, p7): leading space, a sign and the longest digit
   run; endptr is left after the last digit. */
long strtol_neg(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == -17)
{
  char buf[6] = {' ', '-', '1', '7', 'x', 0};
  _assert(buf[0] == ' ' && buf[1] == '-' && buf[2] == '1' && buf[3] == '7' && buf[4] == 'x' && buf[5] == 0);
  char *end;
  long v = strtol(buf, &end, 10);
  _assert(end == &buf[4]);
  return v;
}

/* strtoul (C11 7.22.1.4p5): after a minus sign the value is negated in the
   return type, so "-1" is ULONG_MAX. */
unsigned long strtoul_minus_one(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == 18446744073709551615UL)
{
  char buf[3] = {'-', '1', 0};
  _assert(buf[0] == '-' && buf[1] == '1' && buf[2] == 0);
  char *end;
  return strtoul(buf, &end, 10);
}

/* strtol (C11 7.22.1.4p7): no digits, no conversion; endptr is nptr and the
   value 0 (C11 7.22.1.4p8). errno is not promised: POSIX allows EINVAL. */
long strtol_empty(void)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == 0)
{
  char buf[3] = {'+', 'z', 0};
  _assert(buf[0] == '+' && buf[1] == 'z' && buf[2] == 0);
  char *end;
  long v = strtol(buf, &end, 10);
  _assert(end == &buf[0]);
  return v;
}
