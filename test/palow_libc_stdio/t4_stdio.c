#include <errno.h>
#include <stdio.h>

/* Clients of the tier 4 stdio contracts. Format strings are parameters:
   PAL admits string literals with an `assume val`, which the gate rejects. */

/* Format an int into a caller buffer and use the result as a string length
   bound: the output is terminated within n. */
int fmt_int(_array char *buf, size_t n, _array const char *fmt, int v)
  _requires(n > 0 && n <= buf._length)
  _requires(_exists(size_t i, i < fmt._length && fmt[i] == 0))
  _ensures(_exists(size_t i, i < n && buf[i] == 0))
  _ensures(return >= -1)
{
  int r = snprintf(buf, n, fmt, v);
  if (r < 0) {
    buf[0] = 0;
    return -1;
  }
  size_t end = (size_t)r < n ? (size_t)r : n - 1;
  _assert(buf[end] == 0);
  return r;
}

/* Truncation detection, the usual idiom: fits iff r < n. */
int fits(_array char *buf, size_t n, _array const char *fmt, int a, int b)
  _requires(n > 0 && n <= buf._length)
  _requires(_exists(size_t i, i < fmt._length && fmt[i] == 0))
  _ensures(return == 1 ==> _exists(size_t i, i < n && buf[i] == 0))
  _ensures(return == 0 || return == 1)
{
  int r = snprintf(buf, n, fmt, a, b);
  return r >= 0 && (size_t)r < n;
}

/* snprintf with n == 0 only measures; buf is untouched. */
int measure(_array char *buf, _array const char *fmt, int v)
  _requires(_exists(size_t i, i < fmt._length && fmt[i] == 0))
  _ensures(_forall(size_t k, k < buf._length ==> buf[k] == _old(buf[k])))
{
  return snprintf(buf, 0, fmt, v);
}

/* Logging to an opaque stream: fprintf with arguments, fputs, fwrite. */
int log_line(_plain FILE *out, _array const char *fmt, _array const char *msg, int code)
  _requires(_exists(size_t i, i < fmt._length && fmt[i] == 0))
  _requires(_exists(size_t i, i < msg._length && msg[i] == 0))
  _ensures(return == 0 || return == -1)
{
  if (fprintf(out, fmt, code) < 0)
    return -1;
  if (fputs(msg, out) == EOF)
    return -1;
  return 0;
}

int write_record(_plain FILE *out, _array const unsigned char *rec, size_t n)
  _requires(n <= rec._length)
  _ensures(return == 0 || return == -1)
{
  size_t w = fwrite(rec, 1, n, out);
  return w == n ? 0 : -1;
}

/* fopen / fgets / fileno / fclose: read the first line of a file. */
int first_line(_array const char *path, _array const char *mode, _array char *line, int n)
  _requires(_exists(size_t i, i < path._length && path[i] == 0))
  _requires(_exists(size_t i, i < mode._length && mode[i] == 0))
  _requires(n > 0 && n <= line._length)
  _ensures(return == 1 ==> _exists(size_t i, i < n && line[i] == 0))
  _ensures(return >= -1 && return <= 1)
{
  FILE *f = fopen(path, mode);
  if (f == NULL)
    return -1;
  if (fileno(f) < 0) {
    fclose(f);
    return -1;
  }
  char *got = fgets(line, n, f);
  int rc = got != NULL;
  if (fclose(f) != 0)
    return -1;
  return rc;
}

void report(_array const char *what)
  _requires(_exists(size_t i, i < what._length && what[i] == 0))
{
  perror(what);
}

/* fputs EOF and fclose EOF come with errno set (POSIX). */
int puts_status(_array const char *s, _plain FILE *out)
  _requires(_exists(size_t i, i < s._length && s[i] == 0))
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == 0 || return != 0 && return == errno)
{
  if (fputs(s, out) == EOF)
    return errno;
  return 0;
}
