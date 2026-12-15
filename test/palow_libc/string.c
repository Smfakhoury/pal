#include <stdint.h>
#include <string.h>

/* A client of the trusted strlen contract: reads the terminator in bounds. */
char last_or_nul(_array const char *s)
  _requires(_exists(size_t i, i < s._length && s[i] == 0))
{
  size_t n = strlen(s);
  return s[n];
}

/* memchr: length of the first line of buf[0..n) (memcached's '\n' scan). */
size_t line_len(_array const char *buf, size_t n)
  _requires(n <= buf._length && n <= PTRDIFF_MAX)
  _ensures(return <= n)
  _ensures(_forall(size_t k, k < return ==> buf[k] != '\n'))
  _ensures(return < n ==> buf[return] == '\n')
{
  const char *nl = memchr(buf, '\n', n);
  return nl ? (size_t)(nl - buf) : n;
}

/* memcmp: memcached's key match `nkey == it->nkey && memcmp(key, ITEM_key(it), nkey) == 0`. */
int key_matches(_array const char *key, size_t nkey, _array const char *ikey, size_t inkey)
  _requires(nkey <= key._length && inkey <= ikey._length)
  _ensures((return != 0) == (nkey == inkey && _forall(size_t k, k < nkey ==> key[k] == ikey[k])))
{
  return nkey == inkey && memcmp(key, ikey, nkey) == 0;
}

/* memcmp: only the sign is used (a sort comparator). */
int byte_less(_array const unsigned char *a, _array const unsigned char *b, size_t n)
  _requires(n <= a._length && n <= b._length)
  _ensures(return != 0 ==> _exists(size_t i, i < n && a[i] < b[i]))
{
  return memcmp(a, b, n) < 0;
}

/* strnlen: bounded field length (e.g. a fixed-width name field that may or may
   not be NUL-terminated); the result is a valid prefix and, when short, ends at
   the terminator. */
_requires(cap <= name._length)
_ensures(return <= cap)
_ensures(return < cap ==> name[return] == 0)
_ensures(_forall(size_t k, k < return ==> name[k] != 0))
size_t field_len(_array const char *name, size_t cap)
{
  return strnlen(name, cap);
}

/* strnlen on a NUL-terminated string with a larger limit: equals strlen. */
_requires(_exists(size_t i, i < s._length && s[i] == 0))
_requires(limit >= s._length)
_ensures(return < s._length && s[return] == 0)
size_t str_len_upto(_array const char *s, size_t limit)
{
  return strnlen(s, limit);
}

/* strcmp: string equality test (e.g. matching a command or option name). */
_requires(_exists(size_t i, i < a._length && a[i] == 0))
_requires(_exists(size_t i, i < b._length && b[i] == 0))
_ensures((return != 0) == _exists(size_t i, i < a._length && i < b._length
  && a[i] == 0 && b[i] == 0 && _forall(size_t k, k < i ==> a[k] == b[k])))
int str_eq(_array const char *a, _array const char *b)
{
  return strcmp(a, b) == 0;
}

/* strcmp: ordering (e.g. a sort comparator); only the sign is used. */
_requires(_exists(size_t i, i < a._length && a[i] == 0))
_requires(_exists(size_t i, i < b._length && b[i] == 0))
_ensures(return != 0 ==> _exists(size_t i, i < a._length && i < b._length
  && (unsigned char)a[i] < (unsigned char)b[i]))
int str_less(_array const char *a, _array const char *b)
{
  return strcmp(a, b) < 0;
}

/* strncmp: memcached proxy_inspector key match, `klen == c->len &&
   strncmp(key, str, c->len) == 0`, with key a buffer of klen characters and
   str a NUL-terminated configured string. Keys are tokens without NULs, so
   equal means: the first len characters agree and str has no NUL among them. */
_requires(len <= key._length)
_requires(_forall(size_t k, k < len ==> key[k] != 0))
_requires(_exists(size_t i, i < str._length && str[i] == 0))
_ensures(return != 0 ==> _forall(size_t k, k < len ==> key[k] == str[k] && str[k] != 0))
int key_is(_array const char *key, _array const char *str, size_t len)
{
  return strncmp(key, str, len) == 0;
}

/* strncmp: memcached-arithmetic form, n inside both objects; a non-zero result
   locates a difference below n. */
_requires(n <= a._length && n <= b._length)
_requires(a._length > 0 && b._length > 0)
_ensures(return == 0 ==> _exists(size_t i, i < n && a[i] != b[i]))
int prefix_same(_array const char *a, _array const char *b, size_t n)
{
  return strncmp(a, b, n) == 0;
}

/* strchr: split "key=value" at the first '='; returns the key length, or -1
   when there is no '=' (memcached-style option parsing). */
_requires(_exists(size_t i, i < opt._length && opt[i] == 0))
_requires(opt._length <= PTRDIFF_MAX)
_ensures(return >= 0 ==> return < opt._length && opt[return] == '='
  && _forall(size_t k, k < return ==> opt[k] != 0 && opt[k] != '='))
_ensures(return < 0 ==> _exists(size_t i, i < opt._length && opt[i] == 0
  && _forall(size_t k, k < i ==> opt[k] != '=')))
long key_len(_array const char *opt)
{
  const char *eq = strchr(opt, '=');
  if (eq == 0)
    return -1;
  return eq - opt;
}

/* strchr with c == 0 finds the terminator (7.24.5.2p2). */
_requires(_exists(size_t i, i < s._length && s[i] == 0))
_ensures(return != 0 && _exists(size_t i, i < s._length && s[i] == 0 && return == (char *)(s + i)))
char *str_end(_array const char *s)
{
  return strchr(s, 0);
}

/* strrchr: basename offset of a '/'-separated path: index after the last '/',
   or 0 when there is none. */
_requires(_exists(size_t i, i < path._length && path[i] == 0))
_requires(path._length <= PTRDIFF_MAX)
_ensures(return == 0 || (return <= path._length && path[return - 1] == '/'))
_ensures(_forall(size_t k, return <= k && k < path._length && _forall(size_t j, j < k ==> path[j] != 0) ==> path[k] != '/'))
size_t base_off(_array const char *path)
{
  const char *sl = strrchr(path, '/');
  if (sl == 0)
    return 0;
  return (size_t)(sl - path) + 1;
}

/* memset: NUL-pad the tail of a fixed-width char field (strncpy-style),
   keeping the head. A nonzero fill cannot be used here: PAL itself translates
   memset calls with a nonzero or non-constant fill, or a sizeof-shaped size,
   and refuses other shapes. */
_requires(used <= cap && cap == buf._length)
_preserves_value(buf._length)
_ensures(_forall(size_t k, k < used ==> buf[k] == _old(buf[k])))
_ensures(_forall(size_t k, used <= k && k < cap ==> buf[k] == 0))
void nul_pad(_array char *buf, size_t used, size_t cap)
{
  memset(buf + used, 0, cap - used);
}

/* memset: clear a counter table, then read a cleared byte back. */
_requires(n <= t._length && n > 0)
_ensures(_forall(size_t k, k < n ==> t[k] == 0))
void clear_table(_array unsigned char *t, size_t n)
{
  memset(t, 0, n);
}

/* memcpy: copy a key of nkey characters into an item buffer (memcached
   ITEM_key), keeping what follows it. */
_requires(nkey <= dst._length && nkey <= key._length)
_preserves_value(dst._length)
_ensures(_forall(size_t k, k < nkey ==> dst[k] == key[k]))
_ensures(_forall(size_t k, nkey <= k && k < dst._length ==> dst[k] == _old(dst[k])))
void store_key(_array char *dst, _array const char *key, size_t nkey)
{
  memcpy(dst, key, nkey);
}

/* memmove between distinct objects (the only aliasing PAL can express with two
   `_array` arguments): copy a value into a staging buffer. */
_requires(n <= dst._length && n <= src._length)
_preserves_value(dst._length)
_ensures(_forall(size_t k, k < n ==> dst[k] == src[k]))
void stage(_array unsigned char *dst, _array const unsigned char *src, size_t n)
{
  memmove(dst, src, n);
}

/* Spec-completeness witnesses: each derives one clause of the standard from
   the contract on a concrete string. */

/* strlen (C11 7.24.6.3p3): the characters before the terminator, here 2. */
size_t strlen_ab(void)
  _ensures(return == 2)
{
  char s[4] = {'a', 'b', 0, 'c'};
  _assert(s[0] == 'a' && s[1] == 'b' && s[2] == 0);
  return strlen(s);
}

/* memset / memcpy / memmove (C11 7.24.6.1p3, 7.24.2.1p3, 7.24.2.2p3) return
   their first argument. */
int mem_returns(_array unsigned char *d, _array const unsigned char *s, size_t n)
  _requires(n <= d._length && n <= s._length)
  _ensures(return == 1)
{
  void *a = memset(d, 0, n);
  void *b = memcpy(d, s, n);
  void *c = memmove(d, s, n);
  return a == (void *)d && b == (void *)d && c == (void *)d;
}
