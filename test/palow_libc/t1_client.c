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

/* Bytes-model contracts: PL_LIBC_BYTES selects them for the glibc names
   project-wide, so here they are exercised on stand-in declarations carrying
   the same macros (the contract, not the name, is what is being used). */
PL_MEMCMP_BYTES_CONTRACT(s1, s2, n)
extern int bytes_memcmp(_plain const void *s1, _plain const void *s2, size_t n);

/* memcmp (bytes): memcached-theirs cache.c compares two owned byte ranges and
   relies on "same initialised bytes ==> 0" (Helpers_Libc.same_init_bytes). */
_ghost_arg(pl_bytes ba)
_ghost_arg(pl_bytes bb)
_preserves(_inline_pulse(mem_pts_to $(a) 1.0R $(ba) ** mem_pts_to $(b) 0.5R $(bb)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(ba) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bb) == FStar.SizeT.v $(n))))
_requires(_inline_pulse(pure (Pl_t1_bytes.same_init_bytes $(ba) $(bb))))
_ensures(return == 0)
int same_bytes_cmp(_plain const void *a, _plain const void *b, size_t n)
{
  _ghost_stmt(Pl_t1_bytes.same_init_strip $(ba) $(bb));
  return bytes_memcmp(a, b, n);
}

/* memcmp (bytes): memcached-arithmetic's equality use, both sides initialised. */
_ghost_arg(pl_bytes ba)
_ghost_arg(pl_bytes bb)
_preserves(_inline_pulse(mem_pts_to $(a) 1.0R $(ba) ** mem_pts_to $(b) 1.0R $(bb)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(ba) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bb) == FStar.SizeT.v $(n))))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.initialized $(ba) /\ Pulse.Lib.C.Palow.Bytes.initialized $(bb))))
_ensures(_inline_pulse(pure (~(FStar.Int32.v $(return) == 0) <==> (Pulse.Lib.C.Palow.Bytes.strip_prov $(ba) == Pulse.Lib.C.Palow.Bytes.strip_prov $(bb)))))
int bytes_equal(_plain const void *a, _plain const void *b, size_t n)
{
  return bytes_memcmp(a, b, n) == 0;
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
   and refuses other shapes (docs/t1.md, memset). */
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

/* Bytes model: stand-in declaration with the bytes macro (see bytes_memcmp). */
PL_MEMSET_BYTES_CONTRACT(s, c, n)
extern void *bytes_memset(_plain void *s, int c, size_t n);

/* memset (bytes): memcached-theirs slabs.c zeroes a fresh slab page of len
   uninitialised bytes, memset(ptr, 0, (size_t)len); the zero-only variant's
   postcondition `zeroed n` follows with Pl_t1_bytes.filled_zero. */
_ghost_arg(pl_bytes b)
_requires(_inline_pulse(mem_pts_to $(page) 1.0R $(b)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(b) == FStar.SizeT.v $(len))))
_ensures(_inline_pulse(mem_pts_to $(page) 1.0R (Pulse.Lib.C.Palow.Bytes.zeroed (FStar.SizeT.v $(len)))))
void zero_page(_plain void *page, size_t len)
{
  bytes_memset(page, 0, len);
  _ghost_stmt(Pl_t1_bytes.filled_zero (FStar.SizeT.v $(len)));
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

/* Bytes model: stand-in declaration with the bytes macro. */
PL_MEMCPY_BYTES_CONTRACT(dest, src, n)
extern void *bytes_memcpy(_plain void *restrict dest, _plain const void *restrict src, size_t n);

/* memcpy (bytes), memcached-theirs whole-object form: n bytes at src (any
   fraction, any contents, e.g. an item header with pointers) copied over n
   owned bytes at dst. */
_ghost_arg(pl_bytes bs)
_ghost_arg(pl_bytes bd)
_ghost_arg(pl_perm p)
_requires(_inline_pulse(mem_pts_to $(src) $(p) $(bs) ** mem_pts_to $(dst) 1.0R $(bd)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(bs) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bd) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(mem_pts_to $(src) $(p) $(bs) ** mem_pts_to $(dst) 1.0R $(bs)))
void copy_whole(_plain void *dst, _plain const void *src, size_t n)
{
  _ghost_stmt(Pl_t1_bytes.prepare_full $(src) $(n));
  bytes_memcpy(dst, src, n);
  _ghost_stmt(Pl_t1_bytes.restore_full $(src) $(n));
}

/* memcpy (bytes), memcached-arithmetic split-source form: the value bytes of
   an item come from two separately held pieces. */
_ghost_arg(size_t cut)
_ghost_arg(pl_perm lp)
_ghost_arg(pl_perm rp)
_ghost_arg(pl_bytes l)
_ghost_arg(pl_bytes r)
_ghost_arg(pl_bytes bd)
_requires(_inline_pulse(Pl_t1_bytes.source $(src) $(cut) $(lp) $(rp) $(l) $(r) ** mem_pts_to $(dst) 1.0R $(bd)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(l) + Pulse.Lib.C.Palow.Bytes.len $(r) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bd) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(Pl_t1_bytes.source $(src) $(cut) $(lp) $(rp) $(l) $(r) ** mem_pts_to $(dst) 1.0R (Pulse.Lib.C.Palow.Bytes.append $(l) $(r))))
_ensures(return == dst)
void *copy_split(_plain void *dst, _plain const void *src, size_t n)
{
  return bytes_memcpy(dst, src, n);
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

/* Bytes model: stand-in declaration with the bytes macro. */
PL_MEMMOVE_BYTES_CONTRACT(dest, src, n)
extern void *bytes_memmove(_plain void *dest, _plain const void *src, size_t n);

/* memmove (bytes, overlapping): memcached conn_shrink/try_read_network buffer
   compaction, memmove(c->rbuf, c->rcurr, c->rbytes) with rcurr = rbuf + off. */
_ghost_arg(pl_bytes b)
_requires(_inline_pulse(mem_pts_to $(rbuf) 1.0R $(b)))
_requires(_inline_pulse(pure (Pl_t1_bytes.move_ok $(rbuf) $(rbuf) $(rcurr) 0sz $(off) $(rbytes) $(b))))
_ensures(_inline_pulse(mem_pts_to $(rbuf) 1.0R
  (Pl_t1_bytes.moved $(b) 0 (FStar.SizeT.v $(off)) (FStar.SizeT.v $(rbytes)))))
void compact(_plain void *rbuf, _plain const void *rcurr, size_t off, size_t rbytes)
{
  _ghost_stmt($witness (hide ($(rbuf), 0sz, $(off), reveal $(b))));
  bytes_memmove(rbuf, rcurr, rbytes);
}
