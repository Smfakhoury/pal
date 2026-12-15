#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Clients of PAL's malloc/calloc/free primitives (Pulse.Lib.C.Palow.Alloc).
   Every allocation is tested for NULL before use: the primitives may fail. */

struct point { int32_t x; int32_t y; };

/* Array allocation: malloc'd elements must be written before they are read. */
int32_t alloc_array_alloc(void)
  _ensures(return == 7)
{
  int32_t *a = (int32_t *) malloc(sizeof(int32_t) * 4);
  if (a == NULL)
    return 7;
  a[3] = 7;
  int32_t v = a[3];
  free(a);
  return v;
}

/* Array allocation of a caller-chosen count; the byte count must not wrap. */
uint32_t alloc_array_alloc_n(uint32_t n)
  _requires(n > 0 && n <= 1000000)
  _ensures(return <= 1)
{
  uint32_t *a = (uint32_t *) malloc(sizeof(uint32_t) * n);
  if (a == NULL)
    return 0;
  _assert(a._length == n);
  a[n - 1] = 1;
  uint32_t v = a[n - 1];
  free(a);
  return v;
}

/* calloc: elements read as zero without being written. */
int32_t alloc_calloc_zero(void)
  _ensures(return == 0)
{
  int32_t *a = (int32_t *) calloc(3, sizeof(int32_t));
  if (a == NULL)
    return 0;
  int32_t v = a[2];
  free(a);
  return v;
}

/* Struct allocation. */
int32_t alloc_struct_alloc(int32_t x)
  _ensures(return == x)
{
  struct point *p = (struct point *) malloc(sizeof(struct point));
  if (p == NULL)
    return x;
  p->x = x;
  p->y = 0;
  int32_t r = p->x;
  free(p);
  return r;
}

/* Struct allocation through calloc: every field reads as zero. */
int32_t alloc_struct_calloc(void)
  _ensures(return == 0)
{
  struct point *p = (struct point *) calloc(1, sizeof(struct point));
  if (!p)
    return 0;
  int32_t r = p->y;
  free(p);
  return r;
}


/* realloc (bytes view), the leak-free idiom: grow a buffer, and on failure
   keep using the old one (`q = realloc(p, n); if (!q) return p;`). On
   failure the old block comes back unchanged; on success it is gone and the
   new block holds its prefix. The case split is the two ghost steps of LibcAlloc. */
_ghost_arg(size_t ext)
_ghost_arg(libc_alloc_bytes st)
_requires(_inline_pulse(LibcAlloc.optional_block $(p) $(ext) $(st)))
_requires(n > 0)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_inline_pulse(LibcAlloc.grown_or_kept $(p) $(ext) $(st) $(return) $(n)))
void *alloc_realloc_grow(_plain void *p, size_t n)
{
  void *q = realloc(p, n);
  if (q == NULL) {
    _ghost_stmt(LibcAlloc.realloc_failed $(p) $(ext) $(st) $(q) $(n));
    _ghost_stmt(LibcAlloc.kept_old $(p) $(ext) $(st) $(n));
    return p;
  }
  _ghost_stmt(LibcAlloc.realloc_succeeded $(p) $(ext) $(st) $(q) $(n));
  _ghost_stmt(LibcAlloc.grew $(p) $(ext) $(st) $(q) $(n));
  return q;
}

/* reallocarray (bytes view): the same idiom for m elements of s bytes. In
   range, it is realloc(p, m * s); the overflow case is ruled out here by the
   bounds, and would otherwise be a third NULL outcome keeping p. */
_ghost_arg(size_t ext)
_ghost_arg(libc_alloc_bytes st)
_requires(_inline_pulse(LibcAlloc.optional_block $(p) $(ext) $(st)))
_requires(m > 0 && s > 0 && m <= 65536 && s <= 65536)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_inline_pulse(LibcAlloc.grown_or_kept $(p) $(ext) $(st) $(return) $(m * s)))
void *alloc_reallocarray_grow(_plain void *p, size_t m, size_t s)
{
  void *q = reallocarray(p, m, s);
  _ghost_stmt(LibcAlloc.reallocarray_in_range $(p) $(ext) $(st) $(q) $(m) $(s) $(m * s));
  if (q == NULL) {
    _ghost_stmt(LibcAlloc.realloc_failed $(p) $(ext) $(st) $(q) $(m * s));
    _ghost_stmt(LibcAlloc.kept_old $(p) $(ext) $(st) $(m * s));
    return p;
  }
  _ghost_stmt(LibcAlloc.realloc_succeeded $(p) $(ext) $(st) $(q) $(m * s));
  _ghost_stmt(LibcAlloc.grew $(p) $(ext) $(st) $(q) $(m * s));
  return q;
}

/* aligned_alloc for an over-aligned (64-byte) buffer: NULL or 256 fresh bytes
   at a multiple of 64, which malloc alone does not promise. */
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_inline_pulse(LibcAlloc.aligned_block $(return) 64sz 256sz))
void *alloc_aligned64(void)
{
  _ghost_stmt(LibcAlloc.pow2_lit 64);
  return aligned_alloc(64, 256);
}
