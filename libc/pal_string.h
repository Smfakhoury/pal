/* <string.h> (C11 7.24, POSIX). Characters are compared as unsigned char
   (C11 7.24.1p3). Strings are `_array const char *` whose object contains a
   NUL. Only the sign of a comparison result is specified. */

/* ---- Bytes vocabulary for the PAL_LIBC_BYTES mem* contracts ----
   Those state ownership as raw bytes (`mem_pts_to`) rather than as an array
   of unsigned char: needed when the object holds pointers (bytes with
   provenance) or is not a char array. */
_type(libc_bytes, Pulse.Lib.C.Palow.Bytes.bytes)
_type(libc_perm, perm)
_type(libc_ptr, Pulse.Lib.C.Palow.Ptr.ptr)
_include_pulse(LibcMem,
  open Pulse
  open Pulse.Lib.C.Palow
  open Pulse.Lib.C.Palow.Ptr
  open Pulse.Lib.C.Palow.Bytes
  module SZ = FStar.SizeT
  module Seq = FStar.Seq

  (* The same initialised bytes. *)
  let same_init_bytes (b1 b2: bytes) : prop =
    len b1 == len b2
    /\ (forall (i: nat). i < len b1 ==> Some? (get b1 i).value /\ (get b1 i).value == (get b2 i).value)

  (* Same initialised bytes means equal values, the form of the memcmp contract. *)
  let same_init_strip (b1 b2: bytes)
    : Lemma (requires same_init_bytes b1 b2)
            (ensures initialized b1 /\ initialized b2 /\ strip_prov b1 == strip_prov b2)
    = Seq.lemma_eq_intro (strip_prov b1) (strip_prov b2)

  (* A zero fill is the zeroed bytes of calloc and Machine.memset_zero. *)
  let filled_zero (n: nat) : Lemma (filled n 0uy == zeroed n) = ()

  (* memcpy source in two pieces: bytes left at a and right at a + cut, held
     at possibly different fractions. *)
  let source (a: ptr) (cut: SZ.t) (p q: perm) (left right: bytes) : slprop =
    mem_pts_to a p left ** mem_pts_to (a +! cut) q right ** pure (len left == SZ.v cut)

  (* Whole-object source: all n bytes on the left, nothing on the right. *)
  ghost fn prepare_full (a: ptr) (n: SZ.t) (#p: perm) (#b: bytes)
    requires mem_pts_to a p b ** pure (len b == SZ.v n)
    ensures source a n p p b Seq.empty ** pure (append b Seq.empty == b)
  {
    mem_split a n;
    Seq.lemma_eq_intro (slice b 0 (len b)) b;
    Seq.lemma_eq_intro (slice b (len b) (len b)) Seq.empty;
    Seq.append_empty_r b;
    fold (source a n p p b Seq.empty);
  }

  ghost fn restore_full (a: ptr) (n: SZ.t) (#p: perm) (#b: bytes)
    requires source a n p p b Seq.empty
    ensures mem_pts_to a p b
  {
    unfold (source a n p p b Seq.empty);
    Seq.append_empty_r b;
    mem_join a n;
  }

  (* memmove inside one object of bytes b at base: n bytes from offset soff
     to offset doff (the ranges may overlap). *)
  let move_ok (base dest src: ptr) (doff soff n: SZ.t) (b: bytes) : prop =
    SZ.v doff + SZ.v n <= len b /\ SZ.v soff + SZ.v n <= len b
    /\ dest == base +! doff /\ src == base +! soff

  (* The object after the move: the n bytes at doff replaced by the old n
     bytes at soff, everything else unchanged. *)
  let moved (b: bytes) (doff soff n: nat) : bytes =
    if doff + n <= len b && soff + n <= len b
    then append (slice b 0 doff) (append (slice b soff (soff + n)) (slice b (doff + n) (len b)))
    else b
)

/* C11 7.24.6.3: s is a string; the result is the index of its first NUL. */
_requires(_exists(size_t i, i < s._length && s[i] == 0))
_ensures(return < s._length && s[return] == 0)
_ensures(_forall(size_t k, k < return ==> s[k] != 0))
extern size_t strlen(_array const char *s);

/* POSIX strnlen: the smaller of strlen(s) and n; never examines more than n
   characters, so s has n characters in its object or contains a NUL. */
_requires(n <= s._length || _exists(size_t i, i < s._length && s[i] == 0))
_ensures(return <= n && return <= s._length)
_ensures(_forall(size_t k, k < return ==> s[k] != 0))
_ensures(return < n ==> return < s._length && s[return] == 0)
extern size_t strnlen(_array const char *s, size_t n);

/* C11 7.24.4.2: zero exactly when the strings are equal (same characters
   through the NUL); otherwise the sign of the first differing pair. */
_requires(_exists(size_t i, i < s1._length && s1[i] == 0))
_requires(_exists(size_t i, i < s2._length && s2[i] == 0))
_ensures((return == 0) == _exists(size_t i, i < s1._length && i < s2._length
  && s1[i] == 0 && s2[i] == 0 && _forall(size_t k, k < i ==> s1[k] == s2[k])))
_ensures(return != 0 ==> _exists(size_t i, i < s1._length && i < s2._length
  && _forall(size_t k, k < i ==> s1[k] == s2[k] && s1[k] != 0)
  && s1[i] != s2[i]
  && ((unsigned char)s1[i] < (unsigned char)s2[i] ==> return < 0)
  && ((unsigned char)s1[i] > (unsigned char)s2[i] ==> return > 0)))
extern int strcmp(_array const char *s1, _array const char *s2);

/* C11 7.24.4.4: compares at most n characters, stopping at a NUL. Zero
   exactly when the prefixes are equal: equal non-NUL characters up to index
   i, where i == n or both strings end at i. */
_requires(n <= s1._length || _exists(size_t i, i < s1._length && s1[i] == 0))
_requires(n <= s2._length || _exists(size_t i, i < s2._length && s2[i] == 0))
_ensures((return == 0) == _exists(size_t i, i <= n && i <= s1._length && i <= s2._length
  && _forall(size_t k, k < i ==> s1[k] == s2[k] && s1[k] != 0)
  && (i == n || (i < s1._length && i < s2._length && s1[i] == 0 && s2[i] == 0))))
_ensures(return != 0 ==> _exists(size_t i, i < n && i < s1._length && i < s2._length
  && _forall(size_t k, k < i ==> s1[k] == s2[k] && s1[k] != 0)
  && s1[i] != s2[i]
  && ((unsigned char)s1[i] < (unsigned char)s2[i] ==> return < 0)
  && ((unsigned char)s1[i] > (unsigned char)s2[i] ==> return > 0)))
extern int strncmp(_array const char *s1, _array const char *s2, size_t n);

/* C11 7.24.5.2: the first occurrence of (char)c in s, the NUL included, or
   null if there is none (so c is not NUL). */
_requires(_exists(size_t i, i < s._length && s[i] == 0))
_ensures(return == 0 ==> (unsigned char)c != 0 && _exists(size_t i, i < s._length
  && s[i] == 0
  && _forall(size_t k, k < i ==> s[k] != 0 && (unsigned char)s[k] != (unsigned char)c)))
_ensures(return != 0 ==> _exists(size_t i, i < s._length
  && return == (char *)(s + i)
  && (unsigned char)s[i] == (unsigned char)c
  && _forall(size_t k, k < i ==> s[k] != 0 && (unsigned char)s[k] != (unsigned char)c)))
extern char *strchr(_array const char *s, int c);

/* C11 7.24.5.4: the last occurrence of (char)c in s (terminator at index l),
   the NUL included, or null if there is none. */
_requires(_exists(size_t i, i < s._length && s[i] == 0))
_ensures(return == 0 ==> (unsigned char)c != 0 && _exists(size_t l, l < s._length
  && s[l] == 0
  && _forall(size_t k, k < l ==> s[k] != 0 && (unsigned char)s[k] != (unsigned char)c)))
_ensures(return != 0 ==> _exists(size_t l, l < s._length && s[l] == 0
  && _forall(size_t k, k < l ==> s[k] != 0)
  && _exists(size_t i, i <= l && return == (char *)(s + i)
    && (unsigned char)s[i] == (unsigned char)c
    && _forall(size_t k, i < k && k <= l ==> (unsigned char)s[k] != (unsigned char)c))))
extern char *strrchr(_array const char *s, int c);

/* C11 7.24.5.1: the first occurrence of (unsigned char)c in the first n
   characters of s, or null. */
_requires(n <= s._length)
_ensures(return == 0 ==> _forall(size_t k, k < n
  ==> ((const unsigned char *)s)[k] != (unsigned char)c))
_ensures(return != 0 ==> _exists(size_t i, i < n
  && return == (void *)((const unsigned char *)s + i)
  && ((const unsigned char *)s)[i] == (unsigned char)c
  && _forall(size_t k, k < i ==> ((const unsigned char *)s)[k] != (unsigned char)c)))
extern void *memchr(_array const void *s, int c, size_t n);

/* memcmp, memset, memcpy, memmove come in two models, chosen per project:
   - default: the objects are arrays of initialised unsigned char;
   - -DPAL_LIBC_BYTES: the objects are raw bytes (`mem_pts_to`), so they may
     be any type, hold pointers (copied with their provenance) or be
     uninitialised. */
#ifndef PAL_LIBC_BYTES

/* C11 7.24.4.1: zero exactly when the first n characters are equal;
   otherwise the sign of the first differing pair. */
_requires(n <= s1._length && n <= s2._length)
_ensures((return == 0) == _forall(size_t k, k < n
  ==> ((const unsigned char *)s1)[k] == ((const unsigned char *)s2)[k]))
_ensures(return != 0 ==> _exists(size_t i, i < n
  && _forall(size_t k, k < i ==> ((const unsigned char *)s1)[k] == ((const unsigned char *)s2)[k])
  && ((const unsigned char *)s1)[i] != ((const unsigned char *)s2)[i]
  && (((const unsigned char *)s1)[i] < ((const unsigned char *)s2)[i] ==> return < 0)
  && (((const unsigned char *)s1)[i] > ((const unsigned char *)s2)[i] ==> return > 0)))
extern int memcmp(_array const void *s1, _array const void *s2, size_t n);

/* C11 7.24.6.1: the first n characters become (unsigned char)c, nothing else
   is written; returns s. */
_requires(n <= s._length)
_ensures(return == s)
_ensures(s._length == _old(s._length))
_ensures(_forall(size_t k, k < n ==> ((unsigned char *)s)[k] == (unsigned char)c))
_ensures(_forall(size_t k, n <= k && k < s._length
  ==> ((unsigned char *)s)[k] == _old(((unsigned char *)s)[k])))
extern void *memset(_array void *s, int c, size_t n);

/* C11 7.24.2.1: the first n characters of dest become those of src (no
   overlap: separate ownership), nothing else is written; returns dest. */
_requires(n <= dest._length && n <= src._length)
_ensures(return == dest)
_ensures(dest._length == _old(dest._length))
_ensures(_forall(size_t k, k < n
  ==> ((unsigned char *)dest)[k] == ((const unsigned char *)src)[k]))
_ensures(_forall(size_t k, n <= k && k < dest._length
  ==> ((unsigned char *)dest)[k] == _old(((unsigned char *)dest)[k])))
extern void *memcpy(_array void *restrict dest, _array const void *restrict src, size_t n);

/* C11 7.24.2.2 between two distinct arrays (two `_array` arguments cannot
   overlap; for the overlapping case use PAL_LIBC_BYTES). */
_requires(n <= dest._length && n <= src._length)
_ensures(return == dest)
_ensures(dest._length == _old(dest._length))
_ensures(_forall(size_t k, k < n
  ==> ((unsigned char *)dest)[k] == ((const unsigned char *)src)[k]))
_ensures(_forall(size_t k, n <= k && k < dest._length
  ==> ((unsigned char *)dest)[k] == _old(((unsigned char *)dest)[k])))
extern void *memmove(_array void *dest, _array const void *src, size_t n);

#else

/* C11 7.24.4.1 on n bytes at each of s1 and s2 (any fractions, possibly the
   same object). Determinate bytes compare by value (provenance is not part
   of the value, 6.2.6.1); with an indeterminate byte the result is
   unspecified, so nothing is promised. */
_ghost_arg(libc_bytes b1) _ghost_arg(libc_bytes b2)
_ghost_arg(libc_perm p1) _ghost_arg(libc_perm p2)
_preserves(_inline_pulse(mem_pts_to $(s1) $(p1) $(b1) ** mem_pts_to $(s2) $(p2) $(b2)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(b1) == FStar.SizeT.v $(n)
  /\ Pulse.Lib.C.Palow.Bytes.len $(b2) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.initialized $(b1) /\ Pulse.Lib.C.Palow.Bytes.initialized $(b2)
  ==> ((FStar.Int32.v $(return) == 0) <==>
       (Pulse.Lib.C.Palow.Bytes.strip_prov $(b1) == Pulse.Lib.C.Palow.Bytes.strip_prov $(b2))))))
extern int memcmp(_plain const void *s1, _plain const void *s2, size_t n);

/* C11 7.24.6.1 on n exclusively owned bytes in any state: afterwards n bytes
   of value (unsigned char)c without provenance (for c == 0 these are
   Bytes.zeroed, LibcMem.filled_zero); returns s. */
_ghost_arg(libc_bytes b)
_requires(_inline_pulse(mem_pts_to $(s) 1.0R $(b)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(b) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(mem_pts_to $(s) 1.0R
  (Pulse.Lib.C.Palow.Bytes.filled (FStar.SizeT.v $(n)) (FStar.Int.Cast.int32_to_uint8 $(c)))))
_ensures(return == s)
extern void *memset(_plain void *s, int c, size_t n);

/* C11 7.24.2.1, split source: the n source bytes are left (at src) followed
   by right (at src + cut), each at any fraction; dest holds n bytes in any
   state, exclusively. Afterwards dest holds append left right, with
   provenance (a copied pointer stays a pointer). For one whole source
   object use cut == n, right empty: LibcMem.prepare_full / restore_full. */
_ghost_arg(size_t cut)
_ghost_arg(libc_perm left_perm) _ghost_arg(libc_perm right_perm)
_ghost_arg(libc_bytes left) _ghost_arg(libc_bytes right) _ghost_arg(libc_bytes bd)
_requires(_inline_pulse(LibcMem.source $(src) $(cut) $(left_perm) $(right_perm) $(left) $(right)
  ** mem_pts_to $(dest) 1.0R $(bd)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(left) + Pulse.Lib.C.Palow.Bytes.len $(right) == FStar.SizeT.v $(n)
  /\ Pulse.Lib.C.Palow.Bytes.len $(bd) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(LibcMem.source $(src) $(cut) $(left_perm) $(right_perm) $(left) $(right)
  ** mem_pts_to $(dest) 1.0R (Pulse.Lib.C.Palow.Bytes.append $(left) $(right))))
_ensures(return == dest)
extern void *memcpy(_plain void *restrict dest, _plain const void *restrict src, size_t n);

/* C11 7.24.2.2, overlap allowed: dest and src are offsets doff and soff into
   one exclusively owned object of bytes b at base; afterwards it holds
   LibcMem.moved b doff soff n. */
_ghost_arg(libc_ptr base) _ghost_arg(size_t doff) _ghost_arg(size_t soff) _ghost_arg(libc_bytes b)
_requires(_inline_pulse(mem_pts_to $(base) 1.0R $(b)))
_requires(_inline_pulse(pure (LibcMem.move_ok $(base) $(dest) $(src) $(doff) $(soff) $(n) $(b))))
_ensures(_inline_pulse(mem_pts_to $(base) 1.0R
  (LibcMem.moved $(b) (FStar.SizeT.v $(doff)) (FStar.SizeT.v $(soff)) (FStar.SizeT.v $(n)))))
_ensures(return == dest)
extern void *memmove(_plain void *dest, _plain const void *src, size_t n);

#endif
