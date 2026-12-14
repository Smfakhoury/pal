/* Tier 1: byte and string core. */

/* Bytes-model (Palow layer 0) vocabulary for the mem* variants that state
   ownership as raw bytes (`mem_pts_to`) rather than as an `unsigned char`
   array: needed when the object holds pointers (bytes with provenance) or is
   not a char array. See docs/t1.md "Bytes-model variants". */
_type(pl_bytes, Pulse.Lib.C.Palow.Bytes.bytes)
_type(pl_perm, perm)
_type(pl_ptr, Pulse.Lib.C.Palow.Ptr.ptr)
_include_pulse(Pl_t1_bytes,
  open Pulse
  open Pulse.Lib.C.Palow
  open Pulse.Lib.C.Palow.Ptr
  open Pulse.Lib.C.Palow.Bytes
  module SZ = FStar.SizeT
  module Seq = FStar.Seq

  (* memcached-theirs Helpers_Libc.same_init_bytes: the same initialised bytes. *)
  let same_init_bytes (b1 b2: bytes) : prop =
    len b1 == len b2
    /\ (forall (i: nat). i < len b1 ==> Some? (get b1 i).value /\ (get b1 i).value == (get b2 i).value)

  (* Ghost lemma: same initialised bytes means equal values, the form of the memcmp bytes contract. *)
  let same_init_strip (b1 b2: bytes)
    : Lemma (requires same_init_bytes b1 b2)
            (ensures initialized b1 /\ initialized b2 /\ strip_prov b1 == strip_prov b2)
    = Seq.lemma_eq_intro (strip_prov b1) (strip_prov b2)

  (* Bytes-model memset, proved from the machine fill (Machine.memset_fill). *)
  fn pl_memset_bytes (s: ptr) (c: FStar.Int32.t) (n: SZ.t) (#b: erased bytes)
    requires mem_pts_to s 1.0R b ** pure (len b == SZ.v n)
    returns r: ptr
    ensures mem_pts_to s 1.0R (filled (SZ.v n) (FStar.Int.Cast.int32_to_uint8 c)) ** pure (r == s)
  {
    Pulse.Lib.C.Palow.Machine.memset_fill s n (FStar.Int.Cast.int32_to_uint8 c);
    s
  }

  (* A zero fill is the zeroed bytes of calloc and Machine.memset_zero. *)
  let filled_zero (n: nat) : Lemma (filled n 0uy == zeroed n) = ()

  (* memcpy source in two pieces (memcached-arithmetic Pal_Memcpy.source): bytes
     left at a and right at a + cut, held at possibly different fractions. *)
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

  (* Bytes-model memcpy (split-source form), proved from two machine copies
     (Machine.memcpy). The cut is a runtime argument here only because the
     machine copy needs its length; memcpy itself does not take it. *)
  fn pl_memcpy_bytes (dst: ptr) (src: ptr) (n: SZ.t) (cut: SZ.t)
                     (#lp #rp: perm) (#left #right #bd: erased bytes)
    requires source src cut lp rp left right ** mem_pts_to dst 1.0R bd
    requires pure (len left + len right == SZ.v n /\ len bd == SZ.v n)
    returns r: ptr
    ensures source src cut lp rp left right ** mem_pts_to dst 1.0R (append left right)
    ensures pure (r == dst)
  {
    unfold (source src cut lp rp left right);
    mem_split dst cut;
    Pulse.Lib.C.Palow.Machine.memcpy dst src cut;
    Pulse.Lib.C.Palow.Machine.memcpy (dst +! cut) (src +! cut) (SZ.sub n cut);
    mem_join dst cut;
    fold (source src cut lp rp left right);
    dst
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

/* Selection of the trusted mem* declarations (models/t1.h): the
   `unsigned char` array view by default, the bytes model with -DPL_LIBC_BYTES.
   PL_MEM_VIEW is the pointer-parameter annotation of the selected view. */
#ifdef PL_LIBC_BYTES
#define PL_MEM_VIEW _plain
#else
#define PL_MEM_VIEW _array
#endif
/* C11 7.24.6.3: s is a string; result is the index of its first NUL. */
#define PL_STRLEN_CONTRACT(s) \
  _requires(_exists(size_t i, i < s._length && s[i] == 0)) \
  _ensures(return < s._length && s[return] == 0) \
  _ensures(_forall(size_t k, k < return ==> s[k] != 0))


/* C11 7.24.5.1 (POSIX memchr): the first occurrence of (unsigned char)c in the
   initial n characters of s, each read as unsigned char, or a null pointer. */
#define PL_MEMCHR_CONTRACT(s, c, n) \
  /* 7.24.5.1p2 / 7.24.1p1: the n characters read lie inside the object. */ \
  _requires(n <= s._length) \
  /* 7.24.5.1p3: null if c does not occur in the first n characters. */ \
  _ensures(return == 0 ==> _forall(size_t k, k < n \
    ==> ((const unsigned char *)s)[k] != (unsigned char)c)) \
  /* 7.24.5.1p3: otherwise a pointer to the first occurrence. */ \
  _ensures(return != 0 ==> _exists(size_t i, i < n \
    && return == (void *)((const unsigned char *)s + i) \
    && ((const unsigned char *)s)[i] == (unsigned char)c \
    && _forall(size_t k, k < i ==> ((const unsigned char *)s)[k] != (unsigned char)c)))

/* C11 7.24.4.1 (POSIX memcmp): compares the first n characters of s1 and s2,
   each read as unsigned char (7.24.4p1); only the sign of the result is
   specified (glibc returns a byte difference, other libcs return +-1). */
#define PL_MEMCMP_CONTRACT(s1, s2, n) \
  /* 7.24.4.1p2 / 7.24.1p1: the n characters compared lie inside both objects. */ \
  _requires(n <= s1._length && n <= s2._length) \
  /* 7.24.4.1p3: zero exactly when the first n characters are equal. */ \
  _ensures((return == 0) == _forall(size_t k, k < n \
    ==> ((const unsigned char *)s1)[k] == ((const unsigned char *)s2)[k])) \
  /* 7.24.4.1p3 with 7.24.4p1: otherwise its sign is that of the first differing pair. */ \
  _ensures(return != 0 ==> _exists(size_t i, i < n \
    && _forall(size_t k, k < i ==> ((const unsigned char *)s1)[k] == ((const unsigned char *)s2)[k]) \
    && ((const unsigned char *)s1)[i] != ((const unsigned char *)s2)[i] \
    && (((const unsigned char *)s1)[i] < ((const unsigned char *)s2)[i] ==> return < 0) \
    && (((const unsigned char *)s1)[i] > ((const unsigned char *)s2)[i] ==> return > 0)))

/* Bytes model of memcmp (C11 7.24.4.1): reads n bytes at each of s1 and s2 (any
   fractions, possibly the same object). Determinate bytes compare by value
   (provenance is not part of the value, 6.2.6.1); with an indeterminate byte the
   result is unspecified, so nothing is promised then. */
#define PL_MEMCMP_BYTES_CONTRACT(s1, s2, n) \
  _ghost_arg(pl_bytes b1) _ghost_arg(pl_bytes b2) \
  _ghost_arg(pl_perm p1) _ghost_arg(pl_perm p2) \
  /* 7.24.4.1p2: n bytes of each object are read, and nothing is written. */ \
  _preserves(_inline_pulse(mem_pts_to $(s1) $(p1) $(b1) ** mem_pts_to $(s2) $(p2) $(b2))) \
  _requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(b1) == FStar.SizeT.v $(n) \
    /\ Pulse.Lib.C.Palow.Bytes.len $(b2) == FStar.SizeT.v $(n)))) \
  /* 7.24.4.1p3 on determinate bytes: zero exactly when the values are equal. */ \
  _ensures(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.initialized $(b1) /\ Pulse.Lib.C.Palow.Bytes.initialized $(b2) \
    ==> ((FStar.Int32.v $(return) == 0) <==> \
         (Pulse.Lib.C.Palow.Bytes.strip_prov $(b1) == Pulse.Lib.C.Palow.Bytes.strip_prov $(b2))))))
#ifdef PL_LIBC_BYTES
#define PL_MEMCMP_SELECTED_CONTRACT(s1, s2, n) PL_MEMCMP_BYTES_CONTRACT(s1, s2, n)
#else
#define PL_MEMCMP_SELECTED_CONTRACT(s1, s2, n) PL_MEMCMP_CONTRACT(s1, s2, n)
#endif

/* POSIX strnlen (not in C11; C23 7.26.6.4 in spirit): the number of characters
   before the first NUL in s, or n if none of the first n characters is NUL. */
#define PL_STRNLEN_CONTRACT(s, n) \
  /* POSIX strnlen: "shall never examine more than maxlen bytes"; it stops at the
     first NUL, so the n characters are inside the object or a NUL is. */ \
  _requires(n <= s._length || _exists(size_t i, i < s._length && s[i] == 0)) \
  /* POSIX strnlen RETURN VALUE: the smaller of strlen(s) and maxlen. */ \
  _ensures(return <= n && return <= s._length) \
  _ensures(_forall(size_t k, k < return ==> s[k] != 0)) \
  _ensures(return < n ==> return < s._length && s[return] == 0)

/* C11 7.24.4.2 (POSIX strcmp): compares the strings s1 and s2 character by
   character, each read as unsigned char (7.24.4p1); only the sign is specified. */
#define PL_STRCMP_CONTRACT(s1, s2) \
  /* 7.1.1p1 / 7.24.1p1: both arguments are strings, terminated inside their objects. */ \
  _requires(_exists(size_t i, i < s1._length && s1[i] == 0)) \
  _requires(_exists(size_t i, i < s2._length && s2[i] == 0)) \
  /* 7.24.4.2p3: zero exactly when the strings are equal (same characters through the NUL). */ \
  _ensures((return == 0) == _exists(size_t i, i < s1._length && i < s2._length \
    && s1[i] == 0 && s2[i] == 0 && _forall(size_t k, k < i ==> s1[k] == s2[k]))) \
  /* 7.24.4.2p3 with 7.24.4p1: otherwise the sign of the first differing pair, as
     unsigned char, before either terminator. */ \
  _ensures(return != 0 ==> _exists(size_t i, i < s1._length && i < s2._length \
    && _forall(size_t k, k < i ==> s1[k] == s2[k] && s1[k] != 0) \
    && s1[i] != s2[i] \
    && ((unsigned char)s1[i] < (unsigned char)s2[i] ==> return < 0) \
    && ((unsigned char)s1[i] > (unsigned char)s2[i] ==> return > 0)))

/* C11 7.24.4.4 (POSIX strncmp): compares at most n characters (characters after
   a NUL are not compared), each read as unsigned char; only the sign is specified. */
#define PL_STRNCMP_CONTRACT(s1, s2, n) \
  /* 7.24.4.4p2: each argument is read up to the smaller of n and its terminator,
     so it has n characters in the object or is a string within it. */ \
  _requires(n <= s1._length || _exists(size_t i, i < s1._length && s1[i] == 0)) \
  _requires(n <= s2._length || _exists(size_t i, i < s2._length && s2[i] == 0)) \
  /* 7.24.4.4p3: zero exactly when the (at most n character) prefixes are equal:
     equal non-NUL characters up to index i, where i == n or both end at i. */ \
  _ensures((return == 0) == _exists(size_t i, i <= n && i <= s1._length && i <= s2._length \
    && _forall(size_t k, k < i ==> s1[k] == s2[k] && s1[k] != 0) \
    && (i == n || (i < s1._length && i < s2._length && s1[i] == 0 && s2[i] == 0)))) \
  /* 7.24.4.4p3 with 7.24.4p1: otherwise the sign of the first differing pair
     (as unsigned char), at an index below n and before either terminator. */ \
  _ensures(return != 0 ==> _exists(size_t i, i < n && i < s1._length && i < s2._length \
    && _forall(size_t k, k < i ==> s1[k] == s2[k] && s1[k] != 0) \
    && s1[i] != s2[i] \
    && ((unsigned char)s1[i] < (unsigned char)s2[i] ==> return < 0) \
    && ((unsigned char)s1[i] > (unsigned char)s2[i] ==> return > 0)))

/* C11 7.24.5.2 (POSIX strchr): the first occurrence of c, converted to char, in
   the string s; the terminating NUL is part of the string. Characters are
   compared as unsigned char, which is equivalent for the conversion to char. */
#define PL_STRCHR_CONTRACT(s, c) \
  /* 7.24.5.2p2 / 7.24.1p1: s is a string within its object. */ \
  _requires(_exists(size_t i, i < s._length && s[i] == 0)) \
  /* 7.24.5.2p3: null if c does not occur in the string (so c is not NUL). */ \
  _ensures(return == 0 ==> (unsigned char)c != 0 && _exists(size_t i, i < s._length \
    && s[i] == 0 \
    && _forall(size_t k, k < i ==> s[k] != 0 && (unsigned char)s[k] != (unsigned char)c))) \
  /* 7.24.5.2p3: otherwise a pointer to the first occurrence, at or before the NUL. */ \
  _ensures(return != 0 ==> _exists(size_t i, i < s._length \
    && return == (char *)(s + i) \
    && (unsigned char)s[i] == (unsigned char)c \
    && _forall(size_t k, k < i ==> s[k] != 0 && (unsigned char)s[k] != (unsigned char)c)))

/* C11 7.24.5.4 (POSIX strrchr): the last occurrence of c, converted to char, in
   the string s; the terminating NUL is part of the string. */
#define PL_STRRCHR_CONTRACT(s, c) \
  /* 7.24.5.4p2 / 7.24.1p1: s is a string within its object. */ \
  _requires(_exists(size_t i, i < s._length && s[i] == 0)) \
  /* 7.24.5.4p3: null if c does not occur in the string (so c is not NUL). */ \
  _ensures(return == 0 ==> (unsigned char)c != 0 && _exists(size_t l, l < s._length \
    && s[l] == 0 \
    && _forall(size_t k, k < l ==> s[k] != 0 && (unsigned char)s[k] != (unsigned char)c))) \
  /* 7.24.5.4p3: otherwise a pointer to the last occurrence at or before the
     terminator at index l. */ \
  _ensures(return != 0 ==> _exists(size_t l, l < s._length && s[l] == 0 \
    && _forall(size_t k, k < l ==> s[k] != 0) \
    && _exists(size_t i, i <= l && return == (char *)(s + i) \
      && (unsigned char)s[i] == (unsigned char)c \
      && _forall(size_t k, i < k && k <= l ==> (unsigned char)s[k] != (unsigned char)c))))

/* C11 7.24.6.1 (POSIX memset): copies (unsigned char)c into each of the first
   n characters of s; returns s. */
#define PL_MEMSET_CONTRACT(s, c, n) \
  /* 7.24.6.1p2 / 7.24.1p1: the n characters written lie inside the object. */ \
  _requires(n <= s._length) \
  /* 7.24.6.1p3: the value of s is returned. */ \
  _ensures(return == s) \
  _ensures(s._length == _old(s._length)) \
  /* 7.24.6.1p2: the first n characters hold (unsigned char)c ... */ \
  _ensures(_forall(size_t k, k < n ==> ((unsigned char *)s)[k] == (unsigned char)c)) \
  /* ... and nothing else is written. */ \
  _ensures(_forall(size_t k, n <= k && k < s._length \
    ==> ((unsigned char *)s)[k] == _old(((unsigned char *)s)[k])))

/* Bytes model of memset (C11 7.24.6.1): exclusive ownership of exactly n bytes
   at s, whatever they hold; afterwards they are n bytes of value
   (unsigned char)c without provenance (Bytes.filled; for c == 0 this is
   Bytes.zeroed, lemma Pl_t1_bytes.filled_zero). */
#define PL_MEMSET_BYTES_CONTRACT(s, c, n) \
  _ghost_arg(pl_bytes b) \
  /* 7.24.6.1p2: n characters at s are written. */ \
  _requires(_inline_pulse(mem_pts_to $(s) 1.0R $(b))) \
  _requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(b) == FStar.SizeT.v $(n)))) \
  /* 7.24.6.1p2: each holds the value (unsigned char)c. */ \
  _ensures(_inline_pulse(mem_pts_to $(s) 1.0R \
    (Pulse.Lib.C.Palow.Bytes.filled (FStar.SizeT.v $(n)) (FStar.Int.Cast.int32_to_uint8 $(c))))) \
  /* 7.24.6.1p3: the value of s is returned. */ \
  _ensures(return == s)
#ifdef PL_LIBC_BYTES
#define PL_MEMSET_SELECTED_CONTRACT(s, c, n) PL_MEMSET_BYTES_CONTRACT(s, c, n)
#else
#define PL_MEMSET_SELECTED_CONTRACT(s, c, n) PL_MEMSET_CONTRACT(s, c, n)
#endif

/* C11 7.24.2.1 (POSIX memcpy): copies n characters from src to dest, which
   must not overlap (restrict, 6.7.3.1); returns dest. */
#define PL_MEMCPY_CONTRACT(dest, src, n) \
  /* 7.24.2.1p2 / 7.24.1p1: n characters are read from src and written to dest,
     inside both objects; restrict (separate ownership) excludes overlap. */ \
  _requires(n <= dest._length && n <= src._length) \
  /* 7.24.2.1p3: the value of dest is returned. */ \
  _ensures(return == dest) \
  _ensures(dest._length == _old(dest._length)) \
  /* 7.24.2.1p2: the first n characters of dest are those of src ... */ \
  _ensures(_forall(size_t k, k < n \
    ==> ((unsigned char *)dest)[k] == ((const unsigned char *)src)[k])) \
  /* ... and nothing else is written. */ \
  _ensures(_forall(size_t k, n <= k && k < dest._length \
    ==> ((unsigned char *)dest)[k] == _old(((unsigned char *)dest)[k])))

/* Bytes model of memcpy (C11 7.24.2.1) in split-source form: the n source
   bytes are left (at src, fraction left_perm) followed by right (at src + cut,
   fraction right_perm); dest holds n bytes in any state, exclusively. After
   the copy dest holds append left right, bytes with their provenance (a copied
   pointer stays a pointer). The whole-object form (one source resource) is
   cut == n with right empty: Pl_t1_bytes.prepare_full / restore_full. */
#define PL_MEMCPY_BYTES_CONTRACT(dest, src, n) \
  _ghost_arg(size_t cut) \
  _ghost_arg(pl_perm left_perm) _ghost_arg(pl_perm right_perm) \
  _ghost_arg(pl_bytes left) _ghost_arg(pl_bytes right) _ghost_arg(pl_bytes bd) \
  /* 7.24.2.1p2: n bytes read at src, n bytes written at dest, disjoint. */ \
  _requires(_inline_pulse(Pl_t1_bytes.source $(src) $(cut) $(left_perm) $(right_perm) $(left) $(right) \
    ** mem_pts_to $(dest) 1.0R $(bd))) \
  _requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(left) + Pulse.Lib.C.Palow.Bytes.len $(right) == FStar.SizeT.v $(n) \
    /\ Pulse.Lib.C.Palow.Bytes.len $(bd) == FStar.SizeT.v $(n)))) \
  /* 7.24.2.1p2: dest holds the source bytes; the source is unchanged. */ \
  _ensures(_inline_pulse(Pl_t1_bytes.source $(src) $(cut) $(left_perm) $(right_perm) $(left) $(right) \
    ** mem_pts_to $(dest) 1.0R (Pulse.Lib.C.Palow.Bytes.append $(left) $(right)))) \
  /* 7.24.2.1p3: the value of dest is returned. */ \
  _ensures(return == dest)
#ifdef PL_LIBC_BYTES
#define PL_MEMCPY_SELECTED_CONTRACT(dest, src, n) PL_MEMCPY_BYTES_CONTRACT(dest, src, n)
#else
#define PL_MEMCPY_SELECTED_CONTRACT(dest, src, n) PL_MEMCPY_CONTRACT(dest, src, n)
#endif

/* C11 7.24.2.2 (POSIX memmove): copies n characters from src to dest as if
   through a temporary array, so the objects may overlap; returns dest. */
#define PL_MEMMOVE_CONTRACT(dest, src, n) \
  /* 7.24.2.2p2 / 7.24.1p1: n characters read from src and written to dest,
     inside both objects (no restrict). */ \
  _requires(n <= dest._length && n <= src._length) \
  /* 7.24.2.2p3: the value of dest is returned. */ \
  _ensures(return == dest) \
  _ensures(dest._length == _old(dest._length)) \
  /* 7.24.2.2p2: the first n characters of dest are the (original) ones of src ... */ \
  _ensures(_forall(size_t k, k < n \
    ==> ((unsigned char *)dest)[k] == ((const unsigned char *)src)[k])) \
  /* ... and nothing else is written. */ \
  _ensures(_forall(size_t k, n <= k && k < dest._length \
    ==> ((unsigned char *)dest)[k] == _old(((unsigned char *)dest)[k])))

/* memmove within one array (the overlapping case of C11 7.24.2.2), typed:
   memmove(buf + d, buf + s, n). Not a libc entry point: it is the contract of
   pl_memmove_within, the verified overlap algorithm behind the bytes form. */
#define PL_MEMMOVE_WITHIN_CONTRACT(buf, d, s, n) \
  /* 7.24.2.2p2: both n-character ranges lie inside the object. */ \
  _requires(n <= buf._length && d <= buf._length - n && s <= buf._length - n) \
  _ensures(buf._length == _old(buf._length)) \
  /* 7.24.2.2p2 "as if ... first copied into a temporary array": the
     destination range holds the original source range ... */ \
  _ensures(_forall(size_t k, k < n ==> buf[d + k] == _old(buf[s + k]))) \
  /* ... and nothing else is written. */ \
  _ensures(_forall(size_t k, k < buf._length && (k < d || d + n <= k) ==> buf[k] == _old(buf[k])))

/* Bytes model of memmove (C11 7.24.2.2), overlap allowed: dest and src are
   offsets doff and soff into one object of bytes b at base, owned
   exclusively; afterwards it holds Pl_t1_bytes.moved b doff soff n. */
#define PL_MEMMOVE_BYTES_CONTRACT(dest, src, n) \
  _ghost_arg(pl_ptr base) _ghost_arg(size_t doff) _ghost_arg(size_t soff) _ghost_arg(pl_bytes b) \
  /* 7.24.2.2p2: n bytes read at src and written at dest, both inside the object. */ \
  _requires(_inline_pulse(mem_pts_to $(base) 1.0R $(b))) \
  _requires(_inline_pulse(pure (Pl_t1_bytes.move_ok $(base) $(dest) $(src) $(doff) $(soff) $(n) $(b)))) \
  /* 7.24.2.2p2: as if through a temporary array. */ \
  _ensures(_inline_pulse(mem_pts_to $(base) 1.0R \
    (Pl_t1_bytes.moved $(b) (FStar.SizeT.v $(doff)) (FStar.SizeT.v $(soff)) (FStar.SizeT.v $(n))))) \
  /* 7.24.2.2p3: the value of dest is returned. */ \
  _ensures(return == dest)
#ifdef PL_LIBC_BYTES
#define PL_MEMMOVE_SELECTED_CONTRACT(dest, src, n) PL_MEMMOVE_BYTES_CONTRACT(dest, src, n)
#else
#define PL_MEMMOVE_SELECTED_CONTRACT(dest, src, n) PL_MEMMOVE_CONTRACT(dest, src, n)
#endif
