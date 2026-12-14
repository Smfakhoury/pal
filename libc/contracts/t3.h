/* Tier 3: allocation: realloc, strdup, ... (malloc/calloc/free are PAL primitives). */

/* POSIX.1-2008 strdup (glibc string/strdup.c): s is a string (C11 7.1.1);
   the result is NULL (ENOMEM) or a fresh malloc'd block, freeable with free,
   of strlen(s) + 1 chars holding a copy of s and its terminator.
   Stated without an existential: m = return._length is strlen(s) + 1. */
#define PL_STRDUP_CONTRACT(s) \
  _requires(_exists(size_t i, i < s._length && s[i] == 0)) \
  _ensures(return != 0 ==> return._length > 0 && return._length <= s._length) \
  _ensures(return != 0 ==> s[return._length - 1] == 0 \
           && _forall(size_t k, k + 1 < return._length ==> s[k] != 0)) \
  _ensures(return != 0 ==> _forall(size_t k, k < return._length ==> return[k] == s[k]))

/* POSIX.1-2008 strndup (glibc string/strndup.c: len = strnlen(s, n)): reads at
   most n chars of s, stopping at a NUL, so s need only own n chars or contain
   a NUL. The result is NULL (ENOMEM) or a fresh malloc'd block of m + 1 chars,
   m = strnlen(s, n), holding s[0..m) and a terminator. */
#define PL_STRNDUP_CONTRACT(s, n) \
  _requires(n <= s._length || _exists(size_t i, i < s._length && s[i] == 0)) \
  _ensures(return != 0 ==> return._length > 0 && return._length - 1 <= n \
           && return._length - 1 <= s._length) \
  _ensures(return != 0 ==> _forall(size_t k, k + 1 < return._length ==> s[k] != 0)) \
  _ensures(return != 0 ==> (return._length - 1 < n ==> s[return._length - 1] == 0)) \
  _ensures(return != 0 ==> _forall(size_t k, k + 1 < return._length ==> return[k] == s[k])) \
  _ensures(return != 0 ==> return[return._length - 1] == 0)

/* ---------------------------------------------------------------------------
   realloc / reallocarray (ISO C11 7.22.3.5, POSIX.1-2024 reallocarray).

   Stated over PAL's allocation ownership, exactly the vocabulary of the
   malloc/free axioms (Pulse.Lib.C.Palow.Alloc): a block is
   `mem_pts_to p 1.0R b ** freeable p n` with `len b == n`.

   Pl_t3.realloc_result p ext old r n, for a request of n > 0 bytes:
   - r == NULL: the old block (or nothing, for p == NULL) is still owned,
     unchanged (C11: "the old object is not deallocated and its value is
     unchanged");
   - r != NULL: the old block is consumed; r is a fresh block of n bytes,
     freeable, max_align-aligned, holding the first min(ext, n) old bytes
     followed by indeterminate (uninit) bytes.
   realloc(NULL, n) is malloc(n): with ext == 0, old == empty.
   n == 0 is excluded: glibc frees p and returns NULL, C17 makes it
   implementation-defined and C23 undefined, so nothing portable can be said.
   errno (ENOMEM) is not claimed.

   Pl_t3.realloc_chars_result is the same shape for a `char` array, the form
   the verified reference implementation pl_realloc_chars has: kept cells hold
   `Some old[k]`, the rest `None` (uninitialised). */
_type(pl_t3_bytes, Pulse.Lib.C.Palow.Bytes.bytes)
_type(pl_t3_chars, FStar.Seq.seq FStar.Int8.t)
_include_pulse(Pl_t3,
  open Pulse
  open Pulse.Lib.C.Palow
  open Pulse.Lib.C.Palow.Ptr
  open Pulse.Lib.C.Palow.Bytes
  open Pulse.Lib.C.Palow.Alloc
  open Pulse.Lib.C.Palow.Array
  open Pulse.Lib.C.Palow.Nullable
  open Pulse.Lib.C.Palow.CTypes
  module SZ = FStar.SizeT
  module Seq = FStar.Seq

  (* -- bytes: the trusted glibc realloc/reallocarray -- *)
  let block (p: ptr) (n: SZ.t) (b: bytes) : slprop =
    mem_pts_to p 1.0R b ** freeable p n ** pure (not (is_null p) /\ len b == SZ.v n)

  (* What the first argument of realloc owns: nothing for a null pointer, else a whole block. *)
  let optional_block (p: ptr) (n: SZ.t) (b: bytes) : slprop =
    if is_null p then pure (SZ.v n == 0 /\ len b == 0) else block p n b

  ghost fn block_is_optional (p: ptr) (n: SZ.t) (b: bytes)
    requires block p n b
    ensures optional_block p n b
  {
    unfold (block p n b);
    fold (block p n b);
    rewrite (block p n b) as (optional_block p n b);
  }

  ghost fn optional_is_block (p: ptr) (n: SZ.t) (b: bytes)
    requires optional_block p n b ** pure (not (is_null p))
    ensures block p n b
  {
    rewrite (optional_block p n b) as (block p n b);
  }

  let kept (old: bytes) (n: nat) : nat = if len old <= n then len old else n

  let resized_bytes (old: bytes) (n: SZ.t) : bytes =
    append (slice old 0 (kept old (SZ.v n))) (uninit (SZ.v n - kept old (SZ.v n)))

  let realloc_result (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (n: SZ.t) : slprop =
    null_or r (optional_block p ext old)
      (block r n (resized_bytes old n) ** pure (aligned r max_align))

  (* reallocarray(p, m, s): null with the old block kept when m * s overflows,
     otherwise realloc(p, m * s). *)
  let reallocarray_result (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (m s: SZ.t) : slprop =
    if SZ.v m * SZ.v s < Pulse.Lib.C.Palow.Target.addr_limit
    then exists* (n: SZ.t). realloc_result p ext old r n ** pure (SZ.v n == SZ.v m * SZ.v s)
    else optional_block p ext old ** pure (is_null r)

  ghost fn realloc_failed (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (n: SZ.t)
    requires realloc_result p ext old r n ** pure (is_null r)
    ensures optional_block p ext old
  {
    unfold (realloc_result p ext old r n);
    elim_null_or_null r (optional_block p ext old)
      (block r n (resized_bytes old n) ** pure (aligned r max_align));
  }

  ghost fn realloc_succeeded (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (n: SZ.t)
    requires realloc_result p ext old r n ** pure (not (is_null r))
    ensures block r n (resized_bytes old n) ** pure (aligned r max_align)
  {
    unfold (realloc_result p ext old r n);
    elim_null_or r (optional_block p ext old)
      (block r n (resized_bytes old n) ** pure (aligned r max_align));
  }

  ghost fn reallocarray_overflowed (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (m s: SZ.t)
    requires reallocarray_result p ext old r m s
    requires pure (SZ.v m * SZ.v s >= Pulse.Lib.C.Palow.Target.addr_limit)
    ensures optional_block p ext old ** pure (is_null r)
  {
    rewrite (reallocarray_result p ext old r m s) as (optional_block p ext old ** pure (is_null r));
  }

  ghost fn reallocarray_in_range (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (m s n: SZ.t)
    requires reallocarray_result p ext old r m s
    requires pure (SZ.v n == SZ.v m * SZ.v s /\ SZ.v n < Pulse.Lib.C.Palow.Target.addr_limit)
    ensures realloc_result p ext old r n
  {
    rewrite (reallocarray_result p ext old r m s)
      as (exists* (n2: SZ.t). realloc_result p ext old r n2 ** pure (SZ.v n2 == SZ.v m * SZ.v s));
    with n2. _;
    rewrite (realloc_result p ext old r n2) as (realloc_result p ext old r n);
  }

  (* What a caller of the idiom q = realloc(p, n); if (!q) q = p; owns. *)
  let outcome (grown: bool) (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (n: SZ.t) : slprop =
    if grown then block r n (resized_bytes old n) ** pure (aligned r max_align)
    else optional_block p ext old ** pure (r == p)

  let grown_or_kept (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (n: SZ.t) : slprop =
    exists* (grown: bool). outcome grown p ext old r n

  ghost fn kept_old (p: ptr) (ext: SZ.t) (old: bytes) (n: SZ.t)
    requires optional_block p ext old
    ensures grown_or_kept p ext old p n
  {
    fold (outcome false p ext old p n);
    fold (grown_or_kept p ext old p n);
  }

  ghost fn grew (p: ptr) (ext: SZ.t) (old: bytes) (r: ptr) (n: SZ.t)
    requires block r n (resized_bytes old n) ** pure (aligned r max_align)
    ensures grown_or_kept p ext old r n
  {
    fold (outcome true p ext old r n);
    fold (grown_or_kept p ext old r n);
  }

  (* -- char arrays: the verified reference pl_realloc_chars -- *)
  let chars (a: ptr) (xs: Seq.seq FStar.Int8.t) : slprop =
    array_pts_to int8_t_repr 1 (SZ.v int8_t_alignof) a 1.0R xs

  let maybe_chars (a: ptr) (ys: Seq.seq (option FStar.Int8.t)) : slprop =
    array_pts_to (maybe_repr int8_t_repr 1) 1 (SZ.v int8_t_alignof) a 1.0R ys

  let prefix_kept (old: Seq.seq FStar.Int8.t) (ys: Seq.seq (option FStar.Int8.t)) : prop =
    forall (k: nat). k < Seq.length old /\ k < Seq.length ys ==> Seq.index ys k == Some (Seq.index old k)

  let resized_chars (r: ptr) (n: SZ.t) (old: Seq.seq FStar.Int8.t) : slprop =
    exists* ys. maybe_chars r ys ** freeable r n **
      pure (Seq.length ys == SZ.v n /\ prefix_kept old ys)

  let realloc_chars_result (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (r: ptr) (n: SZ.t) : slprop =
    null_or r (chars p old ** freeable p ext) (resized_chars r n old)

  ghost fn chars_failed (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (n: SZ.t)
    requires array_pts_to int8_t_repr 1 (SZ.v int8_t_alignof) p 1.0R old ** freeable p ext
    ensures realloc_chars_result p ext old null n
  {
    fold (chars p old);
    rewrite (chars p old ** freeable p ext) as (realloc_chars_result p ext old null n);
  }

  ghost fn chars_succeeded (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (r: ptr) (n: SZ.t)
    (#ys: Seq.seq (option FStar.Int8.t))
    requires array_pts_to (maybe_repr int8_t_repr 1) 1 (SZ.v int8_t_alignof) r 1.0R ys ** freeable r n
    requires pure (not (is_null r) /\ Seq.length ys == SZ.v n /\ prefix_kept old ys)
    ensures realloc_chars_result p ext old r n
  {
    fold (maybe_chars r ys);
    fold (resized_chars r n old);
    rewrite (resized_chars r n old) as (realloc_chars_result p ext old r n);
  }

  let product_chars_result (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (r: ptr) (m s: SZ.t) : slprop =
    exists* (n: SZ.t). realloc_chars_result p ext old r n ** pure (SZ.v n == SZ.v m * SZ.v s)

  let reallocarray_chars_result (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (r: ptr) (m s: SZ.t) : slprop =
    if SZ.v m * SZ.v s < Pulse.Lib.C.Palow.Target.addr_limit
    then product_chars_result p ext old r m s
    else chars p old ** freeable p ext ** pure (is_null r)

  ghost fn chars_overflow (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (m s: SZ.t)
    requires array_pts_to int8_t_repr 1 (SZ.v int8_t_alignof) p 1.0R old ** freeable p ext
    requires pure (SZ.v m * SZ.v s >= Pulse.Lib.C.Palow.Target.addr_limit)
    ensures reallocarray_chars_result p ext old null m s
  {
    fold (chars p old);
    rewrite (chars p old ** freeable p ext ** pure (is_null null))
      as (reallocarray_chars_result p ext old null m s);
  }

  ghost fn chars_product (p: ptr) (ext: SZ.t) (old: Seq.seq FStar.Int8.t) (r: ptr) (m s n: SZ.t)
    requires realloc_chars_result p ext old r n
    requires pure (SZ.v m * SZ.v s < Pulse.Lib.C.Palow.Target.addr_limit /\ SZ.v n == SZ.v m * SZ.v s)
    ensures reallocarray_chars_result p ext old r m s
  {
    fold (product_chars_result p ext old r m s);
    rewrite (product_chars_result p ext old r m s)
      as (reallocarray_chars_result p ext old r m s);
  }

  (* The overflow test of reallocarray on a 64-bit target, m > SIZE_MAX / s. *)
  let size_max_64 : nat = 18446744073709551615

  let mul_overflows (m s: SZ.t)
    : Lemma (requires Pulse.Lib.C.Palow.Target.ptr_64 /\ SZ.v s > 0 /\ SZ.v m > size_max_64 / SZ.v s)
            (ensures SZ.v m * SZ.v s >= Pulse.Lib.C.Palow.Target.addr_limit)
    = assert_norm (pow2 64 == size_max_64 + 1);
      FStar.Math.Lemmas.lemma_div_lt_nat (size_max_64 + 0) 64 0;
      FStar.Math.Lemmas.lemma_mult_le_right (SZ.v s) (size_max_64 / SZ.v s + 1) (SZ.v m);
      FStar.Math.Lemmas.lemma_div_mod size_max_64 (SZ.v s)

  let mul_fits (m s: SZ.t)
    : Lemma (requires Pulse.Lib.C.Palow.Target.ptr_64 /\ SZ.v s > 0 /\ SZ.v m <= size_max_64 / SZ.v s)
            (ensures SZ.v m * SZ.v s < Pulse.Lib.C.Palow.Target.addr_limit)
    = assert_norm (pow2 64 == size_max_64 + 1);
      FStar.Math.Lemmas.lemma_mult_le_right (SZ.v s) (SZ.v m) (size_max_64 / SZ.v s);
      FStar.Math.Lemmas.lemma_div_mod size_max_64 (SZ.v s)

  (* -- aligned_alloc -- *)
  let rec is_pow2 (n: nat) : Tot bool (decreases n) =
    if n = 1 then true else n > 1 && n % 2 = 0 && is_pow2 (n / 2)

  (* null, or size fresh uninitialised bytes, freeable, aligned to al. *)
  let aligned_block (r: ptr) (al n: SZ.t) : slprop =
    unless_null r (mem_pts_to r 1.0R (uninit (SZ.v n)) ** freeable r n ** pure (aligned r al))

  ghost fn aligned_none (r: ptr) (al n: SZ.t)
    requires pure (is_null r)
    ensures aligned_block r al n
  {
    intro_unless_null_null r (mem_pts_to r 1.0R (uninit (SZ.v n)) ** freeable r n ** pure (aligned r al));
    fold (aligned_block r al n);
  }

  ghost fn weaken_align (r: ptr) (al n: SZ.t)
    requires unless_null r (mem_pts_to r 1.0R (uninit (SZ.v n)) ** freeable r n ** pure (aligned r max_align))
    requires pure (SZ.v al > 0 /\ SZ.v max_align % SZ.v al == 0)
    ensures aligned_block r al n
  {
    if (is_null r) {
      elim_unless_null_null r _;
      aligned_none r al n;
    } else {
      elim_unless_null r _;
      aligned_divides r max_align al;
      intro_unless_null r (mem_pts_to r 1.0R (uninit (SZ.v n)) ** freeable r n ** pure (aligned r al));
      fold (aligned_block r al n);
    }
  }

  let pow2_lit (n: nat) : Lemma (requires n == 64) (ensures is_pow2 n) = assert_norm (is_pow2 64)
)

/* glibc realloc (malloc/malloc.c __libc_realloc), bytes view. */
#define PL_REALLOC_CONTRACT(ptr, size) \
  _ghost_arg(size_t old_extent) \
  _ghost_arg(pl_t3_bytes old_storage) \
  _requires(_inline_pulse(Pl_t3.optional_block $(ptr) $(old_extent) $(old_storage))) \
  _requires(size > 0) \
  _ensures(_inline_pulse(Pl_t3.realloc_result $(ptr) $(old_extent) $(old_storage) $(return) $(size)))

/* glibc reallocarray (malloc/reallocarray.c): overflow -> NULL (ENOMEM),
   else realloc(ptr, nmemb * size). */
#define PL_REALLOCARRAY_CONTRACT(ptr, nmemb, size) \
  _ghost_arg(size_t old_extent) \
  _ghost_arg(pl_t3_bytes old_storage) \
  _requires(_inline_pulse(Pl_t3.optional_block $(ptr) $(old_extent) $(old_storage))) \
  _requires(nmemb > 0 && size > 0) \
  _ensures(_inline_pulse(Pl_t3.reallocarray_result $(ptr) $(old_extent) $(old_storage) $(return) $(nmemb) $(size)))

/* The char-array instance of the realloc contract met by pl_realloc_chars:
   p is a whole malloc'd block of old_n chars (old_n is passed explicitly,
   since C cannot recover a block's size), n > 0. */
#define PL_REALLOC_CHARS_CONTRACT(p, old_n, n) \
  _requires(n > 0 && old_n == p._length) \
  _requires(_inline_pulse(freeable $(p) $(old_n))) \
  _ensures(_inline_pulse(Pl_t3.realloc_chars_result $(p) $(old_n) val_p $(return) $(n)))

/* The char-array instance of the reallocarray contract met by
   pl_reallocarray_chars: nmemb * size chars, NULL with p kept on overflow. */
#define PL_REALLOCARRAY_CHARS_CONTRACT(p, old_n, nmemb, size) \
  _requires(nmemb > 0 && size > 0 && old_n == p._length) \
  _requires(_inline_pulse(freeable $(p) $(old_n))) \
  _ensures(_inline_pulse(Pl_t3.reallocarray_chars_result $(p) $(old_n) val_p $(return) $(nmemb) $(size)))

/* C17 7.22.3.1 / glibc aligned_alloc: alignment a power of two (glibc 2.35
   silently rounds other values up, which need not be a multiple of them;
   2.38+ fails with EINVAL), size > 0. NULL or a fresh aligned block. */
#define PL_ALIGNED_ALLOC_CONTRACT(alignment, size) \
  _requires(_inline_pulse(pure (Pl_t3.is_pow2 (SizeT.v $(alignment))))) \
  _requires(size > 0) \
  _ensures(_inline_pulse(Pl_t3.aligned_block $(return) $(alignment) $(size)))
