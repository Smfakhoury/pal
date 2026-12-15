/* <stdlib.h> (C11 7.22, POSIX): integer conversions, realloc and friends,
   exit/abort. malloc, calloc and free are PAL primitives
   (Pulse.Lib.C.Palow.Alloc) and are not redeclared here. */
#include <stdlib.h>

/* ---- strtoul, strtoull, strtol, strtoll, atoi (C11 7.22.1) ----
   Trusted: "C" locale and LP64 (long and long long are 64 bits).

   Footprint, every base (0 or 2..36; glibc's EINVAL for other bases is not
   offered): nptr is a string, only read up to its NUL; *endptr is set to a
   pointer into it at or before the NUL. endptr must be non-null: PAL cannot
   name *p of a _nullable parameter in a contract (weaker than C, which
   allows NULL). errno may be written (ERANGE), so it is required and handed
   back.

   Function, bases 3..36 only: bases 0 and 2 get the footprint, because C23
   (and glibc >= 2.38 for _GNU_SOURCE/C2X builds) adds a 0b/0B prefix there.
   LibcStrto is C11 7.22.1.4p2-p8 over the string's bytes: skip white space;
   an optional sign; for base 16 an optional "0x"/"0X" followed by a hex
   digit; then the longest run of digits below base, whose value is mag.
   - endptr: the end of the run, or nptr itself when it is empty (p7).
   - unsigned: MAX and ERANGE if mag > MAX, else mag, negated in the
     return type after '-' (p5, p8).
   - signed: MIN / MAX and ERANGE when out of range, else +-mag (p8).
   - errno is unchanged after an in-range conversion (POSIX: "shall not
     change the setting of errno if successful").
   `val_nptr` is the value PAL gives the _array parameter nptr. */
_include_pulse(LibcStrto,
  let at (s: Seq.seq Int8.t) (i: int) : int =
    if 0 <= i && i < Seq.length s then Int8.v (Seq.index s i) else 0

  let is_space (c: int) : bool = c = 32 || (9 <= c && c <= 13)

  let digit (c: int) : int =
    if 48 <= c && c <= 57 then c - 48
    else if 97 <= c && c <= 122 then c - 87
    else if 65 <= c && c <= 90 then c - 55
    else 36

  let rec skip_space (s: Seq.seq Int8.t) (i: int) : Tot int (decreases (Seq.length s - i)) =
    if i < Seq.length s && is_space (at s i) then skip_space s (i + 1) else i

  let rec digits_end (s: Seq.seq Int8.t) (b: int) (i: int) : Tot int (decreases (Seq.length s - i)) =
    if i < Seq.length s && digit (at s i) < b then digits_end s b (i + 1) else i

  let rec value (s: Seq.seq Int8.t) (b: int) (i: int) (j: int) : Tot int (decreases (if j < 0 then 0 else j)) =
    if j <= i || j <= 0 then 0 else value s b i (j - 1) * b + digit (at s (j - 1))

  let sign_pos (s: Seq.seq Int8.t) : int = skip_space s 0

  let is_neg (s: Seq.seq Int8.t) : bool = at s (sign_pos s) = 45

  let after_sign (s: Seq.seq Int8.t) : int =
    let p = sign_pos s in if at s p = 43 || at s p = 45 then p + 1 else p

  let hexpfx (s: Seq.seq Int8.t) (p: int) : bool =
    at s p = 48 && (at s (p + 1) = 120 || at s (p + 1) = 88) && digit (at s (p + 2)) < 16

  let digits_start (s: Seq.seq Int8.t) (b: int) : int =
    let p = after_sign s in if b = 16 && hexpfx s p then p + 2 else p

  let dend (s: Seq.seq Int8.t) (b: int) : int = digits_end s b (digits_start s b)

  let end_off (s: Seq.seq Int8.t) (b: int) : int =
    if dend s b > digits_start s b then dend s b else 0

  let mag (s: Seq.seq Int8.t) (b: int) : int = value s b (digits_start s b) (dend s b)

  let u_erange (s: Seq.seq Int8.t) (b: int) (mx: int) : bool = mag s b > mx

  let u_value (s: Seq.seq Int8.t) (b: int) (mx: int) : int =
    if mag s b > mx then mx
    else if is_neg s && mag s b > 0 then mx + 1 - mag s b
    else mag s b

  let s_erange (s: Seq.seq Int8.t) (b: int) (mn: int) (mx: int) : bool =
    if is_neg s then mag s b > 0 - mn else mag s b > mx

  let s_value (s: Seq.seq Int8.t) (b: int) (mn: int) (mx: int) : int =
    if is_neg s then (if mag s b > 0 - mn then mn else 0 - mag s b)
    else (if mag s b > mx then mx else mag s b)

  (* Proof aids for implementations (and clients) of the model. *)
  let no_ovf (a: int) (d: int) (b: int) (m: int)
    : Lemma (requires a >= 0 /\ b > 0 /\ 0 <= d /\ d <= m)
            (ensures (a > (m - d) / b) == (a * b + d > m))
    = let x = m - d in
      FStar.Math.Lemmas.lemma_div_mod x b;
      if a <= x / b then FStar.Math.Lemmas.lemma_mult_le_right b a (x / b)
      else begin
        FStar.Math.Lemmas.lemma_mult_le_right b (x / b + 1) a;
        FStar.Math.Lemmas.distributivity_add_left (x / b) 1 b
      end

  let grow (v: int) (b: int) (d: int) (m: int)
    : Lemma (requires v > m /\ m >= 0 /\ b >= 1 /\ d >= 0) (ensures v * b + d > m)
    = FStar.Math.Lemmas.lemma_mult_le_left v 1 b

  let grow_at (s: Ghost.erased (Seq.seq Int8.t)) (b: int) (i: int) (j: int) (m: int)
    : Lemma (requires value s b i j > m /\ m >= 0 /\ b >= 1 /\ 0 <= digit (at s j))
            (ensures value s b i (j + 1) > m)
    = grow (value s b i j) b (digit (at s j)) m

  let rec value_nonneg (s: Seq.seq Int8.t) (b: int) (i: int) (j: int)
    : Lemma (requires b >= 0) (ensures value s b i j >= 0) (decreases (if j < 0 then 0 else j))
    = if j <= i || j <= 0 then () else value_nonneg s b i (j - 1)

  let mag_nonneg (s: Ghost.erased (Seq.seq Int8.t)) (b: int)
    : Lemma (requires b >= 0) (ensures mag s b >= 0)
    = value_nonneg s b (digits_start s b) (dend s b)
)
_type(libc_chars, Seq.seq Int8.t)
_let(_specint libc_strto_digit(int c), _inline_pulse(LibcStrto.digit (Int32.v $(c))))
_let(_specint libc_strto_skip(libc_chars s, _specint i), _inline_pulse(LibcStrto.skip_space $(s) $(i)))
_let(_specint libc_strto_after_sign(libc_chars s), _inline_pulse(LibcStrto.after_sign $(s)))
_let(bool libc_strto_hexpfx(libc_chars s, _specint p), _inline_pulse(LibcStrto.hexpfx $(s) $(p)))
_let(_specint libc_strto_start(libc_chars s, int b), _inline_pulse(LibcStrto.digits_start $(s) (Int32.v $(b))))
_let(_specint libc_strto_dend_from(libc_chars s, int b, _specint i), _inline_pulse(LibcStrto.digits_end $(s) (Int32.v $(b)) $(i)))
_let(_specint libc_strto_value(libc_chars s, int b, _specint i, _specint j), _inline_pulse(LibcStrto.value $(s) (Int32.v $(b)) $(i) $(j)))
_let(bool libc_strto_base_ok(int b), b == 0 || (2 <= b && b <= 36))
_let(bool libc_strto_spec_base(int b), 3 <= b && b <= 36)
_let(_specint libc_strto_end(libc_chars s, int b), _inline_pulse(LibcStrto.end_off $(s) (Int32.v $(b))))
_let(_specint libc_strto_mag(libc_chars s, int b), _inline_pulse(LibcStrto.mag $(s) (Int32.v $(b))))
_let(bool libc_strto_neg(libc_chars s), _inline_pulse(LibcStrto.is_neg $(s)))
_let(bool libc_strtou_erange(libc_chars s, int b, _specint mx), _inline_pulse(LibcStrto.u_erange $(s) (Int32.v $(b)) $(mx)))
_let(_specint libc_strtou_value(libc_chars s, int b, _specint mx), _inline_pulse(LibcStrto.u_value $(s) (Int32.v $(b)) $(mx)))
_let(bool libc_strtos_erange(libc_chars s, int b, _specint mn, _specint mx), _inline_pulse(LibcStrto.s_erange $(s) (Int32.v $(b)) $(mn) $(mx)))
_let(_specint libc_strtos_value(libc_chars s, int b, _specint mn, _specint mx), _inline_pulse(LibcStrto.s_value $(s) (Int32.v $(b)) $(mn) $(mx)))


_requires(_exists(size_t i, i < nptr._length && nptr[i] == 0))
_requires(libc_strto_base_ok(base))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_exists(size_t k, k < nptr._length && *endptr == nptr + k
    && _forall(size_t j, j < k ==> nptr[j] != 0)
    && (libc_strto_spec_base(base) ==> k == libc_strto_end(_inline_pulse((reveal val_nptr)), base))))
_ensures(libc_strto_spec_base(base) ==> return == libc_strtou_value(_inline_pulse((reveal val_nptr)), base, 18446744073709551615))
_ensures(libc_strto_spec_base(base) && libc_strtou_erange(_inline_pulse((reveal val_nptr)), base, 18446744073709551615) ==> errno == ERANGE)
_ensures(libc_strto_spec_base(base) && !libc_strtou_erange(_inline_pulse((reveal val_nptr)), base, 18446744073709551615)
    && libc_strto_end(_inline_pulse((reveal val_nptr)), base) != 0 ==> errno == _old(errno))
extern unsigned long strtoul(_array const char *nptr, _out char **endptr, int base);

_requires(_exists(size_t i, i < nptr._length && nptr[i] == 0))
_requires(libc_strto_base_ok(base))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_exists(size_t k, k < nptr._length && *endptr == nptr + k
    && _forall(size_t j, j < k ==> nptr[j] != 0)
    && (libc_strto_spec_base(base) ==> k == libc_strto_end(_inline_pulse((reveal val_nptr)), base))))
_ensures(libc_strto_spec_base(base) ==> return == libc_strtou_value(_inline_pulse((reveal val_nptr)), base, 18446744073709551615))
_ensures(libc_strto_spec_base(base) && libc_strtou_erange(_inline_pulse((reveal val_nptr)), base, 18446744073709551615) ==> errno == ERANGE)
_ensures(libc_strto_spec_base(base) && !libc_strtou_erange(_inline_pulse((reveal val_nptr)), base, 18446744073709551615)
    && libc_strto_end(_inline_pulse((reveal val_nptr)), base) != 0 ==> errno == _old(errno))
extern unsigned long long strtoull(_array const char *nptr, _out char **endptr, int base);

_requires(_exists(size_t i, i < nptr._length && nptr[i] == 0))
_requires(libc_strto_base_ok(base))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_exists(size_t k, k < nptr._length && *endptr == nptr + k
    && _forall(size_t j, j < k ==> nptr[j] != 0)
    && (libc_strto_spec_base(base) ==> k == libc_strto_end(_inline_pulse((reveal val_nptr)), base))))
_ensures(libc_strto_spec_base(base) ==> return == libc_strtos_value(_inline_pulse((reveal val_nptr)), base, -9223372036854775807 - 1, 9223372036854775807))
_ensures(libc_strto_spec_base(base) && libc_strtos_erange(_inline_pulse((reveal val_nptr)), base, -9223372036854775807 - 1, 9223372036854775807) ==> errno == ERANGE)
_ensures(libc_strto_spec_base(base) && !libc_strtos_erange(_inline_pulse((reveal val_nptr)), base, -9223372036854775807 - 1, 9223372036854775807)
    && libc_strto_end(_inline_pulse((reveal val_nptr)), base) != 0 ==> errno == _old(errno))
extern long strtol(_array const char *nptr, _out char **endptr, int base);

_requires(_exists(size_t i, i < nptr._length && nptr[i] == 0))
_requires(libc_strto_base_ok(base))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_exists(size_t k, k < nptr._length && *endptr == nptr + k
    && _forall(size_t j, j < k ==> nptr[j] != 0)
    && (libc_strto_spec_base(base) ==> k == libc_strto_end(_inline_pulse((reveal val_nptr)), base))))
_ensures(libc_strto_spec_base(base) ==> return == libc_strtos_value(_inline_pulse((reveal val_nptr)), base, -9223372036854775807 - 1, 9223372036854775807))
_ensures(libc_strto_spec_base(base) && libc_strtos_erange(_inline_pulse((reveal val_nptr)), base, -9223372036854775807 - 1, 9223372036854775807) ==> errno == ERANGE)
_ensures(libc_strto_spec_base(base) && !libc_strtos_erange(_inline_pulse((reveal val_nptr)), base, -9223372036854775807 - 1, 9223372036854775807)
    && libc_strto_end(_inline_pulse((reveal val_nptr)), base) != 0 ==> errno == _old(errno))
extern long long strtoll(_array const char *nptr, _out char **endptr, int base);

/* C11 7.22.1.2: (int)strtol(nptr, NULL, 10), undefined when the value does
   not fit in int, so the caller must rule that out. */
_requires(_exists(size_t i, i < nptr._length && nptr[i] == 0))
_requires(!libc_strtos_erange(_inline_pulse((reveal val_nptr)), 10, -2147483647 - 1, 2147483647))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == libc_strtos_value(_inline_pulse((reveal val_nptr)), 10, -2147483647 - 1, 2147483647))
extern int atoi(_array const char *nptr);

/* ---- realloc, reallocarray, aligned_alloc (C11 7.22.3) ----
   Stated over PAL's allocation vocabulary (Pulse.Lib.C.Palow.Alloc): a block
   is `mem_pts_to p 1.0R b ** freeable p n` with `len b == n`.

   LibcAlloc.realloc_result p ext old r n, for a request of n > 0 bytes:
   - r == NULL: the old block (nothing, for p == NULL) is still owned and
     unchanged ("the old object is not deallocated and its value is
     unchanged");
   - r != NULL: the old block is consumed; r is a fresh freeable block of n
     bytes, max_align-aligned, holding the first min(ext, n) old bytes and
     then uninitialised bytes.
   realloc(NULL, n) is malloc(n): ext == 0, old empty. n == 0 is excluded
   (glibc frees and returns NULL; C17 implementation-defined, C23
   undefined). errno is owned and may change: POSIX sets ENOMEM on
   failure; which value it gets is not stated. */
_type(libc_alloc_bytes, Pulse.Lib.C.Palow.Bytes.bytes)
_include_pulse(LibcAlloc,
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

_ghost_arg(size_t old_extent)
_ghost_arg(libc_alloc_bytes old_storage)
_requires(_inline_pulse(LibcAlloc.optional_block $(ptr) $(old_extent) $(old_storage)))
_requires(size > 0)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_inline_pulse(LibcAlloc.realloc_result $(ptr) $(old_extent) $(old_storage) $(return) $(size)))
extern void *realloc(_plain void *ptr, size_t size);

/* POSIX reallocarray: NULL with the old block kept when nmemb * size
   overflows, otherwise realloc(ptr, nmemb * size). */
_ghost_arg(size_t old_extent)
_ghost_arg(libc_alloc_bytes old_storage)
_requires(_inline_pulse(LibcAlloc.optional_block $(ptr) $(old_extent) $(old_storage)))
_requires(nmemb > 0 && size > 0)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_inline_pulse(LibcAlloc.reallocarray_result $(ptr) $(old_extent) $(old_storage) $(return) $(nmemb) $(size)))
extern void *reallocarray(_plain void *ptr, size_t nmemb, size_t size);

/* C17 7.22.3.1: alignment a power of two (glibc 2.35 rounds other values
   up, 2.38+ fails with EINVAL), size > 0. NULL, or size fresh uninitialised
   freeable bytes aligned to alignment. */
_requires(_inline_pulse(pure (LibcAlloc.is_pow2 (SizeT.v $(alignment)))))
_requires(size > 0)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(_inline_pulse(LibcAlloc.aligned_block $(return) $(alignment) $(size)))
extern void *aligned_alloc(size_t alignment, size_t size);

/* ---- exit, abort (C11 7.22.4) ----
   They do not return: `_ensures(0)` makes a call a dead end. exit runs
   atexit handlers and flushes streams, trusted to touch no memory the
   caller owns. */
_ensures(0)
extern void exit(int status);
_ensures(0)
extern void abort(void);
