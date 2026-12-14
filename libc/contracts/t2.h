/* Tier 2: parsing: errno, ctype, strto*. */

/* ---- errno (C11 7.5p2, POSIX errno, glibc <errno.h>) ----
   `errno` is a modifiable int lvalue with thread storage duration; glibc
   spells it `(*__errno_location ())`. Under C2PULSE models/t2.h
   redefines `errno` as the mutable global `__pal_errno`, so `errno` in code
   and in contracts names the calling thread's errno cell, and the slprop
   owning that cell is `_live(errno)` (PL_ERRNO_LIVE()). A function that reads
   or writes errno, or calls one that may, carries it in _requires/_ensures;
   `errno` / `_old(errno)` in a contract is its value. Trusted: each thread's
   entry point assumes PL_ERRNO_LIVE() (it owns its own errno, C11 7.5p2). */
#define PL_ERRNO_LIVE() _live(errno)

/* glibc <errno.h>: __errno_location returns the address of the calling
   thread's errno (the lvalue `errno` denotes); it needs no ownership. */
#define PL___ERRNO_LOCATION_CONTRACT() \
  _ensures(return == &errno)

/* ---- <ctype.h> in the "C" locale (C11 7.4, 7.4.1, 7.4.2; POSIX locale
   "POSIX"/"C" LC_CTYPE character classes). Trusted: the program runs in the
   "C" locale (never calls setlocale with a non-"C" LC_CTYPE). C11 7.4p1: the
   argument is EOF (glibc: -1) or representable as unsigned char; anything
   else is undefined behaviour. Each is* returns nonzero iff c is in the
   class (C11 7.4.1p1: "return nonzero (true) if and only if"). The class
   sets are the "C"-locale ones (C11 7.4.1.x, 5.2.1 basic character set):
     digit  '0'..'9'                      (7.4.1.5)
     space  ' ' '\t' '\n' '\v' '\f' '\r'  (7.4.1.10: standard white-space)
     upper  'A'..'Z'                      (7.4.1.11)
     lower  'a'..'z'                      (7.4.1.7)
     alpha  upper | lower                 (7.4.1.2: C locale has only these)
     alnum  alpha | digit                 (7.4.1.1)
     xdigit digit | 'A'..'F' | 'a'..'f'   (7.4.1.12)
     print  0x20..0x7e                    (7.4.1.8, 7.4p3: ASCII printing) */
_let(bool pl_ctype_arg(int c), c == -1 || (0 <= c && c <= 255))
_let(bool pl_c_isdigit(int c), '0' <= c && c <= '9')
_let(bool pl_c_isspace(int c), c == ' ' || ('\t' <= c && c <= '\r'))
_let(bool pl_c_isupper(int c), 'A' <= c && c <= 'Z')
_let(bool pl_c_islower(int c), 'a' <= c && c <= 'z')
_let(bool pl_c_isalpha(int c), pl_c_isupper(c) || pl_c_islower(c))
_let(bool pl_c_isalnum(int c), pl_c_isalpha(c) || pl_c_isdigit(c))
_let(bool pl_c_isxdigit(int c), pl_c_isdigit(c) || ('A' <= c && c <= 'F') || ('a' <= c && c <= 'f'))
_let(bool pl_c_isprint(int c), 0x20 <= c && c <= 0x7e)

#define PL_CTYPE_CLASS_CONTRACT(c, cls) \
  _requires(pl_ctype_arg(c)) \
  _ensures((return != 0) == cls(c))
#define PL_ISDIGIT_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_isdigit)
#define PL_ISSPACE_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_isspace)
#define PL_ISALPHA_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_isalpha)
#define PL_ISALNUM_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_isalnum)
#define PL_ISXDIGIT_CONTRACT(c) PL_CTYPE_CLASS_CONTRACT(c, pl_c_isxdigit)
#define PL_ISUPPER_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_isupper)
#define PL_ISLOWER_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_islower)
#define PL_ISPRINT_CONTRACT(c)  PL_CTYPE_CLASS_CONTRACT(c, pl_c_isprint)

/* C11 7.4.2.1/7.4.2.2: tolower (toupper) maps an uppercase (lowercase)
   letter to the corresponding letter of the other case (C locale: +-32) and
   returns every other argument, EOF included, unchanged. */
#define PL_TOLOWER_CONTRACT(c) \
  _requires(pl_ctype_arg(c)) \
  _ensures(pl_c_isupper(c) ==> return == c + 32) \
  _ensures(!pl_c_isupper(c) ==> return == c)
#define PL_TOUPPER_CONTRACT(c) \
  _requires(pl_ctype_arg(c)) \
  _ensures(pl_c_islower(c) ==> return == c - 32) \
  _ensures(!pl_c_islower(c) ==> return == c)

/* ---- strtoul, strtoull, strtol, strtoll (C11 7.22.1.4, POSIX strtoul/strtol,
   glibc manual "Parsing of Integers"). Trusted: "C" locale (white space and
   digits are the C-locale classes) and LP64 (long and long long are 64 bits,
   checked in tests/conformance/t2_strto.c).

   Footprint, every base (0 or 2..36, C11 7.22.1.4p3; glibc rejects others
   with EINVAL, which we do not offer): nptr is a string (C11 7.1.4p1: a
   pointer argument must be valid); only its characters up to the NUL are
   read (the subject sequence is an initial subsequence of the string,
   7.22.1.4p2); *endptr is set to a pointer into the string at or before its
   NUL (7.22.1.4p5/p7). endptr itself must be non-null: PAL cannot name *p of
   a _nullable parameter in a contract (deliberately weaker than C, which
   allows NULL). errno may be written (ERANGE, 7.22.1.4p8), so the thread's
   errno is required and handed back.

   Function, bases 3..36: the C11 and C23 subject sequences agree there (C23
   adds the 0b/0B prefix for bases 0 and 2, which glibc >= 2.38 accepts for
   _GNU_SOURCE/C2X builds), so bases 0 and 2 get the footprint only. The
   model PlStrto below is 7.22.1.4p2-p8 over the string's bytes:
     skip C-locale white space; an optional '+' or '-'; for base 16 an
     optional "0x"/"0X" that is followed by a hex digit (otherwise the
     subject is just "0", glibc's and C's longest-expected-form reading);
     then the longest run of digits with value < base ('a'..'z' and
     'A'..'Z' are 10..35). mag is the run's value as an unbounded integer.
   - endptr: nptr + end of the run, or nptr itself when the run is empty
     (no conversion, 7.22.1.4p7).
   - unsigned: if mag > MAX the result is MAX and errno is ERANGE (p8);
     otherwise mag, negated in the return type when the sign was '-' (p5).
   - signed: if '-' and mag > -MIN the result is MIN, if no '-' and
     mag > MAX the result is MAX, errno ERANGE in both (p8); otherwise
     +-mag.
   - errno is unchanged when a conversion happened and is in range (POSIX:
     "shall not change the setting of errno if successful"). With no
     conversion POSIX allows EINVAL, so errno is then unspecified. */
_include_pulse(PlStrto,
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
_type(pl_chars, Seq.seq Int8.t)
_let(_specint pl_strto_digit(int c), _inline_pulse(PlStrto.digit (Int32.v $(c))))
_let(_specint pl_strto_skip(pl_chars s, _specint i), _inline_pulse(PlStrto.skip_space $(s) $(i)))
_let(_specint pl_strto_after_sign(pl_chars s), _inline_pulse(PlStrto.after_sign $(s)))
_let(bool pl_strto_hexpfx(pl_chars s, _specint p), _inline_pulse(PlStrto.hexpfx $(s) $(p)))
_let(_specint pl_strto_start(pl_chars s, int b), _inline_pulse(PlStrto.digits_start $(s) (Int32.v $(b))))
_let(_specint pl_strto_dend_from(pl_chars s, int b, _specint i), _inline_pulse(PlStrto.digits_end $(s) (Int32.v $(b)) $(i)))
_let(_specint pl_strto_value(pl_chars s, int b, _specint i, _specint j), _inline_pulse(PlStrto.value $(s) (Int32.v $(b)) $(i) $(j)))
_let(bool pl_strto_base_ok(int b), b == 0 || (2 <= b && b <= 36))
_let(bool pl_strto_spec_base(int b), 3 <= b && b <= 36)
_let(_specint pl_strto_end(pl_chars s, int b), _inline_pulse(PlStrto.end_off $(s) (Int32.v $(b))))
_let(_specint pl_strto_mag(pl_chars s, int b), _inline_pulse(PlStrto.mag $(s) (Int32.v $(b))))
_let(bool pl_strto_neg(pl_chars s), _inline_pulse(PlStrto.is_neg $(s)))
_let(bool pl_strtou_erange(pl_chars s, int b, _specint mx), _inline_pulse(PlStrto.u_erange $(s) (Int32.v $(b)) $(mx)))
_let(_specint pl_strtou_value(pl_chars s, int b, _specint mx), _inline_pulse(PlStrto.u_value $(s) (Int32.v $(b)) $(mx)))
_let(bool pl_strtos_erange(pl_chars s, int b, _specint mn, _specint mx), _inline_pulse(PlStrto.s_erange $(s) (Int32.v $(b)) $(mn) $(mx)))
_let(_specint pl_strtos_value(pl_chars s, int b, _specint mn, _specint mx), _inline_pulse(PlStrto.s_value $(s) (Int32.v $(b)) $(mn) $(mx)))

/* The string's contents (PAL names an _array parameter p's value val_p). */
#define PL_STR(p) _inline_pulse((reveal val_##p))

#define PL_STRTO_FOOTPRINT(nptr, endptr, base) \
  _requires(_exists(size_t i, i < nptr._length && nptr[i] == 0)) \
  _requires(pl_strto_base_ok(base)) \
  _requires(PL_ERRNO_LIVE()) \
  _ensures(PL_ERRNO_LIVE()) \
  _ensures(_exists(size_t k, k < nptr._length && *endptr == nptr + k \
      && _forall(size_t j, j < k ==> nptr[j] != 0) \
      && (pl_strto_spec_base(base) ==> k == pl_strto_end(PL_STR(nptr), base))))

#define PL_STRTOU_CONTRACT(nptr, endptr, base, MAX) \
  PL_STRTO_FOOTPRINT(nptr, endptr, base) \
  _ensures(pl_strto_spec_base(base) ==> return == pl_strtou_value(PL_STR(nptr), base, MAX)) \
  _ensures(pl_strto_spec_base(base) && pl_strtou_erange(PL_STR(nptr), base, MAX) ==> errno == ERANGE) \
  _ensures(pl_strto_spec_base(base) && !pl_strtou_erange(PL_STR(nptr), base, MAX) \
      && pl_strto_end(PL_STR(nptr), base) != 0 ==> errno == _old(errno))

#define PL_STRTOS_CONTRACT(nptr, endptr, base, MIN, MAX) \
  PL_STRTO_FOOTPRINT(nptr, endptr, base) \
  _ensures(pl_strto_spec_base(base) ==> return == pl_strtos_value(PL_STR(nptr), base, MIN, MAX)) \
  _ensures(pl_strto_spec_base(base) && pl_strtos_erange(PL_STR(nptr), base, MIN, MAX) ==> errno == ERANGE) \
  _ensures(pl_strto_spec_base(base) && !pl_strtos_erange(PL_STR(nptr), base, MIN, MAX) \
      && pl_strto_end(PL_STR(nptr), base) != 0 ==> errno == _old(errno))

#define PL_STRTOUL_CONTRACT(nptr, endptr, base)  PL_STRTOU_CONTRACT(nptr, endptr, base, 18446744073709551615)
#define PL_STRTOULL_CONTRACT(nptr, endptr, base) PL_STRTOU_CONTRACT(nptr, endptr, base, 18446744073709551615)
#define PL_STRTOL_CONTRACT(nptr, endptr, base)   PL_STRTOS_CONTRACT(nptr, endptr, base, -9223372036854775807 - 1, 9223372036854775807)
#define PL_STRTOLL_CONTRACT(nptr, endptr, base)  PL_STRTOS_CONTRACT(nptr, endptr, base, -9223372036854775807 - 1, 9223372036854775807)

/* atoi (C11 7.22.1.2): equivalent to (int)strtol(nptr, NULL, 10) except for
   error behaviour; undefined when the value is not representable in int, so
   the caller must rule that out. errno may change (C11 7.5p3). */
#define PL_ATOI_CONTRACT(nptr) \
  _requires(_exists(size_t i, i < nptr._length && nptr[i] == 0)) \
  _requires(!pl_strtos_erange(PL_STR(nptr), 10, -2147483647 - 1, 2147483647)) \
  _requires(PL_ERRNO_LIVE()) \
  _ensures(PL_ERRNO_LIVE()) \
  _ensures(return == pl_strtos_value(PL_STR(nptr), 10, -2147483647 - 1, 2147483647))
