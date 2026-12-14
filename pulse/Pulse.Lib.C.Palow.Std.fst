module Pulse.Lib.C.Palow.Std

(* ---------------------------------------------------------------------------
   Shared lemmas over the existing Palow models.

   Everything here is derived: no `assume`, no `val` without a body, no change
   to any model. Each group is a composition that annotated clients were
   writing for themselves, under many different names:

   - `replace_range`         the sequence a restored range denotes, and the
                             index/slice/identity facts clients need about it
   - range lend/restore      over `mem_pts_to` and `array_pts_to`, from
                             `mem_split`/`mem_join` and `array_split`/`array_join`
   - sub-range memcpy/memset into a larger owned range, from `Machine.memcpy`,
                             `memset_zero` and `memset_fill` plus lend/restore
   - C strings               the first-terminator predicate and its stability
                             lemmas, over any sequence with a distinguished zero
   - `same_init`             equality of byte contents modulo provenance: what a
                             byte comparison actually observes
   --------------------------------------------------------------------------- *)

#lang-pulse
open Pulse
open Pulse.Lib.C.Palow.Bytes
open Pulse.Lib.C.Palow.Ptr
open Pulse.Lib.C.Palow
open Pulse.Lib.C.Palow.Array

module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module Mach = Pulse.Lib.C.Palow.Machine

(* ---------------------------------------------------------------------------
   replace_range: the contents after [i, j) is replaced by ys
   --------------------------------------------------------------------------- *)

(* Total, so that a contract can name it without first proving the bounds
   (the same choice as `Array.elem_ptr`): out of bounds it is `xs` itself, and
   every lemma below asks for the bounds it needs. *)
let replace_range (#t: Type) (xs: Seq.seq t) (i j: nat) (ys: Seq.seq t)
  : zs:Seq.seq t { Seq.length zs == Seq.length xs }
  = if i <= j && j <= Seq.length xs && Seq.length ys = j - i
    then Seq.append (Seq.slice xs 0 i) (Seq.append ys (Seq.slice xs j (Seq.length xs)))
    else xs

let replace_range_index (#t: Type) (xs: Seq.seq t) (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
                        (ys: Seq.seq t { Seq.length ys == j - i }) (k: nat { k < Seq.length xs })
  : Lemma (Seq.index (replace_range xs i j ys) k ==
           (if k < i || k >= j then Seq.index xs k else Seq.index ys (k - i)))
          [SMTPat (Seq.index (replace_range xs i j ys) k)]
  = ()

let replace_range_slice (#t: Type) (xs: Seq.seq t) (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
                        (ys: Seq.seq t { Seq.length ys == j - i })
  : Lemma (Seq.slice (replace_range xs i j ys) i j == ys /\
           Seq.slice (replace_range xs i j ys) 0 i == Seq.slice xs 0 i /\
           Seq.slice (replace_range xs i j ys) j (Seq.length xs)
             == Seq.slice xs j (Seq.length xs))
  = Seq.lemma_eq_intro (Seq.slice (replace_range xs i j ys) i j) ys;
    Seq.lemma_eq_intro (Seq.slice (replace_range xs i j ys) 0 i) (Seq.slice xs 0 i);
    Seq.lemma_eq_intro (Seq.slice (replace_range xs i j ys) j (Seq.length xs))
                       (Seq.slice xs j (Seq.length xs))

(* What a C caller ends up with when it bounds its array at j with
   `array_split`, lets PAL's automatic `array_lend_at`/`array_return_at` hand
   [i, j) to a callee through `a + i`, and joins the suffix back with
   `array_join`. *)
let append_lent_range (#t: Type) (xs: Seq.seq t) (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
                      (ys: Seq.seq t { Seq.length ys == j - i })
  : Lemma (Seq.append (Seq.append (Seq.slice (Seq.slice xs 0 j) 0 i) ys)
                      (Seq.slice xs j (Seq.length xs))
           == replace_range xs i j ys)
          [SMTPat (Seq.append (Seq.append (Seq.slice (Seq.slice xs 0 j) 0 i) ys)
                              (Seq.slice xs j (Seq.length xs)))]
  = Seq.lemma_eq_intro (Seq.append (Seq.append (Seq.slice (Seq.slice xs 0 j) 0 i) ys)
                                   (Seq.slice xs j (Seq.length xs)))
                       (replace_range xs i j ys)

(* Putting back what was lent leaves the sequence unchanged. *)
let replace_range_self (#t: Type) (xs: Seq.seq t) (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
  : Lemma (replace_range xs i j (Seq.slice xs i j) == xs)
  = Seq.lemma_eq_intro (replace_range xs i j (Seq.slice xs i j)) xs

(* Two successive replacements of the same range: the last one wins. *)
let replace_range_twice (#t: Type) (xs: Seq.seq t) (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
                        (ys: Seq.seq t { Seq.length ys == j - i })
                        (zs: Seq.seq t { Seq.length zs == j - i })
  : Lemma (replace_range (replace_range xs i j ys) i j zs == replace_range xs i j zs)
  = Seq.lemma_eq_intro (replace_range (replace_range xs i j ys) i j zs) (replace_range xs i j zs)

(* Replacing a sub-range of a lent range composes into one replacement. *)
let replace_range_nested (#t: Type) (xs: Seq.seq t)
                         (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
                         (ys: Seq.seq t { Seq.length ys == j - i })
                         (k: nat) (l: nat { k <= l /\ l <= j - i })
                         (zs: Seq.seq t { Seq.length zs == l - k })
  : Lemma (replace_range xs i j (replace_range ys k l zs) ==
           replace_range (replace_range xs i j ys) (i + k) (i + l) zs)
  = Seq.lemma_eq_intro (replace_range xs i j (replace_range ys k l zs))
                       (replace_range (replace_range xs i j ys) (i + k) (i + l) zs)

(* ---------------------------------------------------------------------------
   Byte ranges: lend [i, j) out of a mem_pts_to and take it back later

   `mem_hole` is what stays with the owner while [i, j) is lent: the prefix and
   the suffix. It is a plain definition, so a client can unfold it.
   --------------------------------------------------------------------------- *)

let mem_hole (a: ptr) (p: perm) (b: bytes) (i: SZ.t) (j: SZ.t { SZ.v i <= SZ.v j /\ SZ.v j <= len b })
  : slprop
  = mem_pts_to a p (slice b 0 (SZ.v i)) **
    mem_pts_to (a +! j) p (slice b (SZ.v j) (len b))

ghost fn mem_lend (a: ptr) (#p: perm) (#b: bytes)
                  (i: SZ.t) (j: SZ.t { SZ.v i <= SZ.v j /\ SZ.v j <= len b })
  requires mem_pts_to a p b
  ensures  mem_pts_to (a +! i) p (slice b (SZ.v i) (SZ.v j))
  ensures  mem_hole a p b i j
{
  mem_split a #p #b i;
  let k : SZ.t = SZ.sub j i;
  mem_split (a +! i) #p #(slice b (SZ.v i) (len b)) k;
  add_add a i k;
  slice_suffix b (SZ.v i) 0 (SZ.v k);
  slice_suffix b (SZ.v i) (SZ.v k) (len b - SZ.v i);
  rewrite mem_pts_to ((a +! i) +! k) p
            (slice (slice b (SZ.v i) (len b)) (SZ.v k) (len (slice b (SZ.v i) (len b))))
       as mem_pts_to (a +! j) p (slice b (SZ.v j) (len b));
  rewrite mem_pts_to (a +! i) p (slice (slice b (SZ.v i) (len b)) 0 (SZ.v k))
       as mem_pts_to (a +! i) p (slice b (SZ.v i) (SZ.v j));
  fold mem_hole a p b i j;
}

ghost fn mem_restore (a: ptr) (#p: perm) (#b: bytes)
                     (i: SZ.t) (j: SZ.t { SZ.v i <= SZ.v j /\ SZ.v j <= len b })
                     (#c: (c: bytes { len c == SZ.v j - SZ.v i }))
  requires mem_hole a p b i j
  requires mem_pts_to (a +! i) p c
  ensures  mem_pts_to a p (replace_range b (SZ.v i) (SZ.v j) c)
{
  unfold mem_hole a p b i j;
  let k : SZ.t = SZ.sub j i;
  add_add a i k;
  rewrite mem_pts_to (a +! j) p (slice b (SZ.v j) (len b))
       as mem_pts_to ((a +! i) +! k) p (slice b (SZ.v j) (len b));
  mem_join (a +! i) #p #c #(slice b (SZ.v j) (len b)) k;
  mem_join a #p #(slice b 0 (SZ.v i)) #(append c (slice b (SZ.v j) (len b))) i;
  rewrite mem_pts_to a p (append (slice b 0 (SZ.v i)) (append c (slice b (SZ.v j) (len b))))
       as mem_pts_to a p (replace_range b (SZ.v i) (SZ.v j) c);
}

(* ---------------------------------------------------------------------------
   Typed arrays: the same lend/restore over array_pts_to

   Byte offsets are passed in, as in `array_split`, so that the caller
   discharges the size_t multiplication where it is known to fit.
   --------------------------------------------------------------------------- *)

let array_hole (#t: Type0) (t_repr: t -> bytes -> prop) (esize ealign: SZ.t)
               (a: ptr) (p: perm) (xs: Seq.seq t)
               (i: nat) (j: nat { i <= j /\ j <= Seq.length xs }) (oj: SZ.t)
  : slprop
  = array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p (Seq.slice xs 0 i) **
    array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oj) p (Seq.slice xs j (Seq.length xs))

ghost fn array_lend (#t: Type0) (t_repr: t -> bytes -> prop) (a: ptr) (esize ealign: SZ.t)
                    (#p: perm) (#xs: Seq.seq t)
                    (i: SZ.t) (j: SZ.t { SZ.v i <= SZ.v j /\ SZ.v j <= Seq.length xs })
                    (oi: SZ.t { SZ.v oi == SZ.v esize * SZ.v i })
                    (oj: SZ.t { SZ.v oj == SZ.v esize * SZ.v j })
  requires array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p xs
  ensures  array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oi) p
                        (Seq.slice xs (SZ.v i) (SZ.v j))
  ensures  array_hole t_repr esize ealign a p xs (SZ.v i) (SZ.v j) oj
{
  array_split t_repr a esize ealign #p #xs i oi;
  let k : SZ.t = SZ.sub j i;
  FStar.Math.Lemmas.distributivity_sub_right (SZ.v esize) (SZ.v j) (SZ.v i);
  let ok : SZ.t = SZ.sub oj oi;
  array_split t_repr (a +! oi) esize ealign #p
              #(Seq.slice xs (SZ.v i) (Seq.length xs)) k ok;
  add_add a oi ok;
  Seq.slice_slice xs (SZ.v i) (Seq.length xs) 0 (SZ.v k);
  Seq.slice_slice xs (SZ.v i) (Seq.length xs) (SZ.v k) (Seq.length xs - SZ.v i);
  rewrite array_pts_to t_repr (SZ.v esize) (SZ.v ealign) ((a +! oi) +! ok) p
            (Seq.slice (Seq.slice xs (SZ.v i) (Seq.length xs)) (SZ.v k)
                       (Seq.length (Seq.slice xs (SZ.v i) (Seq.length xs))))
       as array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oj) p
            (Seq.slice xs (SZ.v j) (Seq.length xs));
  rewrite array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oi) p
            (Seq.slice (Seq.slice xs (SZ.v i) (Seq.length xs)) 0 (SZ.v k))
       as array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oi) p
            (Seq.slice xs (SZ.v i) (SZ.v j));
  fold array_hole t_repr esize ealign a p xs (SZ.v i) (SZ.v j) oj;
}

ghost fn array_restore (#t: Type0) (t_repr: t -> bytes -> prop) (a: ptr) (esize ealign: SZ.t)
                       (#p: perm) (#xs: Seq.seq t)
                       (i: SZ.t) (j: SZ.t { SZ.v i <= SZ.v j /\ SZ.v j <= Seq.length xs })
                       (oi: SZ.t { SZ.v oi == SZ.v esize * SZ.v i })
                       (oj: SZ.t { SZ.v oj == SZ.v esize * SZ.v j })
                       (#ys: (ys: Seq.seq t { Seq.length ys == SZ.v j - SZ.v i }))
  requires array_hole t_repr esize ealign a p xs (SZ.v i) (SZ.v j) oj
  requires array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oi) p ys
  ensures  array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p
                        (replace_range xs (SZ.v i) (SZ.v j) ys)
{
  unfold array_hole t_repr esize ealign a p xs (SZ.v i) (SZ.v j) oj;
  FStar.Math.Lemmas.distributivity_sub_right (SZ.v esize) (SZ.v j) (SZ.v i);
  let ok : SZ.t = SZ.sub oj oi;
  add_add a oi ok;
  rewrite array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oj) p
            (Seq.slice xs (SZ.v j) (Seq.length xs))
       as array_pts_to t_repr (SZ.v esize) (SZ.v ealign) ((a +! oi) +! ok) p
            (Seq.slice xs (SZ.v j) (Seq.length xs));
  array_join t_repr (a +! oi) esize ealign ok #p #ys #(Seq.slice xs (SZ.v j) (Seq.length xs));
  array_join t_repr a esize ealign oi #p #(Seq.slice xs 0 (SZ.v i))
             #(Seq.append ys (Seq.slice xs (SZ.v j) (Seq.length xs)));
  rewrite array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p
            (Seq.append (Seq.slice xs 0 (SZ.v i))
                        (Seq.append ys (Seq.slice xs (SZ.v j) (Seq.length xs))))
       as array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p
            (replace_range xs (SZ.v i) (SZ.v j) ys);
}

(* The restore that fits PAL's automatic lending at a call through `a + i`: the
   caller bounded its array at j with `array_split`, PAL lent [i, j) out of
   the bounded array and gave it back as `prefix ++ ys`, and this joins the
   suffix on and names the whole as a replacement of [i, j). *)
ghost fn array_restore_lent (#t: Type0) (t_repr: t -> bytes -> prop) (a: ptr) (esize ealign: SZ.t)
                            (#p: perm) (#xs: Seq.seq t)
                            (i: SZ.t) (j: SZ.t { SZ.v i <= SZ.v j /\ SZ.v j <= Seq.length xs })
                            (oj: SZ.t { SZ.v oj == SZ.v esize * SZ.v j })
                            (#pre #ys: Seq.seq t)
  requires array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p (Seq.append pre ys)
  requires array_pts_to t_repr (SZ.v esize) (SZ.v ealign) (a +! oj) p
             (Seq.slice xs (SZ.v j) (Seq.length xs))
  requires pure (pre == Seq.slice xs 0 (SZ.v i) /\ Seq.length ys == SZ.v j - SZ.v i)
  ensures  array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p
             (replace_range xs (SZ.v i) (SZ.v j) ys)
{
  array_join t_repr a esize ealign oj;
  Seq.slice_slice xs 0 (SZ.v j) 0 (SZ.v i);
  append_lent_range xs (SZ.v i) (SZ.v j) ys;
  rewrite array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p
            (Seq.append (Seq.append pre ys) (Seq.slice xs (SZ.v j) (Seq.length xs)))
       as array_pts_to t_repr (SZ.v esize) (SZ.v ealign) a p
            (replace_range xs (SZ.v i) (SZ.v j) ys);
}

(* ---------------------------------------------------------------------------
   Sub-range memcpy / memset

   Copy into, or fill, [i, i + n) of a larger owned destination, reading from
   [k, k + n) of a larger, possibly shared, source. Everything else in both
   ranges is untouched, which is what `replace_range` says.
   --------------------------------------------------------------------------- *)

fn memcpy_at (#p: perm) (#bs #bd: erased bytes)
             (dst: ptr) (i: SZ.t) (src: ptr) (k: SZ.t)
             (n: SZ.t { SZ.v i + SZ.v n <= len bd /\ SZ.v k + SZ.v n <= len bs /\
                       SZ.fits (SZ.v i + SZ.v n) /\ SZ.fits (SZ.v k + SZ.v n) })
  requires  mem_pts_to dst 1.0R bd
  preserves mem_pts_to src p bs
  ensures   mem_pts_to dst 1.0R
              (replace_range bd (SZ.v i) (SZ.v i + SZ.v n)
                             (slice bs (SZ.v k) (SZ.v k + SZ.v n)))
{
  let ie = SZ.add i n;
  let ke = SZ.add k n;
  mem_lend dst #1.0R #bd i ie;
  mem_lend src #p #bs k ke;
  Mach.memcpy (dst +! i) (src +! k) n;
  mem_restore src #p #bs k ke;
  replace_range_self #byte bs (SZ.v k) (SZ.v ke);
  rewrite mem_pts_to src p (replace_range bs (SZ.v k) (SZ.v ke) (slice bs (SZ.v k) (SZ.v ke)))
       as mem_pts_to src p bs;
  mem_restore dst #1.0R #bd i ie;
}

fn memset_zero_at (#bd: erased bytes) (dst: ptr) (i: SZ.t) 
                  (n: SZ.t { SZ.v i + SZ.v n <= len bd /\ SZ.fits (SZ.v i + SZ.v n) })
  requires mem_pts_to dst 1.0R bd
  ensures  mem_pts_to dst 1.0R (replace_range bd (SZ.v i) (SZ.v i + SZ.v n) (zeroed (SZ.v n)))
{
  let ie = SZ.add i n;
  mem_lend dst #1.0R #bd i ie;
  Mach.memset_zero (dst +! i) n;
  mem_restore dst #1.0R #bd i ie;
}

fn memset_fill_at (#bd: erased bytes) (dst: ptr) (i: SZ.t) 
                  (n: SZ.t { SZ.v i + SZ.v n <= len bd /\ SZ.fits (SZ.v i + SZ.v n) }) (c: U8.t)
  requires mem_pts_to dst 1.0R bd
  ensures  mem_pts_to dst 1.0R (replace_range bd (SZ.v i) (SZ.v i + SZ.v n) (filled (SZ.v n) c))
{
  let ie = SZ.add i n;
  mem_lend dst #1.0R #bd i ie;
  Mach.memset_fill (dst +! i) n c;
  mem_restore dst #1.0R #bd i ie;
}

(* ---------------------------------------------------------------------------
   C strings

   Stated over any sequence with a distinguished zero, so the same lemmas serve
   `char` arrays (zero = 0) and the values of raw bytes (zero = Some 0uy).
   `cstr z xs n` says the first zero of `xs` is at index n: `strlen` is n and
   the terminator lies inside the sequence.
   --------------------------------------------------------------------------- *)

let cstr (#t: eqtype) (z: t) (xs: Seq.seq t) (n: nat) : prop =
  n < Seq.length xs /\ Seq.index xs n == z /\
  (forall (k: nat). {:pattern Seq.index xs k} k < n ==> Seq.index xs k =!= z)

let cstr_unique (#t: eqtype) (z: t) (xs: Seq.seq t) (n m: nat)
  : Lemma (requires cstr z xs n /\ cstr z xs m) (ensures n == m)
  = ()

(* Writes strictly after the terminator do not change the string. *)
let cstr_replace_after (#t: eqtype) (z: t) (xs: Seq.seq t) (n: nat)
                       (i: nat) (j: nat { n < i /\ i <= j /\ j <= Seq.length xs })
                       (ys: Seq.seq t { Seq.length ys == j - i })
  : Lemma (requires cstr z xs n) (ensures cstr z (replace_range xs i j ys) n)
  = ()

(* Writing a string into [i, j) of a buffer leaves a string of the same length
   starting at i. *)
let cstr_replace_range (#t: eqtype) (z: t) (xs: Seq.seq t)
                       (i: nat) (j: nat { i <= j /\ j <= Seq.length xs })
                       (ys: Seq.seq t { Seq.length ys == j - i }) (n: nat)
  : Lemma (requires cstr z ys n)
          (ensures  cstr z (Seq.slice (replace_range xs i j ys) i (Seq.length xs)) n)
  = ()

(* Any prefix that still contains the terminator holds the same string, and so
   does any extension. *)
let cstr_slice (#t: eqtype) (z: t) (xs: Seq.seq t) (n: nat) (m: nat { m <= Seq.length xs })
  : Lemma (requires cstr z xs n /\ n < m) (ensures cstr z (Seq.slice xs 0 m) n)
  = ()

let cstr_append (#t: eqtype) (z: t) (xs ys: Seq.seq t) (n: nat)
  : Lemma (requires cstr z xs n) (ensures cstr z (Seq.append xs ys) n)
  = ()

(* The value view of a byte range, for stating `cstr` over raw bytes with
   z = Some 0uy: the terminator is a defined zero whatever its provenance, and
   an uninitialised byte is never a terminator. *)
let byte_values (b: bytes) : s:Seq.seq (option U8.t) { Seq.length s == len b } =
  Seq.init (len b) (fun i -> (get b i).value)

let byte_values_strip_prov (b: bytes)
  : Lemma (byte_values (strip_prov b) == byte_values b)
  = Seq.lemma_eq_intro (byte_values (strip_prov b)) (byte_values b)

(* ---------------------------------------------------------------------------
   Byte contents equal modulo provenance

   A byte comparison (`memcmp`, `strcmp`, a hand-written loop) observes values
   only, and only defined ones: two ranges compare equal exactly when both are
   fully initialised and agree after `strip_prov`. Stating it once here keeps
   comparison contracts from promising anything about uninitialised bytes.
   --------------------------------------------------------------------------- *)

let same_init (b1 b2: bytes) : prop =
  len b1 == len b2 /\ initialized b1 /\ initialized b2 /\ strip_prov b1 == strip_prov b2

let same_init_values (b1 b2: bytes)
  : Lemma (same_init b1 b2 <==>
           (len b1 == len b2 /\ initialized b1 /\ initialized b2 /\
            byte_values b1 == byte_values b2))
  = if len b1 = len b2 then begin
      introduce byte_values b1 == byte_values b2 ==> strip_prov b1 == strip_prov b2
      with begin
        let aux (i: nat { i < len b1 }) : Lemma (get (strip_prov b1) i == get (strip_prov b2) i)
          = assert (Seq.index (byte_values b1) i == Seq.index (byte_values b2) i)
        in
        Classical.forall_intro aux;
        bytes_ext (strip_prov b1) (strip_prov b2)
      end;
      introduce strip_prov b1 == strip_prov b2 ==> byte_values b1 == byte_values b2
      with begin
        byte_values_strip_prov b1;
        byte_values_strip_prov b2
      end
    end

let same_init_refl (b: bytes)
  : Lemma (requires initialized b) (ensures same_init b b)
  = ()

let same_init_sym (b1 b2: bytes)
  : Lemma (requires same_init b1 b2) (ensures same_init b2 b1)
  = ()

let same_init_trans (b1 b2 b3: bytes)
  : Lemma (requires same_init b1 b2 /\ same_init b2 b3) (ensures same_init b1 b3)
  = ()

let same_init_slice (b1 b2: bytes) (i: nat) (j: nat { i <= j /\ j <= len b1 })
  : Lemma (requires same_init b1 b2) (ensures same_init (slice b1 i j) (slice b2 i j))
  = let aux (k: nat { k < j - i })
      : Lemma (get (strip_prov (slice b1 i j)) k == get (strip_prov (slice b2 i j)) k)
      = assert (get (strip_prov b1) (i + k) == get (strip_prov b2) (i + k))
    in
    Classical.forall_intro aux;
    bytes_ext (strip_prov (slice b1 i j)) (strip_prov (slice b2 i j))

let same_init_append (a1 a2 b1 b2: bytes)
  : Lemma (requires same_init a1 b1 /\ same_init a2 b2)
          (ensures  same_init (append a1 a2) (append b1 b2))
  = let aux (k: nat { k < len a1 + len a2 })
      : Lemma (get (strip_prov (append a1 a2)) k == get (strip_prov (append b1 b2)) k)
      = if k < len a1 then assert (get (strip_prov a1) k == get (strip_prov b1) k)
        else assert (get (strip_prov a2) (k - len a1) == get (strip_prov b2) (k - len a1))
    in
    Classical.forall_intro aux;
    bytes_ext (strip_prov (append a1 a2)) (strip_prov (append b1 b2))

(* Bytes with no provenance -- anything an integer store wrote -- compare equal
   exactly when they are equal. *)
let same_init_no_prov (b1 b2: bytes)
  : Lemma (requires no_prov b1 /\ no_prov b2 /\ same_init b1 b2) (ensures b1 == b2)
  = let aux (k: nat { k < len b1 }) : Lemma (get b1 k == get b2 k)
      = assert (get (strip_prov b1) k == get (strip_prov b2) k)
    in
    Classical.forall_intro aux;
    bytes_ext b1 b2
