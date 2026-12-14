#include "pal.h"
#include <stdint.h>
#include <stddef.h>

// Lending a bounded sub-range [i, j) of an array to a callee through `a + i`.
// PAL's automatic `array_lend_at` hands the callee everything from `a + i` on,
// so the caller first bounds its array at j with `array_split` and joins the
// suffix back with `Pulse.Lib.C.Palow.Std.array_restore_lent`, which names the
// result as `replace_range xs i j ys`: the frame (everything outside [i, j) is
// unchanged) is then stated once, by the postcondition's shape.

void fill(_plain _array uint32_t *b, size_t n, uint32_t v)
  _requires(_inline_pulse(
    array_pts_to uint32_t_repr 4 (SizeT.v uint32_t_alignof) $(b) 1.0R $`xs **
    pure (SizeT.v $(n) == Seq.length $`xs)))
  _ensures(_inline_pulse(exists* ys.
    array_pts_to uint32_t_repr 4 (SizeT.v uint32_t_alignof) $(b) 1.0R ys **
    pure (Seq.length ys == SizeT.v $(n)
          /\ (forall (k: nat). k < SizeT.v $(n) ==> Seq.index ys k == $(v)))));

void fill_range(_plain _array uint32_t *a, size_t i, size_t j, size_t n, uint32_t v)
  _requires(_inline_pulse(
    array_pts_to uint32_t_repr 4 (SizeT.v uint32_t_alignof) $(a) 1.0R $`xs **
    pure (SizeT.v $(n) == Seq.length $`xs /\ SizeT.v $(i) <= SizeT.v $(j)
          /\ SizeT.v $(j) <= SizeT.v $(n) /\ SizeT.fits (4 * SizeT.v $(n)))))
  _ensures(_inline_pulse(
    exists* (ys: Seq.seq UInt32.t).
      array_pts_to uint32_t_repr 4 (SizeT.v uint32_t_alignof) $(a) 1.0R
        (Pulse.Lib.C.Palow.Std.replace_range $`xs (SizeT.v $(i)) (SizeT.v $(j)) ys) **
      pure (Seq.length ys == SizeT.v $(j) - SizeT.v $(i)
            /\ (forall (k: nat). k < Seq.length ys ==> Seq.index ys k == $(v)))))
{
  _ghost_stmt(array_fits uint32_t_repr $(a) 4sz uint32_t_alignof);
  _ghost_stmt(array_split uint32_t_repr $(a) 4sz uint32_t_alignof
                $(j) (SizeT.mul 4sz $(j)));
  fill(a + i, j - i, v);
  _ghost_stmt(Pulse.Lib.C.Palow.Std.array_restore_lent uint32_t_repr $(a) 4sz uint32_t_alignof
                $(i) $(j) (SizeT.mul 4sz $(j)));
}
