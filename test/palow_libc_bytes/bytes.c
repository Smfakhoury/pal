#include <stdint.h>
#include <string.h>

/* Clients of the PAL_LIBC_BYTES mem* contracts (bytes model). */

/* The bytes memset and memcpy contracts are implementable on PAL's machine
   model (Pulse.Lib.C.Palow.Machine): proofs of them from machine fills and
   copies. */
_include_pulse(LibcMemImpl,
  open Pulse
  open Pulse.Lib.C.Palow
  open Pulse.Lib.C.Palow.Ptr
  open Pulse.Lib.C.Palow.Bytes
  module SZ = FStar.SizeT

  fn memset_bytes (s: ptr) (c: FStar.Int32.t) (n: SZ.t) (#b: erased bytes)
    requires mem_pts_to s 1.0R b ** pure (len b == SZ.v n)
    returns r: ptr
    ensures mem_pts_to s 1.0R (filled (SZ.v n) (FStar.Int.Cast.int32_to_uint8 c)) ** pure (r == s)
  {
    Pulse.Lib.C.Palow.Machine.memset_fill s n (FStar.Int.Cast.int32_to_uint8 c);
    s
  }

  (* The cut is a runtime argument only because the machine copy needs its
     length; memcpy itself does not take it. *)
  fn memcpy_bytes (dst: ptr) (src: ptr) (n: SZ.t) (cut: SZ.t)
                  (#lp #rp: perm) (#left #right #bd: erased bytes)
    requires LibcMem.source src cut lp rp left right ** mem_pts_to dst 1.0R bd
    requires pure (len left + len right == SZ.v n /\ len bd == SZ.v n)
    returns r: ptr
    ensures LibcMem.source src cut lp rp left right ** mem_pts_to dst 1.0R (append left right)
    ensures pure (r == dst)
  {
    unfold (LibcMem.source src cut lp rp left right);
    mem_split dst cut;
    Pulse.Lib.C.Palow.Machine.memcpy dst src cut;
    Pulse.Lib.C.Palow.Machine.memcpy (dst +! cut) (src +! cut) (SZ.sub n cut);
    mem_join dst cut;
    fold (LibcMem.source src cut lp rp left right);
    dst
  }
)

/* memcmp (bytes): memcached-theirs cache.c compares two owned byte ranges and
   relies on "same initialised bytes ==> 0" (Helpers_Libc.same_init_bytes). */
_ghost_arg(libc_bytes ba)
_ghost_arg(libc_bytes bb)
_preserves(_inline_pulse(mem_pts_to $(a) 1.0R $(ba) ** mem_pts_to $(b) 0.5R $(bb)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(ba) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bb) == FStar.SizeT.v $(n))))
_requires(_inline_pulse(pure (LibcMem.same_init_bytes $(ba) $(bb))))
_ensures(return == 0)
int same_bytes_cmp(_plain const void *a, _plain const void *b, size_t n)
{
  _ghost_stmt(LibcMem.same_init_strip $(ba) $(bb));
  return memcmp(a, b, n);
}

/* memcmp (bytes): memcached-arithmetic's equality use, both sides initialised. */
_ghost_arg(libc_bytes ba)
_ghost_arg(libc_bytes bb)
_preserves(_inline_pulse(mem_pts_to $(a) 1.0R $(ba) ** mem_pts_to $(b) 1.0R $(bb)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(ba) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bb) == FStar.SizeT.v $(n))))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.initialized $(ba) /\ Pulse.Lib.C.Palow.Bytes.initialized $(bb))))
_ensures(_inline_pulse(pure (~(FStar.Int32.v $(return) == 0) <==> (Pulse.Lib.C.Palow.Bytes.strip_prov $(ba) == Pulse.Lib.C.Palow.Bytes.strip_prov $(bb)))))
int bytes_equal(_plain const void *a, _plain const void *b, size_t n)
{
  return memcmp(a, b, n) == 0;
}


/* memset (bytes): memcached-theirs slabs.c zeroes a fresh slab page of len
   uninitialised bytes, memset(ptr, 0, (size_t)len); the zero-only variant's
   postcondition `zeroed n` follows with LibcMem.filled_zero. */
_ghost_arg(libc_bytes b)
_requires(_inline_pulse(mem_pts_to $(page) 1.0R $(b)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(b) == FStar.SizeT.v $(len))))
_ensures(_inline_pulse(mem_pts_to $(page) 1.0R (Pulse.Lib.C.Palow.Bytes.zeroed (FStar.SizeT.v $(len)))))
void zero_page(_plain void *page, size_t len)
{
  memset(page, 0, len);
  _ghost_stmt(LibcMem.filled_zero (FStar.SizeT.v $(len)));
}


/* memcpy (bytes), memcached-theirs whole-object form: n bytes at src (any
   fraction, any contents, e.g. an item header with pointers) copied over n
   owned bytes at dst. */
_ghost_arg(libc_bytes bs)
_ghost_arg(libc_bytes bd)
_ghost_arg(libc_perm p)
_requires(_inline_pulse(mem_pts_to $(src) $(p) $(bs) ** mem_pts_to $(dst) 1.0R $(bd)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(bs) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bd) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(mem_pts_to $(src) $(p) $(bs) ** mem_pts_to $(dst) 1.0R $(bs)))
void copy_whole(_plain void *dst, _plain const void *src, size_t n)
{
  _ghost_stmt(LibcMem.prepare_full $(src) $(n));
  memcpy(dst, src, n);
  _ghost_stmt(LibcMem.restore_full $(src) $(n));
}

/* memcpy (bytes), memcached-arithmetic split-source form: the value bytes of
   an item come from two separately held pieces. */
_ghost_arg(size_t cut)
_ghost_arg(libc_perm lp)
_ghost_arg(libc_perm rp)
_ghost_arg(libc_bytes l)
_ghost_arg(libc_bytes r)
_ghost_arg(libc_bytes bd)
_requires(_inline_pulse(LibcMem.source $(src) $(cut) $(lp) $(rp) $(l) $(r) ** mem_pts_to $(dst) 1.0R $(bd)))
_requires(_inline_pulse(pure (Pulse.Lib.C.Palow.Bytes.len $(l) + Pulse.Lib.C.Palow.Bytes.len $(r) == FStar.SizeT.v $(n) /\ Pulse.Lib.C.Palow.Bytes.len $(bd) == FStar.SizeT.v $(n))))
_ensures(_inline_pulse(LibcMem.source $(src) $(cut) $(lp) $(rp) $(l) $(r) ** mem_pts_to $(dst) 1.0R (Pulse.Lib.C.Palow.Bytes.append $(l) $(r))))
_ensures(return == dst)
void *copy_split(_plain void *dst, _plain const void *src, size_t n)
{
  return memcpy(dst, src, n);
}


/* memmove (bytes, overlapping): memcached conn_shrink/try_read_network buffer
   compaction, memmove(c->rbuf, c->rcurr, c->rbytes) with rcurr = rbuf + off. */
_ghost_arg(libc_bytes b)
_requires(_inline_pulse(mem_pts_to $(rbuf) 1.0R $(b)))
_requires(_inline_pulse(pure (LibcMem.move_ok $(rbuf) $(rbuf) $(rcurr) 0sz $(off) $(rbytes) $(b))))
_ensures(_inline_pulse(mem_pts_to $(rbuf) 1.0R
  (LibcMem.moved $(b) 0 (FStar.SizeT.v $(off)) (FStar.SizeT.v $(rbytes)))))
void compact(_plain void *rbuf, _plain const void *rcurr, size_t off, size_t rbytes)
{
  _ghost_stmt($witness (hide ($(rbuf), 0sz, $(off), reveal $(b))));
  memmove(rbuf, rcurr, rbytes);
}
