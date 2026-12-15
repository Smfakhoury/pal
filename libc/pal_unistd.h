/* File descriptors (POSIX read, write, open, close, chdir, fstat).

   Each function that POSIX allows to modify errno takes and returns
   `_live(errno)` with its value havocked (nothing is promised about it, in
   particular not that it is unchanged); where POSIX says failure comes "with
   errno set to indicate the error", `failure ==> errno != 0` is stated
   (error numbers are positive and no function sets errno to 0).

   fd validity is not required: an invalid fd is an EBADF error, not UB.
   Buffers are `_array void *`, i.e. initialised unsigned char. */
#include <fcntl.h>
#include <limits.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

/* Reads at most nbyte bytes into buf; returns their number (0 at end of
   file) or -1. Bytes of buf at and beyond nbyte are untouched; which of
   buf[0..nbyte) were written is not promised. nbyte > SSIZE_MAX is
   excluded: POSIX leaves that result implementation-defined. */
_requires(nbyte <= buf._length && nbyte <= SSIZE_MAX)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == -1 || (return >= 0 && return <= nbyte))
_ensures(return == -1 ==> errno != 0)
_ensures(buf._length == _old(buf._length))
_ensures(_forall(size_t k, nbyte <= k && k < buf._length ==>
         ((unsigned char *)buf)[k] == _old(((unsigned char *)buf)[k])))
extern ssize_t read(int fd, _array void *buf, size_t nbyte);

/* Reads buf[0..nbyte); returns the number of bytes written, at most nbyte,
   or -1. nbyte <= SSIZE_MAX as for read. */
_requires(nbyte <= buf._length && nbyte <= SSIZE_MAX)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == -1 || (return >= 0 && return <= nbyte))
_ensures(return == -1 ==> errno != 0)
extern ssize_t write(int fd, _array const void *buf, size_t nbyte);

/* path is a string; returns a new descriptor or -1. The variadic mode
   (O_CREAT / O_TMPFILE) is dropped by PAL and not seen by the contract. */
_requires(_exists(size_t i, i < path._length && path[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return >= -1)
_ensures(return == -1 ==> errno != 0)
extern int open(_array const char *path, int oflag, ...);

_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == 0 || return == -1)
_ensures(return == -1 ==> errno != 0)
extern int close(int fd);

_requires(_exists(size_t i, i < path._length && path[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == 0 || return == -1)
_ensures(return == -1 ==> errno != 0)
extern int chdir(_array const char *path);

/* 0 (buf filled) or -1. st_size is promised non-negative only for a regular
   file: for most other file types POSIX leaves it unspecified. buf must
   be initialised by the caller: on failure glibc does not write it, so an
   `_out` contract would claim bytes that were never stored. */
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == 0 || return == -1)
_ensures(return == 0 && S_ISREG(buf->st_mode) ==> buf->st_size >= 0)
_ensures(return == -1 ==> errno != 0)
extern int fstat(int fd, struct stat *buf);
