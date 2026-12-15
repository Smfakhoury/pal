#include <errno.h>
#include <fcntl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

/* Clients of the file-descriptor contracts. */

/* Read into a prefix of the caller's buffer, use the bytes read, and rely
   on the tail being untouched. */
long read_last(int fd, _array unsigned char *buf, size_t cap)
  _requires(cap <= buf._length && cap < buf._length && cap <= SSIZE_MAX)
  _ensures(buf[cap] == _old(buf[cap]))
  _ensures(return >= -1 && return <= 255)
{
  ssize_t r = read(fd, buf, cap);
  if (r <= 0)
    return r < 0 ? -1 : 0;
  return buf[r - 1];
}

/* The classic write-all loop over a shrinking suffix (memcached's
   logger/thread write pattern). */
int write_all(int fd, _array const char *buf, size_t n)
  _requires(n <= buf._length && n <= SSIZE_MAX)
  _ensures(return == 0 || return == -1)
{
  size_t off = 0;
  while (off < n)
    _invariant(off <= n && n <= buf._length && n <= SSIZE_MAX)
    _invariant(_live(errno))
  {
    ssize_t w = write(fd, buf + off, n - off);
    if (w < 0)
      return -1;
    off += (size_t)w;
  }
  return 0;
}

/* recv/send on a connected socket: echo once. The MSG_TRUNC exclusion is
   passed on to the caller (Z3 does not evaluate `0 & MSG_TRUNC`). */
long echo_once(int s, _array char *buf, size_t cap, int flags)
  _requires(cap <= buf._length)
  _requires((flags & MSG_TRUNC) == 0)
  _ensures(return >= -1)
{
  ssize_t r = recv(s, buf, cap, flags);
  if (r <= 0)
    return r;
  return send(s, buf, (size_t)r, 0);
}

/* open/close with O_CREAT's variadic mode (dropped by PAL). Paths are
   parameters: PAL admits string literals with an `assume val`, which the
   gate rejects. */
int touch(_array const char *path)
  _requires(_exists(size_t i, i < path._length && path[i] == 0))
  _ensures(return == 0 || return == -1)
{
  int fd = open(path, O_WRONLY | O_CREAT, 0644);
  if (fd < 0)
    return -1;
  return close(fd);
}

/* daemonize(): fd = open("/dev/null", O_RDWR). */
int devnull(_array const char *path)
  _requires(_exists(size_t i, i < path._length && path[i] == 0))
  _ensures(return >= -1)
{
  return open(path, O_RDWR);
}

int make_socket(void)
  _ensures(return >= -1)
{
  return socket(AF_INET, SOCK_STREAM, 0);
}

int to_root(_array const char *root)
  _requires(_exists(size_t i, i < root._length && root[i] == 0))
  _ensures(return == 0 || return == -1)
{
  return chdir(root);
}

/* fstat: a regular file's size is usable as a non-negative length. */
long file_size(int fd, struct stat *st)
  _ensures(return >= -1)
{
  if (fstat(fd, st) != 0 || !S_ISREG(st->st_mode))
    return -1;
  return st->st_size;
}

/* errno: the failure link turns a -1 into a nonzero error
   number for the caller (memcached-style `return errno` on failure). */
int close_status(int fd)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(return == 0 || (return == errno && errno != 0))
{
  if (close(fd) == 0)
    return 0;
  return errno;
}

/* errno is havocked: a caller can reset and re-test it after the call. */
long write_clear_errno(int fd, _array const char *buf, size_t n)
  _requires(n <= buf._length && n <= SSIZE_MAX)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(errno == 0)
{
  ssize_t w = write(fd, buf, n);
  errno = 0;
  return w;
}
