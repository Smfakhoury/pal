#include <errno.h>
#include <unistd.h>

/* Negative control: write may set errno (POSIX), so the model leaves errno's
   value unknown after the call. Claiming it unchanged must be refused. */
long write_keeps_errno(int fd, _array const char *buf, size_t n)
  _requires(n <= buf._length && n <= SSIZE_MAX)
  _requires(_live(errno))
  _ensures(_live(errno))
  _ensures(errno == _old(errno))
{
  return write(fd, buf, n);
}
