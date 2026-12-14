/* Sockets (POSIX socket, recv, send). errno as in pal_unistd.h. */
#include <sys/socket.h>
#include <sys/types.h>

_requires(_live(errno))
_ensures(_live(errno))
_ensures(return >= -1)
_ensures(return == -1 ==> errno != 0)
extern int socket(int domain, int type, int protocol);

/* As read. MSG_TRUNC is excluded: on a datagram socket it makes recv return
   the real datagram length, which can exceed len. */
_requires(len <= buf._length)
_requires((flags & MSG_TRUNC) == 0)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == -1 || (return >= 0 && return <= len))
_ensures(return == -1 ==> errno != 0)
_ensures(buf._length == _old(buf._length))
_ensures(_forall(size_t k, len <= k && k < buf._length ==>
         ((unsigned char *)buf)[k] == _old(((unsigned char *)buf)[k])))
extern ssize_t recv(int sockfd, _array void *buf, size_t len, int flags);

/* As write. */
_requires(len <= buf._length)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == -1 || (return >= 0 && return <= len))
_ensures(return == -1 ==> errno != 0)
extern ssize_t send(int sockfd, _array const void *buf, size_t len, int flags);
