/* <stdio.h> (C11 7.21, POSIX). errno as in pal_unistd.h.

   FILE * is an opaque handle (`_plain`: no ownership); that the stream is
   open is an unchecked caller obligation. Format strings are strings; PAL
   drops the variadic arguments, so format/argument agreement is an
   unchecked caller obligation too. */
#include <stdio.h>

/* C11 7.21.6.5: writes at most n bytes (the NUL included) to s; if n > 0 the
   output is NUL-terminated (at s[r] if it fits, else at s[n-1]). Returns the
   would-be length r or a negative value. Bytes at and beyond n are
   untouched. s[0..r) may contain NULs (%c with 0), so nothing is said about
   it. */
_requires(n <= s._length)
_requires(_exists(size_t i, i < format._length && format[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(s._length == _old(s._length))
_ensures(_forall(size_t k, n <= k && k < s._length ==> s[k] == _old(s[k])))
_ensures(return >= 0 && return < n ==> s[return] == 0)
_ensures(return >= 0 && n > 0 && return >= n ==> s[n - 1] == 0)
_ensures(return < 0 ==> errno != 0)
extern int snprintf(_array char *s, size_t n, _array const char *format, ...);

_requires(_exists(size_t i, i < format._length && format[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return < 0 ==> errno != 0)
extern int fprintf(_plain FILE *stream, _array const char *format, ...);

_requires(_exists(size_t i, i < s._length && s[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return >= 0 || return == EOF)
_ensures(return == EOF ==> errno != 0)
extern int fputs(_array const char *s, _plain FILE *stream);

/* Reads size * nmemb bytes of ptr; returns the number of elements written. */
_requires(size * nmemb <= ptr._length)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return <= nmemb)
extern size_t fwrite(_array const void *ptr, size_t size, size_t nmemb, _plain FILE *stream);

/* Reads at most n-1 chars into s and NUL-terminates; returns s, or NULL (end
   of file with nothing read, or a read error with s indeterminate). Bytes
   at and beyond n are untouched. */
_requires(n > 0 && n <= s._length)
_requires(_live(errno))
_ensures(_live(errno))
_ensures(s._length == _old(s._length))
_ensures(_forall(size_t k, n <= k && k < s._length ==> s[k] == _old(s[k])))
_ensures(return == NULL || return == s)
_ensures(return != NULL ==> _exists(size_t i, i < n && s[i] == 0))
extern _plain char *fgets(_array char *s, int n, _plain FILE *stream);

/* C allows s == NULL; PAL cannot pass NULL to a `_nullable _array`
   parameter, so s is a non-null string here (only restricts callers). */
_requires(_exists(size_t i, i < s._length && s[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
extern void perror(_array const char *s);

/* A stream or NULL. POSIX sets errno on NULL; that is not stated, because
   PAL mis-scopes an ensures that mentions both a `_nullable` return and
   errno ("Identifier not found: gval___pal_errno'"). */
_requires(_exists(size_t i, i < filename._length && filename[i] == 0))
_requires(_exists(size_t i, i < mode._length && mode[i] == 0))
_requires(_live(errno))
_ensures(_live(errno))
extern _nullable _plain FILE *fopen(_array const char *filename, _array const char *mode);

/* 0 or EOF; the stream is closed either way. */
_requires(_live(errno))
_ensures(_live(errno))
_ensures(return == 0 || return == EOF)
_ensures(return == EOF ==> errno != 0)
extern int fclose(_plain FILE *stream);

_requires(_live(errno))
_ensures(_live(errno))
_ensures(return >= -1)
_ensures(return == -1 ==> errno != 0)
extern int fileno(_plain FILE *stream);
