/* <ctype.h> in the "C" locale (C11 7.4).

   Trusted: the program stays in the "C" locale (never switches LC_CTYPE with
   setlocale/uselocale), and glibc's EOF is -1. The argument must be EOF or
   representable as unsigned char (C11 7.4p1). Each is* returns nonzero iff c
   is in the class (7.4.1p1); the classes are the "C"-locale ones.

   __NO_CTYPE makes <ctype.h> declare these as functions instead of macros
   that index the __ctype_b_loc() table, which PAL cannot model. */
#define __NO_CTYPE 1

_let(bool libc_ctype_arg(int c), c == -1 || (0 <= c && c <= 255))
_let(bool libc_isdigit(int c), '0' <= c && c <= '9')
_let(bool libc_isspace(int c), c == ' ' || ('\t' <= c && c <= '\r'))
_let(bool libc_isupper(int c), 'A' <= c && c <= 'Z')
_let(bool libc_islower(int c), 'a' <= c && c <= 'z')
_let(bool libc_isalpha(int c), libc_isupper(c) || libc_islower(c))
_let(bool libc_isalnum(int c), libc_isalpha(c) || libc_isdigit(c))
_let(bool libc_isxdigit(int c), libc_isdigit(c) || ('A' <= c && c <= 'F') || ('a' <= c && c <= 'f'))
_let(bool libc_isprint(int c), 0x20 <= c && c <= 0x7e)

_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isdigit(c))
extern int isdigit(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isspace(c))
extern int isspace(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isalpha(c))
extern int isalpha(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isalnum(c))
extern int isalnum(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isxdigit(c))
extern int isxdigit(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isupper(c))
extern int isupper(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_islower(c))
extern int islower(int c);
_requires(libc_ctype_arg(c)) _ensures((return != 0) == libc_isprint(c))
extern int isprint(int c);

/* C11 7.4.2: map a letter to the other case (C locale: +-32); every other
   argument, EOF included, is returned unchanged. */
_requires(libc_ctype_arg(c))
_ensures(libc_isupper(c) ==> return == c + 32)
_ensures(!libc_isupper(c) ==> return == c)
extern int tolower(int c);
_requires(libc_ctype_arg(c))
_ensures(libc_islower(c) ==> return == c - 32)
_ensures(!libc_islower(c) ==> return == c)
extern int toupper(int c);
