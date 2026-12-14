/* Tier 1 trusted glibc declarations (inside #ifdef C2PULSE). */
PL_STRLEN_CONTRACT(s)
extern size_t strlen(_array const char *s);
PL_MEMCHR_CONTRACT(s, c, n)
extern void *memchr(_array const void *s, int c, size_t n);
PL_MEMCMP_SELECTED_CONTRACT(s1, s2, n)
extern int memcmp(PL_MEM_VIEW const void *s1, PL_MEM_VIEW const void *s2, size_t n);
PL_STRNLEN_CONTRACT(s, n)
extern size_t strnlen(_array const char *s, size_t n);
PL_STRCMP_CONTRACT(s1, s2)
extern int strcmp(_array const char *s1, _array const char *s2);
PL_STRNCMP_CONTRACT(s1, s2, n)
extern int strncmp(_array const char *s1, _array const char *s2, size_t n);
PL_STRCHR_CONTRACT(s, c)
extern char *strchr(_array const char *s, int c);
PL_STRRCHR_CONTRACT(s, c)
extern char *strrchr(_array const char *s, int c);
PL_MEMSET_SELECTED_CONTRACT(s, c, n)
extern void *memset(PL_MEM_VIEW void *s, int c, size_t n);
PL_MEMCPY_SELECTED_CONTRACT(dest, src, n)
extern void *memcpy(PL_MEM_VIEW void *restrict dest, PL_MEM_VIEW const void *restrict src, size_t n);
PL_MEMMOVE_SELECTED_CONTRACT(dest, src, n)
extern void *memmove(PL_MEM_VIEW void *dest, PL_MEM_VIEW const void *src, size_t n);
