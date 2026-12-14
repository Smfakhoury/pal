/* Tier 3 trusted glibc declarations (inside #ifdef C2PULSE). */
PL_STRDUP_CONTRACT(s)
extern _allocated _nullable _array char *strdup(_array const char *s);
PL_STRNDUP_CONTRACT(s, n)
extern _allocated _nullable _array char *strndup(_array const char *s, size_t n);
PL_REALLOC_CONTRACT(ptr, size)
extern void *realloc(_plain void *ptr, size_t size);
PL_REALLOCARRAY_CONTRACT(ptr, nmemb, size)
extern void *reallocarray(_plain void *ptr, size_t nmemb, size_t size);
PL_ALIGNED_ALLOC_CONTRACT(alignment, size)
extern void *aligned_alloc(size_t alignment, size_t size);
