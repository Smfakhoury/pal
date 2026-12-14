# Canonical libc contracts for PAL

`pal_libc.h` gives one trusted PAL contract per common glibc function, so that
verified clients share a single model instead of each redeclaring its own.
Force-include it into every translation unit:

```
pal --include libc/pal_libc.h -I libc foo.c
cc  --include libc/pal_libc.h -I libc -c foo.c   # plain build: only macros
```

Under `C2PULSE` the headers redeclare each glibc function with its
`PL_<FN>_CONTRACT` (a bodiless annotated declaration, i.e. a trusted
assumption). For an ordinary compiler they only define the contract macros.

| Tier | Contracts / models | Functions |
|------|--------------------|-----------|
| 1 bytes | `contracts/t1.h`, `models/t1.h` | `strlen strnlen strcmp strncmp strchr strrchr memchr memcmp memset memcpy memmove` |
| 2 parsing | `contracts/t2.h`, `models/t2.h` | `errno` / `__errno_location`, `isdigit isspace isalpha isalnum isxdigit isupper islower isprint tolower toupper`, `strtoul strtoull strtol strtoll atoi` |
| 3 allocation | `contracts/t3.h`, `models/t3.h` | `strdup strndup realloc reallocarray aligned_alloc` |
| 4 OS boundary | `contracts/t4.h`, `models/t4.h` | `pthread_mutex_{init,destroy,lock,trylock,unlock}`, `read write recv send open close socket chdir fstat`, `snprintf fprintf fputs fwrite fgets perror fopen fclose fileno`, `exit abort raise`, `gettimeofday clock_gettime time`, `pthread_join pthread_key_create pthread_setspecific pthread_setname_np` |

Tier 1 offers byte-level (`_BYTES`) and selected-type (`_SELECTED`) variants of
`mem*`. Contracts are no stronger than ISO C / POSIX.

## Trusted assumptions

- **errno** is modelled as a single mutable global: under `C2PULSE`,
  `models/t2.h` redefines `errno` as `__pal_errno`, owned via
  `PL_ERRNO_LIVE()` = `_live(errno)`. This is sound per thread; each thread
  entry point must assume that ownership and never hand it to another thread.
  Functions that POSIX allows to modify errno take and return the cell
  without promising it is unchanged (`test/palow_libc_errno_bad` checks this).
- The "C" locale throughout (no `setlocale` / `uselocale`).
- LP64, glibc `EOF == -1`, ctype called as functions (`__NO_CTYPE`).
- Data-race freedom for data protected by mutexes: lock/unlock transfer no
  ownership; `PL_T4.held` only records the capability to unlock.

## Provenance and validation

These headers come from `pal-libc`, which also has verified reference
implementations (`pl_<fn>`) and conformance tests checking every contract
against glibc on Linux. Comments mentioning `docs/`, `src/` or
`tests/conformance/` refer to that repository, which is not yet public. In this
repository the headers are exercised by `test/palow_libc*`.

## Known PAL limitations

- `*__errno_location() = v` is rejected (computed-pointer store); write `errno`.
- String literals and ownership of returned `_allocated` arrays are limited.
- `free` on `void*` is not modelled.
- An `_ensures` that mentions both a nullable return and `errno` fails with
  "identifier not found" (affects `fopen`).
- Translating `test/palow_libc_t2` or `test/palow_libc_t3` together with another
  client in one PAL run reports "incompatible C declarations for
  `pal_c_assert_enabled`", so those clients have separate test directories.
