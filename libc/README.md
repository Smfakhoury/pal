# Trusted libc contracts for PAL

`pal_libc.h` declares common glibc functions with PAL contracts, so verified
clients share one model instead of each redeclaring its own. Force-include it
into every translation unit:

```
pal --include libc/pal_libc.h -I libc foo.c
```

A declaration with a contract and no body is a trusted assumption. Everything
is under `#ifdef C2PULSE`, so a plain compiler sees only `pal.h`.

| File | Functions |
|------|-----------|
| `pal_errno.h` | `errno` (as a PAL global), `__errno_location` |
| `pal_string.h` | `strlen strnlen strcmp strncmp strchr strrchr memchr memcmp memset memcpy memmove` |
| `pal_ctype.h` | `isdigit isspace isalpha isalnum isxdigit isupper islower isprint tolower toupper` |
| `pal_stdlib.h` | `strtoul strtoull strtol strtoll atoi realloc reallocarray aligned_alloc exit abort` |
| `pal_unistd.h` | `read write open close chdir fstat` |
| `pal_socket.h` | `socket recv send` |
| `pal_stdio.h` | `snprintf fprintf fputs fwrite fgets perror fopen fclose fileno` |
| `pal_time.h` | `gettimeofday clock_gettime time` |
| `pal_signal.h` | `raise` |

`malloc`, `calloc` and `free` are PAL primitives and are not redeclared.

`memcmp`, `memset`, `memcpy` and `memmove` have two models, chosen per
project: by default the objects are arrays of initialised `unsigned char`;
with `-DPAL_LIBC_BYTES` they are raw bytes (`mem_pts_to`), so they can be of
any type, hold pointers (copied with provenance) or be uninitialised.

Contracts are no stronger than ISO C / POSIX, except where an assumption
below says otherwise, and cite the clause they come from.

## Clause provenance (`spec_db.json`)

`spec_db.json` maps every contract line to the standard clause it restates
(C11 by clause, quoted from N1570; POSIX.1-2017 or POSIX.1-2024 by page and
section). Each clause also records:

- `basis`:
  - `standard`: restates the clause;
  - `caller-restriction`: a stronger precondition, e.g. non-null `endptr`,
    `size > 0`, `nbyte <= SSIZE_MAX`;
  - `footprint`: `_live(errno)` only;
  - `weaker`: states less than the clause;
  - `platform`: relies on an assumption;
  - `not-modeled`: no annotation, with a note on what is lost, e.g. the
    bytes `read` returns or `ENOMEM` from `realloc`.
- `witnesses`: verified tests that call the function and rely on the
  clause. Tests such as `strlen_ab`, `strtol_neg`, `strtoul_minus_one`,
  `strtol_empty` and `atoi_42` pin a concrete result, so a contract that
  dropped the clause would make them fail.

```
python3 libc/check_spec_db.py                  # DB <-> headers <-> tests
python3 libc/check_spec_db.py --texts DIR      # also match each quote
```

The checker fails if any annotation has no cited clause, a listed annotation
is not in the header, a clause has neither a witness nor a `not-modeled`
note, or a witness does not call the function. `--texts` expects plain text
of N1570 (`c11.txt`) and the POSIX pages (`p_<fn>.txt`, `b_<header>.txt`,
`p24_<fn>.txt`).

## Trusted assumptions

- **errno:** modelled as one mutable global. Under `C2PULSE` it is
  redefined as `__pal_errno` and owned through `_live(errno)`. This is sound
  per thread, provided each thread entry point assumes that ownership and
  never hands it to another thread. Functions that POSIX allows to modify
  errno take and return the cell without promising it is unchanged
  (`test/palow_libc_errno_bad` checks this).
- **errno across pure functions (stronger than C11 7.5p3):** str*, mem*,
  ctype and `__errno_location` do not mention errno, so PAL frames it and a
  caller may assume it unchanged. C11 lets any library function set errno
  to nonzero; glibc does not for these. Requiring `_live(errno)` of every
  `strlen` caller would cost all clients. To drop this assumption, add
  `_live(errno)` to those contracts.
- **Platform:** glibc on LP64, "C" locale and ASCII throughout (no
  `setlocale` / `uselocale`), `EOF == -1`, and ctype functions called rather
  than expanded to table lookups (`__NO_CTYPE`). The ctype classes are ASCII
  ranges, and case mapping is +-32.
- **Pointer provenance:** the `PAL_LIBC_BYTES` `memcpy` copies provenance
  with the bytes (ISO/IEC TS 6010).
- **Unchecked caller obligations:**
  - `FILE *` is an opaque handle: that the stream is open is not checked.
  - printf-style varargs are dropped by PAL, so format/argument agreement is
    not checked.

These contracts come from `pal-libc`, where they are also tested against
glibc. That repository is not public yet.

## Tests

| Test | Covers |
|------|--------|
| `test/palow_libc` | string, file descriptors, process |
| `test/palow_libc_parse` | errno, ctype, strto* |
| `test/palow_libc_alloc` | realloc, reallocarray, aligned_alloc |
| `test/palow_libc_stdio` | stdio |
| `test/palow_libc_bytes` | the `PAL_LIBC_BYTES` mem* contracts, plus proofs that memset and memcpy are implementable on `Pulse.Lib.C.Palow.Machine` |
| `test/palow_libc_errno_bad` | negative control: `write` does not preserve errno |

## Known PAL limitations

- `*__errno_location() = v` is rejected (a store through a computed pointer);
  write `errno` instead.
- `strtoul` and friends need a non-null `endptr`: a contract cannot mention
  `*p` for a `_nullable` parameter. The same limitation leaves the store to
  `*timer` in `time` unstated.
- An `_ensures` that mentions both a nullable return and `errno` fails with
  "identifier not found", so `fopen` does not state that errno is set on
  NULL.
- Translating the `palow_libc_parse` or `palow_libc_alloc` client together
  with another file in one PAL run reports "incompatible C declarations for
  `pal_c_assert_enabled`", so those clients have their own test directories.
- A caller cannot yet take over an `_allocated` array returned by a call
  ("a call returning an `_allocated` array, which a caller cannot take over
  yet"), so `strdup` and `strndup` are not declared.
