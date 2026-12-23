# Changelog for intx

Documentation of all notable changes to the **intx** project.

The format is based on [Keep a Changelog],
and this project adheres to [Semantic Versioning].

## [0.16.1] — unreleased

### Changed

- Document the specifications of the functions whose RV64 machine code is formally verified in
  Lean.
  [#495](https://github.com/chfast/intx/pull/495)
- Go from the lowest word up in the span `shl()`, which makes a following multiplication faster on
  Apple M4. The result of `shl()` and `shr()` may be the same array as the input, but must not
  overlap it otherwise: the `shl()` into words above the input no longer works.
  [#498](https://github.com/chfast/intx/pull/498)
- Allow empty input in the span `shl()` and `shr()`.
  [#499](https://github.com/chfast/intx/pull/499)

### Fixed

- With GCC 12 and 13, compute the 64-bit `addc()` and `subc()` with the portable code instead of
  the x86 carry builtins, which keep the carry chains in memory and made long carry chains up to
  6 times slower.
  [#496](https://github.com/chfast/intx/pull/496)

## [0.16.0] — 2026-11-23

### Added

- Add `sint<N>`, the N-bit two's complement signed integer, with the `int128` and `int256`
  aliases. It converts to and from `uint<M>` of any width and gives access to its words.
  [#368](https://github.com/chfast/intx/pull/368) [#483](https://github.com/chfast/intx/pull/483)
  [#484](https://github.com/chfast/intx/pull/484)
- Add `smul()`, the signed multiplication 64 x 64 → 128.
  [#451](https://github.com/chfast/intx/pull/451)
- Add `mac()`, the 64-bit multiply-accumulate `a + x * y + c`.
  [#445](https://github.com/chfast/intx/pull/445)
- Add the funnel shifts `fshl()` and `fshr()`, and the shifts `shl()` and `shr()` of word spans.
  [#376](https://github.com/chfast/intx/pull/376)
- Add `++`, `--` and unary `+` to `uint<N>` and `sint<N>`.
  [#488](https://github.com/chfast/intx/pull/488)
- Add `<`, `<=`, `>` and `>=` for `uint<N>` and builtin integers.
  [#491](https://github.com/chfast/intx/pull/491)
- Add `<<=` and `>>=` for builtin integer shift amounts.
  [#463](https://github.com/chfast/intx/pull/463)
- Add the `INTX_ASSERTIONS` CMake option, which keeps `assert()` and `INTX_REQUIRE()`
  in release builds.
  [#493](https://github.com/chfast/intx/pull/493)

### Changed

- A division by 0 gives 0 as the quotient and the remainder, as in the EVM: `udivrem()`,
  `sdivrem()`, `/` and `%`, and `addmod()` and `mulmod()` with the modulus 0.
  [#435](https://github.com/chfast/intx/pull/435)
- A negative builtin integer shift amount fails an assertion and constant evaluation in debug
  builds. Release builds still give 0.
  [#463](https://github.com/chfast/intx/pull/463)
- Optimize the division (`udivrem()`, `/`, `%`, `addmod()` and `mulmod()`):
  - Divide without normalization when the quotient has one or two words.
    [#377](https://github.com/chfast/intx/pull/377) [#385](https://github.com/chfast/intx/pull/385)
    [#388](https://github.com/chfast/intx/pull/388) [#394](https://github.com/chfast/intx/pull/394)
    [#395](https://github.com/chfast/intx/pull/395) [#396](https://github.com/chfast/intx/pull/396)
    [#411](https://github.com/chfast/intx/pull/411) [#443](https://github.com/chfast/intx/pull/443)
    [#446](https://github.com/chfast/intx/pull/446) [#449](https://github.com/chfast/intx/pull/449)
  - Count the operand words and select the division path faster.
    [#375](https://github.com/chfast/intx/pull/375) [#381](https://github.com/chfast/intx/pull/381)
    [#382](https://github.com/chfast/intx/pull/382) [#386](https://github.com/chfast/intx/pull/386)
    [#419](https://github.com/chfast/intx/pull/419) [#440](https://github.com/chfast/intx/pull/440)
    [#448](https://github.com/chfast/intx/pull/448)
  - Normalize the numerator on the fly for 1- and 2-word divisors.
    [#412](https://github.com/chfast/intx/pull/412) [#413](https://github.com/chfast/intx/pull/413)
    [#414](https://github.com/chfast/intx/pull/414) [#422](https://github.com/chfast/intx/pull/422)
  - Specialize the Knuth division for 3- and 4-word divisors.
    [#389](https://github.com/chfast/intx/pull/389) [#397](https://github.com/chfast/intx/pull/397)
    [#420](https://github.com/chfast/intx/pull/420) [#424](https://github.com/chfast/intx/pull/424)
    [#441](https://github.com/chfast/intx/pull/441)
  - Compute the reciprocals faster, and use the hardware division on x86-64 for them and for the
    quotient estimates.
    [#401](https://github.com/chfast/intx/pull/401) [#402](https://github.com/chfast/intx/pull/402)
    [#405](https://github.com/chfast/intx/pull/405) [#406](https://github.com/chfast/intx/pull/406)
    [#407](https://github.com/chfast/intx/pull/407)
  - Make the first corrections of `udivrem_2by1()` and `udivrem_3by2()` branch-free.
    [#437](https://github.com/chfast/intx/pull/437) [#439](https://github.com/chfast/intx/pull/439)
- Optimize `to_string()` and `hex()`.
  [#390](https://github.com/chfast/intx/pull/390) [#391](https://github.com/chfast/intx/pull/391)
  [#392](https://github.com/chfast/intx/pull/392)
- Optimize the `uint256` multiplication and `submul()`.
  [#427](https://github.com/chfast/intx/pull/427) [#460](https://github.com/chfast/intx/pull/460)
  [#461](https://github.com/chfast/intx/pull/461)
- Optimize the `uint256` less-than, `slt()` and the sign handling of `sdivrem()`.
  [#434](https://github.com/chfast/intx/pull/434) [#453](https://github.com/chfast/intx/pull/453)
  [#458](https://github.com/chfast/intx/pull/458)
- With GCC, use the builtin 128-bit type for the `uint128` addition and subtraction, and
  SHLD/SHRD for `fshl()` and `fshr()` on x86-64.
  [#374](https://github.com/chfast/intx/pull/374) [#379](https://github.com/chfast/intx/pull/379)
- Add `int128` values with the builtin 128-bit type.
  [#487](https://github.com/chfast/intx/pull/487)
- Optimize `be::store()` and `be::trunc()`.
  [#452](https://github.com/chfast/intx/pull/452) [#457](https://github.com/chfast/intx/pull/457)
- With MSVC, force-inline `unreachable()` so that `INTX_REQUIRE()` is a hint in release builds,
  and compute the portable `addc()` and `subc()` without branches.
  [#403](https://github.com/chfast/intx/pull/403) [#410](https://github.com/chfast/intx/pull/410)

### Removed

- Remove `fast_add()`. Use the `uint128` addition.
  [#393](https://github.com/chfast/intx/pull/393)

### Fixed

- Fix the truncation of `__int128` and `unsigned __int128` values in the `uint` constructors,
  assignments and conversions. The other integer types wider than 64 bits, e.g. `_BitInt(128)`,
  no longer convert to `uint`.
  [#462](https://github.com/chfast/intx/pull/462)
- Fix the overflow check in `from_string()`, which missed most overflows of the decimal digits.
  Leading zeros no longer cause `std::out_of_range`.
  [#432](https://github.com/chfast/intx/pull/432)
- Do not define `__has_feature` for the compilers without it.
  [#450](https://github.com/chfast/intx/pull/450)
- Fix configuring the tests with CMake 4.5.
  [#454](https://github.com/chfast/intx/pull/454)


## [0.15.0] — 2026-01-30

## Added

- Add `bit_width()` helper.
  [#356](https://github.com/chfast/intx/pull/356)
- Add `load()` and `store()` helpers with `std::span<uint8_t>` parameters.
  [#366](https://github.com/chfast/intx/pull/366)
- Add support for `0X` prefix to `from_string()`.
  [#361](https://github.com/chfast/intx/pull/361)
- Add constructor from `builtin_uint128` to avoid truncation.
  [#355](https://github.com/chfast/intx/pull/355)
- Add constructor from `std::span<uint64_t>`.
  [#362](https://github.com/chfast/intx/pull/362)

## Changed

- Git default branch changed to `main`.
- Optimize `exp()` by traversing exponent bits from the top.
  [#357](https://github.com/chfast/intx/pull/357)
- Change `as_words()` to return fixed-size `std::span<uint64_t>`.
  [#364](https://github.com/chfast/intx/pull/364)
- Add explicit implementations of assignment operators.
  [#353](https://github.com/chfast/intx/pull/353)
- Use `std::span` for division internals and helper procedures.
  [#365](https://github.com/chfast/intx/pull/365)


## [0.14.0] — 2025-11-14

### Added

- Add `ctz()` (count trailing zeros).
  [#350](https://github.com/chfast/intx/pull/350)
- Add `bit_test()`.
  [#351](https://github.com/chfast/intx/pull/351)
- Add support for [Conan](https://conan.io) package manager.
  [#352](https://github.com/chfast/intx/pull/352)

### Fixed
- Fix `udivrem` dead branch causing static analysis failures
  [#349](https://github.com/chfast/intx/pull/349)


## [0.13.0] — 2025-05-14

## Added

- Add support for C++20 spaceship operator `<=>`.
  [#328](https://github.com/chfast/intx/pull/328)

## Fixed

- Build fixes for newer compilers and C++23:
  - Assume word counts out of div normalization are not negative.
    [#340](https://github.com/chfast/intx/pull/340)
  - Add missing C header #include.
    [#337](https://github.com/chfast/intx/pull/337)
  - Don't specify deprecated float_denorm_style.
    [#336](https://github.com/chfast/intx/pull/336)
  - Drop constexpr tests for division.
    [#335](https://github.com/chfast/intx/pull/335)
  - Remove whitespace in literal operator declarations.
    [#334](https://github.com/chfast/intx/pull/334)
  - Remove redundant inline specifiers.
    [#330](https://github.com/chfast/intx/pull/330)

## [0.12.1] — 2024-10-09

### Fixed

- Fix MSVC build in preprocessor conformance mode
  [#327](https://github.com/chfast/intx/pull/327)

## [0.12.0] — 2024-09-03

### Added

- Consequent type aliases and literal suffixes:
  [#317](https://github.com/chfast/intx/pull/317)
  - `uint128`, `1_u128`
  - `uint192`, `1_u192`
  - `uint256`, `1_u256`
  - `uint320`, `1_u320`
  - `uint384`, `1_u384`
  - `uint448`, `1_u448`
  - `uint512`, `1_u512`

### Changed

- Restructure of the code by using `friend operator` and `if constexpr`.
  [#318](https://github.com/chfast/intx/pull/318)
  [#319](https://github.com/chfast/intx/pull/319)
  [#320](https://github.com/chfast/intx/pull/320)
  [#321](https://github.com/chfast/intx/pull/321)
  [#322](https://github.com/chfast/intx/pull/322)
  [#324](https://github.com/chfast/intx/pull/324)

## [0.11.0] — 2024-08-06

### Added

- Support `constexpr` context execution for all arithmetic including division.
  [#305](https://github.com/chfast/intx/pull/305)
  [#311](https://github.com/chfast/intx/pull/311)
  [#314](https://github.com/chfast/intx/pull/314)

### Changed

- Literal operators changed to `consteval`.
  [#298](https://github.com/chfast/intx/pull/298)
- Some C++20 modernization.
  [#297](https://github.com/chfast/intx/pull/297)
  [#308](https://github.com/chfast/intx/pull/308)

### Fixed

- Fixes to division for `constexpr` context.
  [#309](https://github.com/chfast/intx/pull/309)
  [#310](https://github.com/chfast/intx/pull/310)

## [0.10.1] — 2023-07-17

### Fixed

- Fixed buggy `__builtin_subcll` in Xcode 14.3.1 on arm64.
  [294](https://github.com/chfast/intx/pull/294)

## [0.10.0] — 2023-04-25

### Changed

- C++20 is now required to use intx.
  [#287](https://github.com/chfast/intx/pull/287)
  [#290](https://github.com/chfast/intx/pull/290)

## [0.9.3] — 2023-07-17

### Fixed

- Fixed buggy `__builtin_subcll` in Xcode 14.3.1 on arm64.
  [294](https://github.com/chfast/intx/pull/294)

## [0.9.2] — 2023-03-11

### Changed

- Increase tolerance to some compiler warnings (e.g. unknown pragma, unknown attribute)
  in case `intx.hpp` is used without CMake assistance.
  [#286](https://github.com/chfast/intx/pull/286) 

## [0.9.1] — 2023-01-25

### Fixed

- Fixed 32-bit Windows builds: the `_umul128` intrinsic is not available there.
  [#283](https://github.com/chfast/intx/pull/283)

## [0.9.0] — 2022-12-13

### Changed

- Optimizations for GCC compiler.
  [#279](https://github.com/chfast/intx/pull/279)
  [#281](https://github.com/chfast/intx/pull/281)
- Required CMake version increased from 3.10 to 3.16
  [#276](https://github.com/chfast/intx/pull/276)
- Simplification of many operators declarations by using `friend inline` functions.
  [#270](https://github.com/chfast/intx/pull/270)
  [#271](https://github.com/chfast/intx/pull/271)
- Benchmarks updates and fixes.
  [#274](https://github.com/chfast/intx/pull/274)
  [#275](https://github.com/chfast/intx/pull/275)
  [#277](https://github.com/chfast/intx/pull/277)

## [0.8.0] — 2022-03-15

### Added

- Added support for big-endian architectures.
  [#257](https://github.com/chfast/intx/pull/257)
- Extend endian-specific load/store helpers to work with builtin integer types.
  [#265](https://github.com/chfast/intx/pull/265)

### Changed

- The `addc()` and `subc()` have been optimized with compiler's builtins if available.
  [#250](https://github.com/chfast/intx/pull/250)
  [#251](https://github.com/chfast/intx/pull/251)
  [#253](https://github.com/chfast/intx/pull/253)
- Fixed and enabled CI testing for architectures other than x86.
  [#255](https://github.com/chfast/intx/pull/255)
- Small multiplication optimization.
  [#261](https://github.com/chfast/intx/pull/261)
- Small division optimization.
  [#263](https://github.com/chfast/intx/pull/263)
- Small comparison operators optimization for the `uint256` type.
  [#264](https://github.com/chfast/intx/pull/264)

## [0.7.1] — 2022-02-15

### Fixed

- Added support for `bswap()` of small unsigned types: `uint8_t`, `uint16_t` and `uint32_t`.
  Previously arguments where promoted to `uint64_t` what produced invalid results.
  [#247](https://github.com/chfast/intx/pull/247)

## [0.7.0] — 2021-12-17

### Changed

- The `int128.hpp` and `intx.hpp` header files have been merged. Now the whole
  library is included in single [`intx/intx.hpp`](./include/intx/intx.hpp) file.
  [#242](https://github.com/chfast/intx/pull/242)
- The `addmod()` implementation has the optimized path for elliptic curve context.
  [#206](https://github.com/chfast/intx/pull/206)
- The implementation of `operator==` now explicitly performs XOR folding.
  [#245](https://github.com/chfast/intx/pull/245)


## [0.6.0] — 2021-06-25

### Changed

- **The internal representation of unsigned integers has been changed to be an array of 64-bit words. This provides types composed of any number of words** (e.g. `uint384`). 
  Previously only power-of-two numbers of words were allowed.
  This is a big change that affects implementation of many operators.
  [#212](https://github.com/chfast/intx/pull/212)
  [#213](https://github.com/chfast/intx/pull/213)
- Subtraction has been slightly rewritten to make it easier for compilers to optimize it.
  The performance now matches the addition.
  [#189](https://github.com/chfast/intx/pull/189)
- Multiplication API has been cleaned up by using
  [`std::is_constant_evaluated`](https://en.cppreference.com/w/cpp/types/is_constant_evaluated)-like helpers internally.
  [#195](https://github.com/chfast/intx/pull/195)
  [#205](https://github.com/chfast/intx/pull/205)
- Shift API has been changed to use `uint64_t` as shift amount on the fundamental API level.
  [#202](https://github.com/chfast/intx/pull/202)


## [0.5.1] — 2020-12-14

### Changed

- The utility macros (e.g. `INTX_UNREACHABLE()`) have been redefined.
  [#182](https://github.com/chfast/intx/pull/182)
- Test and benchmarks improvements.
  [#175](https://github.com/chfast/intx/pull/175)


## [0.5.0] — 2020-06-23

### Added

- Support for using intx dependency as a CMake subproject
  (e.g. by git submodules or [FetchContent]).
  [#160](https://github.com/chfast/intx/pull/160)
- Support for building intx exceptions handling disabled ([-fno-exceptions]) and without RTTI ([-fno-rtti]).
  [#164](https://github.com/chfast/intx/pull/164)

### Changed

- Converted to a header-only library.
  [#155](https://github.com/chfast/intx/pull/155)
  [#156](https://github.com/chfast/intx/pull/156)
- Addition / subtraction optimizations.
  [#115](https://github.com/chfast/intx/pull/115)
  [#117](https://github.com/chfast/intx/pull/117)
  [#130](https://github.com/chfast/intx/pull/130)
- Division optimizations.
  [#129](https://github.com/chfast/intx/pull/129)
  [#131](https://github.com/chfast/intx/pull/131)
  [#134](https://github.com/chfast/intx/pull/134)
  [#141](https://github.com/chfast/intx/pull/141)
  [#147](https://github.com/chfast/intx/pull/147)
  [#171](https://github.com/chfast/intx/pull/171)
- Exponentiation optimizations.
  [#128](https://github.com/chfast/intx/pull/128)
  [#146](https://github.com/chfast/intx/pull/146)
  
### Removed

- The unused `builtins.h` header has been deleted.
  [#173](https://github.com/chfast/intx/pull/173)


## [0.4.0] — 2019-08-21

### Added

- Added the `as_bytes()` casting helper.
  [#106](https://github.com/chfast/intx/pull/106)

### Changed

- The endian-specific API for converting intx types to/from bytes has been reworked.
  [#107](https://github.com/chfast/intx/pull/107)
- The `clz()` is now `constexpr` and produces correct answer for zero inputs.
  [#108](https://github.com/chfast/intx/pull/108)


## [0.3.0] — 2019-06-20

### Added

- New `addmod()` and `mulmod()` procedures have been added for the `uint256` type. 
  [#101](https://github.com/chfast/intx/pull/101)

### Changed

- Pedantic compiler warnings have been fixed.
  [#98](https://github.com/chfast/intx/pull/98)
- The performance of the division algorithm increased up to 40% 
  when dividing 256-bit values by 128-bit and 64-bit ones.
  [#99](https://github.com/chfast/intx/pull/99)


[0.16.1]: https://github.com/chfast/intx/compare/v0.16.0..main
[0.16.0]: https://github.com/chfast/intx/releases/v0.16.0
[0.15.0]: https://github.com/chfast/intx/releases/v0.15.0
[0.14.0]: https://github.com/chfast/intx/releases/v0.14.0
[0.13.0]: https://github.com/chfast/intx/releases/v0.13.0
[0.12.1]: https://github.com/chfast/intx/releases/v0.12.1
[0.12.0]: https://github.com/chfast/intx/releases/v0.12.0
[0.11.0]: https://github.com/chfast/intx/releases/v0.11.0
[0.10.1]: https://github.com/chfast/intx/releases/v0.10.1
[0.10.0]: https://github.com/chfast/intx/releases/v0.10.0
[0.9.3]: https://github.com/chfast/intx/releases/v0.9.3
[0.9.2]: https://github.com/chfast/intx/releases/v0.9.2
[0.9.1]: https://github.com/chfast/intx/releases/v0.9.1
[0.9.0]: https://github.com/chfast/intx/releases/v0.9.0
[0.8.0]: https://github.com/chfast/intx/releases/v0.8.0
[0.7.1]: https://github.com/chfast/intx/releases/v0.7.1
[0.7.0]: https://github.com/chfast/intx/releases/v0.7.0
[0.6.0]: https://github.com/chfast/intx/releases/v0.6.0
[0.5.1]: https://github.com/chfast/intx/releases/v0.5.1
[0.5.0]: https://github.com/chfast/intx/releases/v0.5.0
[0.4.0]: https://github.com/chfast/intx/releases/v0.4.0
[0.3.0]: https://github.com/chfast/intx/releases/v0.3.0

[-fno-exceptions]: https://gcc.gnu.org/onlinedocs/libstdc++/manual/using_exceptions.html#intro.using.exception.no
[-fno-rtti]: https://gcc.gnu.org/onlinedocs/gcc/C_002b_002b-Dialect-Options.html#index-fno-rtti
[FetchContent]: https://cmake.org/cmake/help/latest/module/FetchContent.html
[Keep a Changelog]: https://keepachangelog.com/en/1.0.0/
[Semantic Versioning]: https://semver.org
