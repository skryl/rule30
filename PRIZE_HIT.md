# The integer hitting test for Problem 1

Let `z` encode the sites strictly left of the observed column, with the
nearest site in bit zero. Write `F(z) = (z >> 1) ^ (z | (z << 1))`. When
the observed column has no consecutive high samples, that integer evolves
by `F` independently of the right exterior.

An eventually alternating center from the single black cell would give a
positive integer whose orbit **never reaches a multiple of four**.
`Rule30.Center.center_not_period_two_of_hit` in
[PrizeBoundary.lean](Rule30/PrizeBoundary.lean) proves that universal
hitting would rule out eventual period two. This sufficient condition is
open. A failure of universal hitting would still leave the right exterior
and the single-cell initial condition to check.

## Reproduce the finite search

Use a C++17 compiler with unsigned 128-bit integers, such as GCC or Clang.

```sh
g++ -std=c++17 -O3 prize_hit.cpp -o /tmp/prize_hit
/tmp/prize_hit --bits 20 --ticks 126
/tmp/prize_hit --bits 39 --ticks 126
/tmp/prize_hit --bits 42 --ticks 126
python3 -m unittest discover -s tests -p test_prize_hit.py -v
```

For each width `n` the search covers every positive integer below `2^n`.
The maximum is over first hits, counting the starting row as tick zero.
The witness is the smallest input attaining that maximum.

| Bits | Positive inputs | Surviving parity prefixes | Maximum first hit | Witness |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 1,048,575 | 17,711 | 50 | 525370 |
| 39 | 549,755,813,887 | 165,580,141 | 109 | 407824708417 |
| 42 | 4,398,046,511,103 | 701,408,733 | 123 | 2789429815573 |

These are computational results. The tests reproduce the 20-bit record
and compare smaller searches with direct Python iteration. You can also
run `python3 prize_boundary.py hit --bits 20 --ticks 126` for a full
20-bit scan using arbitrary-precision integers.

## Why pruning works

The proofs are in [PrizeSurvivors.lean](Rule30/PrizeSurvivors.lean),
in namespace `Rule30.Center.Survivors`.

1. Two consecutive even iterates are equivalent to divisibility by four
   at the earlier tick. Thus a length-`n` parity word with no `00` means
   there was no hit through tick `n-2` (`survives_iff`).
2. Adding `2^n` preserves the first `n` parities and flips the parity at
   tick `n` (`triangular`). From a surviving input `z < 2^n`, the only
   extensions are `z` and `z + 2^n`. When the last parity is zero, exactly
   one extension survives. Otherwise both survive.
3. A depth-first traversal of these branches generates all surviving
   inputs at the target width. It checks every level's count against
   `Fib(n+2)` (`fibonacci_count`). There is at least one positive survivor
   at every width. Zero survives only at width one and is skipped in
   the final hit test.
4. The program continues each survivor from tick `n-1` through the
   inclusive horizon. Every pruned input hit earlier, so when the search
   finishes with `status=complete` the maximum covers the entire interval.
   With `status=unresolved` it reports the number of surviving inputs and
   the smallest one. That result only covers the tested horizon.

The implementation accepts widths 1 through 63 and horizons from
`n-1` through 126. Runtime grows exponentially in the width. Testing
the low two bits at tick `t` can depend only on initial bits through
index `t+1`, since one update moves information by at most one site.
At each intermediate tick the required highest index decreases by one.
Thus truncating every iterate to 128 bits preserves all tests through
tick 126, even when the full iterate has already grown much wider.

## Nested left rays and a smaller scalar test

[PrizeNested.lean](Rule30/PrizeNested.lean) works in a phase with the
center low at even ticks and high at odd ticks. Let `r(k)` be the right
neighbor on tick `2k`. The left integer has low bit `!r(k)` on even
ticks and `1` on odd ticks. Consecutive responses cannot both be high.
`Nested.Reads` records exactly these local requirements.

Write `u = z >> 4`. The following projection rules hold for an entire
infinite trace satisfying `Reads`. A gap of length `d` at `j` means a
high response at `j`, then the next high response at `j+d`.

| Low bits discarded | When the remaining bits evolve autonomously by F |
| ---: | --- |
| 4 | Always |
| 8 | Exactly when no gap of length 2 starts at any index ≥ 1 |
| 12 | Exactly when no gap of length 3 starts at any index ≥ 3 |

The first projection gives arithmetic tests on `v = F^(2k)(u)`.

| Test | Equivalent response event |
| --- | --- |
| `v % 4 == 0` | High response at `k+1` |
| `v % 8 == 0` | Gap of length 2 starting at `k+1` |
| `v % 256 == 100` | Gap of length 3 starting at `k+1` |

Whenever the eight-bit projection works, `z >> 8` is a strictly smaller
positive integer whose orbit avoids multiples of four. Its odd samples
are high. Its even samples are `!(r(k+2) XOR r(k+4))`. A gap of three
starting at index 2 or later creates consecutive responses in this new
trace. This explains why repeating the same descent needs a new argument.
The exact statements are `Reads.four`, `Reads.eight`, `Reads.twelve`,
`Reads.response`, `Reads.gap`, `Reads.gap_three`, `Reads.inner_trace`,
`Reads.smaller` and `Reads.inner_obstruction`.

The theorem `Nested.digits_iff` gives a converse for the four-bit
projection. An integer `u` is the projection of some integer satisfying
`Reads` **if and only if** the last hexadecimal digit of `F^(2k)(u)`
lies in `{1, 2, 4, 5, 8}` for every `k`. The proof gives a lift
`z = 16*u + (1 if u % 4 == 0 else 5)`. The local conditions still allow
traces that fail the right-neighbor constraints.

For the single black cell, the earlier theorem `Alt.Phase.fives` forces
gaps of five arbitrarily late. One cycle before each such gap, the
response begins `01000010`. Inverting those eight pairs fixes the low
16 bits of the left integer as `0x2541`, or 9537. The theorem
`center_period_two_cuts` restarts the orbit there and proves that it
returns to this residue at arbitrarily late even ticks.

Consequently, **either** of these open statements would exclude an
eventually alternating center.

* Every `z ≡ 9537 (mod 65536)` reaches a multiple of four under `F`.
* Every `u ≡ 596 (mod 4096)` leaves the five allowed digits at some
  even tick.

These implications are `center_not_period_two_of_residue_hit` and
`center_not_period_two_of_digit_escape` in `Rule30.Center`. Other
eventual periods require separate arguments.

## Reproduce the five-residue search

This test covers every input on the specified progression. It uses no
additional restrictions from the right exterior. The parameter `K` in
`--through K` is inclusive and refers to the index `k` in tick `2k`.
The first escape is the first such index outside the allowed set.

```sh
g++ -std=c++17 -O3 prize_digits.cpp -o /tmp/prize_digits
/tmp/prize_digits --bits 40
/tmp/prize_digits --bits 80
/tmp/prize_digits --bits 96
python3 -m unittest discover -s tests -p test_prize_digits.py -v
```

| Bits | Inputs | Surviving prefixes | Maximum first escape k | Smallest witness |
| ---: | ---: | ---: | ---: | ---: |
| 40 | 2²⁸ | 987 | 25 | 734710542932 |
| 80 | 2⁶⁸ | 14,930,352 | 55 | 363582354938375154397780 |
| 96 | 2⁸⁴ | 701,408,733 | 68 | 77504307701084215442954269268 |

In the 96-bit run every input escaped by tick 136. The maximizing
witness has digit 6 at that tick. This is a finite computational result.
The proofs in [PrizeDigits.lean](Rule30/PrizeDigits.lean) establish
the reduction and exact enumeration mathematically. The large C++ run
is separate from Lean's kernel checks.

### How the search skips rejected prefixes

An input of width `n = 12 + 2m` determines all tested digits through
tick `n-4`. The progression starts with the same five digits
`4, 5, 5, 1, 2` at ticks 0 through 8. To extend a prefix by two bits,
look at the digit at tick `n-2`. The known bits determine its two low
bits. The allowed possibilities for the full digit are as follows.

| Low two bits | Allowed digit |
| --- | --- |
| 00 | 4 or 8 |
| 01 | 1 or 5 |
| 10 | 2 |
| 11 | None |

Each allowed digit determines exactly one extension. First choose input
bit `n` to match digit bit 2, then input bit `n+1` to match bit 3.
`Digits.child_iff` proves the exact correspondence. The program stores
the diagonals `D_n` with bit `j` equal to bit `j` of `F^(n-j)(u)` for
`0 ≤ j ≤ n`. Bits above the diagonal are zero. Starting with the
highest bit, which is input bit `n`, the rest follow by a cumulative
XOR of `D_(n-1) OR (D_(n-2) << 1)`. Flipping the new input bit
complements every bit on this diagonal. These identities are
`Digits.diagonal_step` and `Digits.diagonal_flip`.

Theorems `mem_candidates`, `candidates_nodup` and `candidates_length`
show that the surviving list has exactly `Fib(m+2)` distinct inputs
among the `4^m` possibilities. The program checks this count at every
level. Each final prefix continues with all higher input bits zero.
`finite_escape` justifies combining those tests with the earlier pruning.
An unresolved result means some inputs passed through the chosen horizon.

The implementation accepts even widths `12 ≤ n ≤ 126` and horizons
`n/2 - 1 ≤ K ≤ 126 - n/2`. The default horizon is the upper bound.
After input bits run out, the pair of new diagonals at continuation
step `r`, starting at zero, has at most `n+r` and `n+r+1` bits by the
recurrence. This gives the stated 128-bit limit at `k = n/2 - 1 + r`.

### What an infinite obstruction requires

`Digits.arbitrarily_long` proves that **every finite horizon** has
some survivor when input width is unrestricted. `Digits.fixed_iff`
identifies the remaining question. Can the *same natural number*
appear at arbitrarily large levels of this search? This amounts to
asking whether an infinite surviving path can eventually append only
pairs of zero bits. The finite results leave this possibility open.

## Consequences for arbitrary input widths

[PrizeParity.lean](Rule30/PrizeParity.lean) proves that the parity trace
of every positive `u` is aperiodic. For any two starts `a < b`, their
parities differ at some common offset at most `floor(log₂ u) + b`.
The larger iterate has a new top bit and the parity trace determines
each input bit in order. This gives `Parity.parity_break`.

For a hypothetical five-digit survivor let `E(k)` say that `F^(2k)(u)`
is divisible by four. Its next two parities, starting at tick `2k`, are
`!(E(k) OR E(k+1))` and `!E(k)`. Hence `E` must also be aperiodic.
`Parity.event_break` gives a disagreement offset at most
`floor(log₂(u)/2) + b + 1` between starts `a < b` in this sequence.

There is also an unconditional exclusion for whole input classes.
Assume `u ≡ 596 (mod 4096)` and index its bits starting at zero.
If it passes through `k=15`, bits 12 through 33 must contain **7 to 18
ones in at least three separate runs**. Its residue modulo `2^34` must
lie between 160182868 and 17071616596 inclusive. Higher bits can be
arbitrary. `Parity.survivor_window` and `Parity.escape_of_window`
use a Lean kernel check on the 233 surviving 34-bit prefixes.

## Comparison with rule30-open and the Prize Kit

The references below use [rule30-open at a3b4a64][open] and the
[Rule 30 Prize Kit at 4eb0a06][kit]. The same integer map appears in
all three projects. Their predicates and starting phases matter when
comparing their bounds.

* **Map and phase.** [HeldColumn][held] uses exactly `H = F` and the
  same bit order. The [shift model][shift] calls its odd-tick condition
  `K`. The [kit's Q01][zero] constrains *even* ticks. Applying `F` once
  takes a positive integer satisfying either phase to one satisfying
  the other phase. Consequently excluding all such integers is
  equivalent across phases. The width grows by one in that conversion.
* **Hierarchy of conditions.** Membership in `K` forces the complete
  parity trace to avoid `00`, which is the test in `prize_hit.cpp`.
  The even subsequence of a member of `K` is its itinerary `β`.
  Our `Reads` adds that `β` itself avoids `00`, with `r(k) = !β(k)`.
  For example, the parity prefix `101` from input 3 avoids `00` and
  fails the odd-tick test. The prefix `0101` from input 10 passes the
  odd-tick test and fails `Reads`. These distinctions concern finite
  traces. Whether a positive integer survives any of the three
  unrestricted tests forever is open.
* **Projection.** `digits_iff` characterizes the image of `Reads` under
  dropping four low bits. Restricting to `596 mod 4096` uses the
  repeated gaps of five forced by a physical right side. Thus the
  96-bit five-digit search applies to a specific set of projected
  inputs. It does not test the entire 96-bit set `K`.
* **Prior results on the map.** The congruence in
  `Digits.orbit_mod_iff` matches [HeldClasses][classes]. The
  [non-affinity theorem][similarity] precludes treating iterates on
  residue classes as affine maps. The kit's `col_not_eventually_periodic`
  and the [shift-model results][shiftlean] already exclude periodic
  tails of a finite positive half's column and of a constrained
  itinerary. Our `event_break` applies directly to divisibility events
  on a projected integer.
* **Spacing.** The [kit's eight-column reconstruction][spacing] gives
  the same response XOR under spacing at least three and proves when
  spacing survives that operation. Its depth-12 cell detects a gap of
  three under the same spacing hypothesis. The projection criteria
  here concern commutation with the entire integer evolution after
  dropping 8 or 12 bits. The criterion for 12 allows gaps of two.
  A three-gap at index 2 or later even destroys the weaker condition
  that consecutive responses cannot both be high after projection by 8.
* **Channel.** [ChannelLanguage][channel] works from a black center
  phase. Its white steps are the low ticks here. It proves eventual
  entry to a finite limit set and poses the open `Q01Right(W)` about
  matching an infinite path there. At width 14 its limit set has
  2,436 right windows and entry holds by white step 20. Our finite
  search starts with *all* right windows and checks paths from the
  first low tick. The state count for our deterministic automaton
  counts **sets of windows**. It is a different quantity from the
  number of individual windows in the limit set.

### Scope of the published finite checks

The [kit's width-52 certificate][width52] tests every even-tick start
of width at most 52 through tick 96. It applies directly to `F(z)`
for an odd-tick start of width at most 51. The [left-half search][left]
reports both phases to 52 bits computationally. The later
[shift-model search, item 7][shift] reports no `K` integer below
`2^63`. The 42-bit test here tracks the earlier, weaker requirement
of avoiding two consecutive even iterates.

The [120-cell finding][within] reports a 70-cell check imposing
nonadjacent high responses and a check through 120 cells using
13-symbol right words. Its authors state that the corresponding C
kernel is unavailable in that repository. The independent strip
search below works directly with right **columns** and follows
successive transitions without restarting the strip at each word.

[open]: https://github.com/lhallee/rule30-open/tree/a3b4a64f8423bbc8380149a021f39e528b4ea189
[kit]: https://github.com/WolframInstitute/Rule30PrizeKit/tree/4eb0a06afe64659d16263168aa14e9f9630764c9
[held]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/HeldColumn.md
[shift]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/findings/period-two/shift-model.md
[shiftlean]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/ShiftModel.md
[classes]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/HeldClasses.md
[similarity]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/HeldSimilarity.md
[channel]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/ChannelLanguage.md
[left]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/findings/period-two/left-half-alone.md
[within]: https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/findings/period-two/alternating-within-120.md
[zero]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06afe64659d16263168aa14e9f9630764c9/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean
[spacing]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06afe64659d16263168aa14e9f9630764c9/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean
[width52]: https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06afe64659d16263168aa14e9f9630764c9/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryWidth52.lean

## Width one and the exact five-gap condition

[PrizeChannelOne.lean](Rule30/PrizeChannelOne.lean) gives an independent
width-one formulation of [ChannelLanguage][channel], using integers
for finite left halves. From one low tick to the next, the right
neighbor changes from `b` to `!(b OR x OR y)` for the two free exterior
bits `x` and `y`. Both states can occur after arbitrarily many steps,
and their paths are precisely the words with no adjacent ones.

* `ChannelOne.unrestricted_iff` proves that `Q01Right(1)` in this
  encoding is equivalent to escape from the five-digit set for **every**
  natural number. Given a channel match, start at its first matching
  white step. In reverse, advance a `Reads` orbit by one tick to put
  it in the black-first convention and drop the initial response.
* `ChannelOne.residue_iff` proves that, for a `Reads` orbit,
  `(z >> 4) % 4096 == 596` is equivalent to a gap of five starting
  at response index 1. The twelve low bits determine the six needed
  divisibility events.
* `ChannelOne.restricted_iff` proves that escape on this progression is
  equivalent to excluding all finite `Reads` starts having a gap of
  five at **any positive index**. The physical alternating-center
  problem supplies such gaps. Width one by itself permits paths with
  no such gap.

## Coupling the two searches

[prize_channel_search.cpp](prize_channel_search.cpp) checks the left
integer and a finite right strip together. The largest completed run
excludes **287 consecutive low-first alternating samples whenever all
sites more than 256 places to the left are zero at the start**. One
tick increases the left support by at most one. Hence 288 high-first
samples are also excluded through width 255. These are computational
bounds for arbitrary right exteriors. They leave arbitrarily late
onsets from the single black cell open.

```sh
g++ -std=c++17 -O3 prize_channel_search.cpp -o /tmp/prize_channel_search
/tmp/prize_channel_search --width 11 --pairs 48 --extra 32
/tmp/prize_channel_search --width 14 --pairs 64 --extra 40
/tmp/prize_channel_search --width 1  --pairs 40 --extra 40
/tmp/prize_channel_search --width 20 --pairs 100 --extra 40
/tmp/prize_channel_search --width 22 --pairs 128 --extra 32
python3 -m unittest discover -s tests -p test_prize_channel_search.py -v
```

| Right columns W | Left bits 2P | Subset states | P-pair prefixes | Maximum complete pairs L |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 80 | 2 | 267,914,296 | 56 |
| 11 | 96 | 241 | 247,818 | 57 |
| 14 | 128 | 919 | 1,921,420 | 73 |
| 20 | 200 | 12,749 | 22,069,525 | 111 |
| 22 | 256 | 28,080 | 249,436,492 | 142 |

The two sides have different roles.

1. **Right strip.** Initially every W-bit window is allowed. To follow
   response `b`, retain windows with low bit `b`. From each, take
   one low-center step and one high-center step with all four choices
   of exterior inputs. Their union is the next state. The empty state
   rejects the word. Every actual right exterior gives a path, though
   a sequence of free exterior bits might have no physical realization.
2. **Left integer.** Response `b` requires parity samples `(!b, 1)`.
   The diagonal recurrence chooses the two new input bits uniquely to
   give those parities. At depth P every input bit above the prefix is
   forced to zero. Continue both evolutions, reading the required
   responses from the parity of the resulting integer.
3. **Interpretation.** A low-first alternating trace of `2p+1` samples
   forces `p` complete pairs. If the maximum accepted pair count is L,
   `2L+3` alternating samples are impossible. An unresolved report means
   at least one word reached the requested extra horizon. It gives no
   maximum. The reported `response_prefix` decodes via
   `prize_boundary.from_response` to a witness for the strip model.

The left width is `2P`. The implementation accepts `1 ≤ W ≤ 22`,
`1 ≤ P ≤ 128` and `1 ≤ extra ≤ 320 - 2P`. Each extra pair needs
at most one additional bit in the five-word diagonals. The program
counts the right words separately by dynamic programming and checks
the traversal against that count. The Python reverse search
`python3 prize_boundary.py alternate --pairs 64 --extra 40 --width 14`
independently found the same 1,921,420 prefixes and zero survivors.
The low-first 256-bit result rests on the larger C++ computation.
