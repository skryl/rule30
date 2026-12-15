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
