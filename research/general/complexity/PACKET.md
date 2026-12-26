# A stationary Rule 30 detector for two adjacent input cells

Write **00000** at sites 0 through 4 as the event. To test inputs
u and v, put them at sites −236−8576k and −235−8576k. Leave every other
site on the same period-67 wave, for any nonnegative integer k.
[Lean proves](../../../Rule30/SuccinctWestPairAlarm.lean) the following table.

| u | v | Word at tick 245 + 8576k | First event |
|---|---|---|---|
| 0 | 0 | 00000 | 245 + 8576k |
| 0 | 1 | 00000 | 245 + 8576k |
| 1 | 0 | 00000 | 245 + 8576k |
| 1 | 1 | 11010 | Never |

The observer can look for a word without checking any clock. This is
a physical NAND event. The all-high input leaves the background intact.
The theorem permits further occurrences after the first positive decision.

## Why the timing is exact

Let T = 245 + 8576k. The wave in order of **increasing** site, from
site −T, is the infinite repetition in both directions of

```
0101111011101001101011001110110001110101001011010101011010000111101
```

T changes by a multiple of 67, so the absolute phase stays fixed.
The input sites have offsets 9 and 10 in this word. In the frame
moving east by one cell per tick the update of each cell depends on
itself and its next two eastern neighbors. The eastern wave returns
in this frame after 536 ticks. A [checked table](../../../Rule30/SuccinctWestPairCode.lean)
of 11-bit states gives the first eleven rays for 16 successive returns.
[Induction](../../../Rule30/SuccinctWestPairLoop.lean) restores the entire
eastern half after 8,576 ticks, for any western continuation.

The [background excludes the word](../../../Rule30/SuccinctWestDockQuiet.lean)
at every site and tick. This rules out early detection while the detector
is still in its light cone. A [finite check](../../../Rule30/SuccinctWestPairRead.lean)
settles the final eleven ticks of approach and the word on arrival.

Put a list of pairs at these consecutive spacings, nearest first.
The first pair containing a zero determines the first firing, regardless
of every later pair. If every pair is 11, including the empty list case,
the detector stays silent forever. [The scan proof](../../../Rule30/SuccinctWestPairScan.lean)
derives both statements on the unmodified orbit. No scan of the list is
required to construct the initial row.

## The product drives another update

At time T the first two cells of the detector both contain u AND v.
On the original two-input row, [the next bit at zero](../../../Rule30/SuccinctWestPairExecute.lean)
equals NAND. Thus the actual bit agrees with the truth of the
all-time event proposition. Another tick gives u AND NOT v.

Place two more independent inputs b, z at −T−2 and −T−1 before
launch. At T the cells at −2 and −1 give b XOR (if z then u else
NOT v) and z. The same trajectory gives

    cell(0, T+1) = z XOR (u AND v)
    cell(0, T+2) = b XOR ((NOT v) AND ((NOT z) OR u)).

The two extra literals do not change the detector through T. Later
silence on the rejected pair is guaranteed here for the original
setting b=0 and z=1. For other settings these two formulas specify
timed observations.

## What is succinct here

Each [slot](../../../Rule30/SuccinctWestPairBlock.lean) has 8,576 physical
cells. Its binary grammar code uses 187 bits, including counts and tags.
[Joining](../../../Rule30/SuccinctWestPairJoin.lean) or [repeating](../../../Rule30/SuccinctWestPairTape.lean)
words preserves the exact detector interpretation. The decoder computes
the left boundary from the width and a fixed right edge. A single
variable pair preceded in arrival order by 2^n undisturbed slots takes
[2n + 381 bits](../../../Rule30/SuccinctWestPairDelay.lean) in that grammar.
It has the same orbit as two literals placed at a binary offset. The
exponential delay comes from distance. The list test itself is simple.
There is no increased hardness claim for ordinary prediction or any
claim that the scan implements an unbounded source machine.

## Two related launches

* A [seven-cell register](../../../Rule30/SuccinctWestPacketRun.lean)
  has layout g, f, u, v, r, u, 0 with a different phase. Every 536 ticks,
  f becomes f XOR (u AND v) and g becomes g XOR f XOR NOT(v XOR r),
  using the old values. After two rounds f is restored and g has
  absorbed the product. The first occurrence of [0010000 at sites 6
  through 12](../../../Rule30/SuccinctWestPacketMark.lean) marks arrival
  on both outcomes. A reader still needs site zero to know the result.
* A [20-cell block](../../../Rule30/SuccinctWestDockCode.lean) uses
  001010011110000uv0u0 with a [common western prefix](../../../Rule30/SuccinctWestDockLaunch.lean)
  prepared from the fixed 11 trace. For D = 1,444 + 68,608k the prefix
  has length 3D. [Lean traces the product](../../../Rule30/SuccinctWestDockCause.lean)
  through sites −894 at D−908, −359 at D−372 and zero at D. Each
  intermediate input is essential in its own light cone. On rejection
  an alternating western half pins zero high forever. This gives
  [all-time detection](../../../Rule30/SuccinctWestDockAlarm.lean) with
  explicit intermediate handoffs, at the cost of a growing preload.

## Reproduction

From the repository root, run

```sh
make orbit_fast preload_fast
g++ -std=c++17 -O3 -Wall -Wextra research/general/complexity/pair_search.cpp -o /tmp/pair_search
/tmp/pair_search avx512 24 4288 | sort -k4n
python -m research.general.complexity.packet --backend avx512 --deep
python -m unittest discover -s tests/python/general -p test_complexity_packet.py
```

The [search](pair_search.cpp) tries all 67 phases, two originally high
sites with offsets 1 through 23, and dates 24 through 4,288. It requires
the first firing at that date for each positive NAND case and a high
site zero on 11. Columns give the rotation of the phase supplied by
command 8, both offsets, and the date. AVX-512, AVX2 and scalar search
agree on 44 candidates. The first by date is 12, 9, 10, 245.
The search alone does not establish a return period.

The [physical replay](packet.py) uses orbit_fast throughout and
preload_fast for the 20-cell prefix. Both vector backends agree on
all 32 seven-cell assignments for k = 0, 1, 3, all four 20-cell cases
for k = 0, 1, all four sparse cases and all sixteen two-update
programs for k = 0, 1, 2, plus list examples. The all-time conclusions use induction in Lean.
