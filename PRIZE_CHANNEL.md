# Problem 1 · How much does the 14-cell channel exclude?

The 14-cell right channel **admits every 3/5 gap sequence with no
adjacent threes**. Consequently it admits every sequence satisfying the
locked 3/5 restrictions in [PrizeThree.lean](Rule30/PrizeThree.lean).
Even the 30-cell channel has nonperiodic paths satisfying those restrictions
and the quantitative repetition bounds below. The open step is to decide
whether a finite left half can match such a path.

## Reference and independent check

The channel and the reduction `Q01Right` are from
[lhallee/rule30-open, ChannelLanguage.md](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/ChannelLanguage.md)
and its [Lean definitions and proofs](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/PeriodTwo/ChannelLanguage.lean)
at commit `a3b4a64f8423bbc8380149a021f39e528b4ea189`. The Lean file's
Git blob SHA is `72194551f299d77ff0bd8b2ed3328659908e4fb2`.

Our [Python check](prize_channel.py) reconstructs the transition graph
directly from Rule 30. It uses only the standard library.

```sh
python3 prize_channel.py --wide
python3 prize_channel.py --paths
python3 -m unittest discover -s tests -p test_prize_channel.py -v
```

With the reference file available locally, run
`python3 prize_channel.py --lean path/to/ChannelLanguage.lean` to compare
all 16,384 ranks against its five bitmaps. All ranks agreed at the pinned
revision. In increasing window order, one byte per rank, their SHA-256 is
`08ed84bd2193216185302af960151fc31e0bd657606a70a17f9538dddff52092`.

At each white center tick record the next 14 cells to its right, nearest in
bit zero. Take two Rule 30 steps with center white then black and independent
exterior bits. Starting with every window, repeatedly take the set of all
successors. Image 19 has 2,437 windows. Image 20 has 2,436 and equals its
own image. This is the reference limit set `E14`. Every path has entered
it after 20 double steps, including paths from arbitrary right halves.

## Which restrictions follow?

Read bit zero at every double step to get `q`. A gap records the distance
between consecutive ones. For example, `35` denotes successive gaps 3 and 5.

* All paths in `E14` have gaps in 2..5 and satisfy `Phase.sticky` from
  [CenterAlternating.lean](Rule30/CenterAlternating.lean). The absent
  pairs are exactly `23`, `32` and `34`. Among words using only 3 and 5,
  all through length five occur. The only missing six-gap word is `353353`.
* Two exclusions hold even before entry. Starting from all 16,384
  windows, `353353` has 52 possible endpoints. After just one double
  step it has none. The word `5553353` is already impossible at the
  initial low tick, even though its proper factors `555335` and `553353`
  both occur inside `E14`. This tests the whole word directly. The
  separate rule excluding fours and double twos after `33` leaves the
  suffix `53` unrestricted. Independent width-18 kernel checks in
  [PrizeThree.lean](Rule30/PrizeThree.lean) prove `Phase.no_353353`
  and `Phase.no_5553353`. The theorem `center_period_two_no_switch_words`
  transfers both exclusions to the immediate left neighbor.
* The 2,005 states reachable from 407 form one strongly connected,
  forward-closed component. It also excludes `42`, `43`, `44` and `54`.
  Inside it every four with neighbors must lie between a two and a five.
  Iteratively removing states without a successor outside this component
  leaves just nine outside states capable of staying outside forever.
  Their only continuing gap is four. Thus every non-eventually-periodic
  response eventually enters the 407 component. This gives no fixed entry
  deadline for that component.
* The stronger restrictions in [PrizeGaps.lean](Rule30/PrizeGaps.lean) and
  [PrizeThree.lean](Rule30/PrizeThree.lean) eliminate genuine channel paths.
  After each of `33`, seven fives, `53535`, or eight threes followed by a
  five, the union of the future sets of its endpoints is still the full
  407 component. It contains `22`, `4`, `33`, `3553` and `3535353`.
  Therefore these triggers alone in the 14-cell graph cannot enforce
  the permanent exclusions proved for actual trajectories.

## A complete family of return paths

The following paths are sequences of width-14 windows. Each neighboring
pair is one double step. The command `--paths` gives the two exterior
bits for every edge. Every vertex below lies in `E14` by repeating a
closed walk containing it.

| Path | Gaps | Windows |
|---|---|---|
| Short | 35 | 407 1562 6632 4967 1486 9884 2618 2424 407 |
| Enter | 3 | 407 13850 7656 15975 |
| Loop | 5 | 15975 9358 92 8554 7656 15975 |
| Exit | 55 | 15975 1166 8284 6506 8680 8039 13262 9884 2618 2424 407 |

To return to 407 with a three then `r` fives, take Short for `r=1`.
For `r≥2` take Enter, repeat Loop `r−2` times and take Exit. Arbitrary
concatenations work. One may start partway through a return or stay on
Loop for an infinite final stretch of fives.

There is also a direct three-state construction in
[PrizeChannel.lean](Rule30/PrizeChannel.lean). At every high sample
choose 407 for a gap of three, 871 for a five immediately before a three,
or 15975 for a five before a five. The tests check all five required
connections. A three from 407 reaches either 871 or 15975, a five from
871 reaches 407, and a five from 15975 reaches either 871 or 15975.
The Lean theorem `Channel.compatible` starts at a high. The theorems
`Channel.of_locked` and `Channel.locked_tail` give a compatible path
from a high within the first five samples of a locked tail. To include
the zero to four preceding low samples in the graph as well, take
the last required edges of an incoming five. The incoming routes
`871 → 407`, `15975 → 871` and `15975 → 15975` each have four
intermediate lows. The Python tests cover all fifteen combinations.

## A nonperiodic response surviving width 30

Start at the width-30 window 149430679. Let `S_r` be all endpoints after
a gap of three and then `r` fives. The `--wide` run finds `S_17 = S_15`.
The same operation takes each set to the next, so they repeat every two
steps thereafter. Through `r=16` the starting window belongs precisely
to `S_7, S_9, S_11, S_13, S_15`. Thus **every odd r ≥ 7** gives a closed
walk. Its vertices automatically lie in the width-30 limit set.

For a particular example concatenate blocks of one three and either seven
or nine fives. Use seven when the block index starting at zero has even
binary digit sum, and nine otherwise. The blocks have 38 or 48 samples.
They satisfy all the locked restrictions, repeatedly trigger the seven-five
condition, and have a switch from five to three at least every 48 samples.
The function `example` generates prefixes.

In fact for all `k≥0` and `d>0` there is a mismatch
`q[j] ≠ q[j+d]` at some `k ≤ j ≤ k+d+98`. Here is a direct argument.

1. The binary digit-sum parity sequence is overlap-free. If a block
   of length `2p+1` has period `p` with `p` even, take every other bit
   from its start to get a block with half that period, possibly
   complemented. For odd `p` the first and last bits of the first
   `p+1` samples agree, so there is an equal adjacent pair. It repeats
   `p` places later at the opposite parity. This is impossible since
   bits at indices `2i` and `2i+1` are complementary.
2. The word `1001` in `q` marks exactly the starts of the blocks.
   Take the first marker at or after `k`, at position `s≤k+47`.
   If all comparisons in the stated range agreed, the marker indicators
   at `u` and `u+d` would agree for every `s ≤ u ≤ s+d+48`, including
   all four bits needed for each test. Thus `s, s+d, s+2d` are markers.
   The marker spacings from `s` to `s+d` repeat twice, and the first
   spacing repeats once more. This contradicts step 1.

For a hypothetical onset `T≥196` with the original left edge at the
center, this mismatch deadline satisfies the inequality in `Phase.breaks`.
The regular pattern of fives at any high sample must also fail within
48 pairs, so the duration `L` in [PrizeFive.lean](Rule30/PrizeFive.lean)
is at most 96 ticks. For the same `T` this satisfies its duration bound.

These witnesses use fresh exterior choices. They need not lift to one
right half. They provide no finitely supported left half satisfying
`InX` and matching the response, so they neither refute nor prove
`Q01Right`. The wider graph count is discussed in
[PRIZE_COMPONENTS.md](PRIZE_COMPONENTS.md).
