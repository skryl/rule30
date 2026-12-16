# At most one doubling per three inverse ticks

A small orientation check improves the [two-step western period
bound](DOUBLE_RELAY_BOBBIN_TRACK_POST_FOLDBACK.md). If a Rule 30
orbit at tick t has period p on all sites j < −a, take any multiple
m of p divisible by 24. If the tail contains both bits, divisibility
by 8 suffices. Then its initial row has period q at all j < −A with

```
q = m × 2^ceil(t/3)
A = a + 16 (q − m).
```

The exponent applies to arbitrary durations and arbitrary eastern
continuations. On the [permanent Flight receiver](DOUBLE_RELAY_BOBBIN_TRACK_POST_BUGLE_FLIGHT.md),
one pair a,p with `0 < p` and `a+p ≤ 138629 + 2^277256` works for
every positive distance K. Its western period can be chosen as
`24p × 2^ceil(64360 K/3)`. The preperiod is at most
`a + 16 (q − 24p)`. The proof keeps the same gate values and exact
24-sample detector at −884. It also applies to any finite prefix
before a fixed recurring Bugle program.

The common property is divisibility between the lengths. The
western words can still vary. No single physical periodic background
for arbitrary flights followed by permanent storage is established.

## The remaining case after two steps

Write x, u, z, y in chronological order, one tick apart. Assume y
contains both bits and repeats with period p divisible by 8 on its
western tail. Then z and u have period 2p far enough west. A single
pullback from u gives period 4p for x. If z already has period p,
the two-step bound applies directly to x.

Suppose instead z lacks period p and x lacks period 2p, even
arbitrarily far west. Keep the following at a running position j.
A state at i consists of the bits at i and i+1.

| Row | Recorded information |
| --- | --- |
| z | Ordered states at j+1 and j+1−p |
| u | Corresponding states at j and j−p |
| x | Comparison of states at j−1 and j−1−2p |
| x | A second comparison translated p sites west |

All three comparisons must remain distinct. An equality would
propagate to every site farther west. Moving one site west uses
a single bit y(j+1), then the two recovered bits of z, then the
two recovered bits of u. After p movements the two branches have
exchanged positions. The last two comparisons exchange because x
has period 4p and their ordering within each pair is immaterial.

## The certificate

Number the binary states 00, 01, 10, 11 by 0 through 3. For
distinct states, comparisons surviving another step have three
classes, namely 01, 02 or 03 together, and 12 or 13 together.
The pair 23 always merges. Sorting the two z branches gives
`3 × 4 × 4 × 3 × 3 = 432` cases. Each case takes one byte.
Sorting past an exchange changes orientation by four modulo eight.

The [Lean checker](Rule30/DoubleRelayBobbinTrackPostFoldbackThirdLabel.lean)
verifies the table for **every actual transition**. The high five bits
give a height, the low three an orientation. At each step either
height strictly decreases or it stays constant and orientation
advances by `height mod 2` modulo eight. Swapping the two branches
preserves height and changes orientation. A traversal of length p
divisible by eight cannot do this. A decrease is irreversible, while
without a decrease the orientation returns to its starting value.
This excludes the last case and leaves period 2p for x.

The Python replay reconstructs the bytes from the directed graph.
It groups mutually reachable states, gives lower levels to components
reachable from the current one, and assigns orientation along each
component. The unique four-state cycle advances the orientation.
The other components allow a fixed orientation. The resulting
517 transitions all pass, and the regenerated 432 bytes agree with
the integer in Lean. Correctness only needs the kernel-checked table.

## Verification

Lean uses namespace `Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third`
and file prefix `Rule30/DoubleRelayBobbinTrackPostFoldbackThird`.

| Modules | Key results |
| --- | --- |
| Label, Path | `table`, `orient`, `path`, `separated` |
| Group, Lift | `progress`, `exchange`, `forced`, `live`, `three` |
| Bound | `iterate`, `mixed`, `compressed` |
| Flight | `budget`, `program`, `chain`, `allDistances`, `installs` |

```sh
lake build Rule30.DoubleRelayBobbinTrackPostFoldbackThirdFlight
python3 -B double_relay_bobbin_track_post_foldback_third.py --labels
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_post_foldback_third.py
```

The tests trace every eight-bit output loop with all 64 choices of
three eastern predecessor pairs. The example `0011` and pairs
`000` gives successive periods 4, 8, 8, 16. It shows why the
three-step argument needs a multiple of eight when the initial
comparison period is four.
