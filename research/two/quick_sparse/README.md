# Sharp small readouts for the stationary counter mixer

The [three-loop program](../quick/README.md) admits four consecutive
zero cells as its stationary detector. A two-tick test needs only
three readings across two sites. Either site alone also suffices
with three readings further apart.

Let `D` be the original spatial report tick. Each row below defines
a predicate to scan at **every** starting time. On a halting input
it succeeds at exactly one time. On a nonhalting input it never
succeeds. The completion tick includes the wait for the last sample.

| Sites | Required samples, offsets from start | Start | Completion |
|---|---|---|---|
| 0 to 3 | All zero together | D−1 | D−1 |
| 1 and 2 | Site 1 zero now, both zero one tick later | D−1 | D |
| 1 | High at 0, 5, 22 | D+1 | D+23 |
| 2 | Low at 0, 17, 25 | D−17 | D+8 |

The first two predicates are equivalent on any Rule 30 trajectory.
If site 1 is low, the next sample on site 2 is the OR of sites 2
and 3. If both are low too, the next sample on site 1 equals
the current sample on site 0.

[TwoQuickSparse](../../../Rule30/TwoQuickSparse.lean) checks packed 480-tick
histories, covering all consecutive command pairs and both incoming
registers, even across boundaries. It proves the full-time statements
for arbitrary controller streams.
[TwoQuickFour](../../../Rule30/TwoQuickFour.lean) also proves the complete
positive-duration instruction simulation with detector `0000` at site
0 and the same finite-patch input.

## Why three probes

Consider any predicate of two bits at any nonnegative lag, with
each probe taken from either column 1 or 2. On the single nonhalting
input `(0,1)` every possible pair already occurs. The proof even
permits choosing the second delay and column from the first sample.

[TwoQuickWitness](../../../Rule30/TwoQuickWitness.lean) packs the final two
commands and three blank slots. Their blank continuation reduces
every lag to one below 720. [TwoQuickSharp](../../../Rule30/TwoQuickSharp.lean)
checks 19 possible starting ticks, enough to witness all admissible
pairs for all these lags simultaneously.

For three probes on a single column, [TwoQuickSpan](../../../Rule30/TwoQuickSpan.lean)
proves the minimum elapsed spans of 22 and 25 ticks, allowing any
predicate of the bits. On site 2 the nonhalting input realizes every
triple at every shorter span. On site 1 the only missing shorter
patterns are three high bits with offsets `(0,2,11)`, `(0,7,21)`
or `(0,8,17)`. None can occur on any legal controller stream.

These bounds concern a fixed test started at every tick. An external
clock, a stateful decoder or different physical sites require separate
arguments.

```sh
lake build Rule30.TwoQuickSpan
python -m unittest discover -s tests -p test_two_quick_sparse.py
python -m research two_quick_sparse 2 0
```
