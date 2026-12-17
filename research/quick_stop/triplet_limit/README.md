# Why the three-bit queue needs a new length flag

[Step through all seven tests](https://rule30.computer/#circuits?demo=growth&mode=triplet&word=LIMIT&t=0)
or [jump to the failed test](https://rule30.computer/#circuits?demo=growth&mode=triplet&word=LIMIT&t=66).

[Triplet](../triplet/README.md) puts the first three bits at fixed sites.
When at least three items remain, sites 12 and 14 both read zero.
That particular signal has a sharp lifetime under the eleven-tick clock.

**At most six consecutive missed trials can have both sites low.**
This holds for any armed row, with six prescribed eastern sites and
no restrictions farther east. The seed `0x3fe44974e`, packed with
site 1 in its low bit, attains six at ticks 0 through 55. Site 12
goes high at tick 66. This example establishes the flag lifetime
alone. It carries no claim about six working queue operations.

## The obstruction appears at length four

Take the current cyclic tag table `(ε, 01)` and any input `a1b1`.
Every second item is a one, so every pair of steps deletes two
items and adds another `01`. The first seven queues have lengths
`4, 3, 4, 3, 4, 3, 4`. The required seven misses with both flags
low cannot occur. No amount of extra space in the initial row,
additional data sites or changes to the write gate repair that conflict.

Every cyclic tag step removes at most one item. Consequently any table
using the same timing, missed trials and length flag is limited to
eight items at the start. A nine-item input would still have at least
three items at its seventh command. Eight is an upper bound. The
construction covers all inputs through length three for its specific table.

A different length signal, a different schedule or another oscillator
could avoid this obstruction. The result leaves unbounded stationary
queues and universality open.

## How the bound is checked

The [generator](quick_stop_triplet_limit.py) starts from every compatible
prefix through site 19 and allows a fresh unknown bit from site 20
on every tick. This overestimates what any genuine orbit could do.
At command boundaries it discards every prefix with a hit or a raised
flag. The successive surviving counts are
`1600, 295, 144, 87, 60, 15, 0`.

A backwards pass shortens each prefix where possible. The resulting
[3,702 states](../../../Rule30/QuickStopTripletLimitTable.lean) include both
choices of the next unknown cell. Lean checks each transition and the
coverage of the initial rows, then [proves](../../../Rule30/QuickStopTripletLimitReach.lean)
that any genuine seven-command history would reach an empty set.
[The consequences](../../../Rule30/QuickStopTripletLimit.lean) include the
six-command example, the general bound and the four-bit counterexamples.

```sh
lake build Rule30.QuickStopTripletLimit
python -m research quick_stop_triplet_limit
python -m unittest discover -s tests -p test_quick_stop_triplet_limit.py -v
```
