# How long can Tap listen?

[Tap](../steer_standby_tap/README.md) detects the first low at
site 2 on visits spaced 18 ticks apart. Its unedited clock has a
finite listening window. **If visits 0 through 33 are all high, every
later visit is high too.** By tick 594 the first ten cells are then
`0x3ad` with the low bit at site 0. That word returns every visit,
whatever the eastern tail does.

Hence any first low is at tick 594 or earlier. Any first triple of
highs at site 0, spaced two ticks apart, finishes by tick 596. This
is a proved upper bound. It may overestimate the latest realizable
signal.

There are two distinct effects. An arbitrary aperiodic eastern tail
can coexist with silence forever. But after the lock, even changing
the entire tail at a visit cannot trigger this receiver, provided
the western clock and the ten protected cells remain intact.
The result concerns this clock with sites 0 and 1 initially set to
`10`. It leaves other clocks, receivers and tag encodings open.

## A time budget for every possible input

The proof uses 18 binary decision trees, one per phase. Each tree
reads a prefix of the actual current row beginning at site 0. The
longest path reads 60 cells. Each leaf holds a nonnegative integer.

* At phase zero, a high at site 2 with the clock ready and the
  ten-bit word different from `0x3ad` gives a budget from 1 to 594.
* At every ordinary tick, a positive budget below 1023 strictly
  decreases under Rule 30. The value 1023 labels branches the
  decreasing path cannot enter.
* The budget cannot reach zero between visits. At a quiet visit
  a zero budget forces the ten-bit lock.

That is enough to prove the result for every infinite eastern tail.
The trees only witness the bound. No tree is used by the physical
detector, which observes one site.

## Finding and checking the trees

The [generator](quick_library_steer_standby_tap_bound.py) starts
with ten-bit prefixes. At every tick it allows both values of the
unspecified next eastern cell. It excludes the lock and low visits,
then removes vertices without a predecessor or without a successor.
For vertices left in this graph, it splits the prefix by one more
bit and repeats the search. At width 60 no cycle survives. Putting
the discarded prefixes together gives a directed acyclic graph.
Its longest paths provide the budgets.

The correctness of the search algorithm is unnecessary for the
theorem. [Lean checks each tree](../../../Rule30/QuickLibrarySteerStandbyTapBoundRanks.lean)
using the [local Rule 30 equation](../../../Rule30/QuickLibrarySteerStandbyTapBoundSound.lean).
When the current bit is high, it masks the unknown bit to the right.
Otherwise the check covers both possible successors. The
[final proof](../../../Rule30/QuickLibrarySteerStandbyTapBoundLimit.lean)
combines strict descent with Tap's restoration and alarm theorems.
The theorem `Bound.finite` reduces the all-time alarm question to
the first 34 visits.

```sh
python -m research quick_library_steer_standby_tap_bound
python -m unittest discover -s tests -p test_quick_library_steer_standby_tap_bound.py
lake build Rule30.QuickLibrarySteerStandbyTapBoundLimit
```

Use `--lean` with the generator to reproduce all 18 packed trees.
The tests compare the definitions with the checked Lean constants
and verify rejection of damaged certificates.
