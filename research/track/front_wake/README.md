# A quiet Wicket cannot keep returning to a fixed periodic tape

Fix any starting site d and positive spatial period p. There are
explicit finite bounds T and R, independent of the data. If a
[Wicket](../../coupler/wicket/README.md) at a is ready at tick zero and stays
quiet, then at **every ordinary tick t ≥ T** there is a mismatch

```text
x(t, i) ≠ x(t, i+p)    for some d ≤ i ≤ R.
```

The initial east can be arbitrary. The interval is fixed once a, d
and p are fixed. No claim is made about a moving interval or an
unbounded sequence of spatial periods.

## A finite warning about the alarm

[Wake.safe](../../../Rule30/TrackFrontWakeResult.lean) needs quiet only until
tick t−K, where K is the larger of zero and d−a+32. If the whole
interval does repeat at a late tick, the [first low](../../../Rule30/TrackFrontWakeEscape.lean)
already occurred by tick t−K. For d ≥ a+3, the three-tick `010` alarm
at a−14 has therefore already completed by tick t. The receiver
itself uses that fixed temporal signal. The long spatial comparison
is a mathematical consequence and supplies no reverse implication.

A second consequence concerns possible limit rows. No row with
a spatially periodic eastern tail, including the original prepared
finite patch, can be approximated arbitrarily closely at arbitrarily
late quiet times. The conclusion applies to a limit along any
subsequence. It rules out reloading the entire preparation to
increasing precision. A bounded gate can still return on a growing
and changing storage region.

## Why the interval is finite

* [Reconstruction](../../../Rule30/TrackFrontWake.lean) works backwards one
  tick. Two predecessor cells together with a known output determine
  the next cell west. Among five pairs spaced p apart, two coincide.
  The preceding row thus repeats from d−1 with a period at most 4p,
  sacrificing at most 4p comparisons from the eastern end.
* [Synchronization](../../../Rule30/TrackFrontWakeKey.lean) prevents that
  period growth once the left endpoint has reached a−32. Every Flare
  phase has a spatial `010` in those 32 sites. In a Rule 30 output,
  `010` forces a predecessor one just to its west. One more output
  fixes the preceding bit. Copying the pattern near the eastern end
  gives equal predecessor pairs **exactly p apart**.
* [Iteration](../../../Rule30/TrackFrontWakeLift.lean) first moves back K ticks
  to reach the synchronized region. Further steps keep the same
  period and extend its left endpoint west by one cell per tick.
  Eventually [the first disagreement](../../../Rule30/TrackFrontWakeLimit.lean)
  with Flare at a contradicts that spatial repetition. Starting the
  argument at an earlier ready visit covers all possible tick residues.

One sufficient choice of bounds, using integer arithmetic, is

```text
K = max(0, d−a+32)
M = p · 4^K
T = K + M + 143
R = a + (M+153)(M+4) + 4p(4^K−1)/3
```

These bounds are large. The proof uses recursive expressions for
the power and geometric sum. [Independent tests](../../../tests/python/track/test_track_front_wake.py)
check the Flare marker, the inverse constraints for all patterns of
periods one through eight, and native forward replays of inverse words.
This restriction does not decide whether any Wicket stays quiet forever.
