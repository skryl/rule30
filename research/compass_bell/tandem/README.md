# Two forward cursors and a record of disagreements

The [all-input Half detector](../half/README.md) also works with
two forward cursors and no coincidence tests. Both observe one
unmodified Bell space-time diagram. They advance together by 32 ticks
except that the second advances one additional strobe on each token.
The controller never measures their separation.

* Use the first cursor for the same blank records, one-record delay,
  physical gate and finite token transducer as before.
* At a token, after the extra strobe, compare the two rows starting at
  ray $-3$ and moving left until they differ. A ray $r$ on a row at
  ordinary tick $t$ means site $t+r$.
* Keep a mark at the deepest disagreement so far, initially ray $-2$.
  Set a flag if this token fails to beat the mark, including a tie.
  Clear the flag on a new record and move the mark to the new ray.
* At the end use the flag in place of the three-cursor coincidence
  result. The flag starts clear for the case of no tokens.

The new resource is a second retained spatial position alongside the
blank record. Both marks move monotonically left. The distance between
the cursors and the depth of their comparisons have no fixed bounds.
This receiver is external. The result is for the same nonregular
four-rule language on every input.

## Why the spacing works

On the $m$th token the gap between cursors is $m$ strobes. Let
$k$ be the exponent of two in $m$. The first disagreement is always
at the $k$th tap of the lower register, **regardless of where the two
cursors start**. Every site above this tap through the source returns
after a multiple of $2^k$ strobes. The tap itself complements after
an odd multiple of $2^k$. This applies to any two strobe rows in the
Bell carrier, with no restriction to launch times.

The taps move strictly left as $k$ increases. The disagreement sets
a strict record exactly when $m$ is a power of two. At a power of two
no smaller positive integer has as high a valuation. Otherwise the
earlier token numbered $2^k$ already reached the same ray. The retained
flag therefore reports a positive, non-power-of-two number of tokens.
Neither the tap locations nor $m$ are used by the measurement.

[Shift](../../../Rule30/CompassBellHalfShift.lean) proves the first-disagreement
and record laws. [Tandem](../../../Rule30/CompassBellHalfTandem.lean) proves the
all-input signal and its equivalence with the three-cursor detector.

```sh
python3 -m unittest discover -s tests -p test_compass_bell_tandem.py
python3 -m research compass_bell_tandem --replay 1 --tokens 257
python3 -m research compass_bell_tandem --replay 10
```

The positive and negative whole scans use the zero-payload instance.
Both traversals are checked against a single sequence of unedited
Rule 30 light cones. The separate 257-token component check supplies
uneven token spacings to test the depth comparison independently of
the four-rule program.
