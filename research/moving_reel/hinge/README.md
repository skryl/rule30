# One generated label controls the next counter instruction

Site 9 stores the outcome of an X test. After an idle slot, that
same physical bit chooses how to handle a zero Y input. The receiver
can report a halt or reject the very same challenge. Both tests,
the decision and the complete live answer occur on one Rule 30 orbit.

This covers the following [two-instruction fragment](../../../Rule30/MovingReelHingeSource.lean)
inside any finite two-counter program. Both initial counters are
arbitrary. R can be Q.

| Label | Operation | Positive exit | Zero exit |
|---|---|---|---|
| Q | Decrement X if positive | N | Z |
| N | Decrement Y if positive | R | R |
| Z | Decrement Y if positive | R | H |
| R | Any live instruction | | |
| H | Halt | | |

The distinction between N and Z matters precisely when Y is zero.
The four cells at −2 through 1 produce `0011` at tick 306 if both
inputs were zero. Otherwise these sites never produce the pattern,
at any tick from zero through the infinite future.

## The handoff

The initial word is the [Needle](../needle/README.md) encoding
`X^M Y^K Q`, where `M = 2^x` and `K = 2^y`. The fixed program
fragment and both runs are supplied. The installer omits one
mandatory token from each run, producing the following [Ballot](../ballot/README.md)
slots before the data.

```text
M−1 high       idle        K−1 high       low
X test         handoff     Y test         challenge
```

Each slot lasts 143 ticks. At offset 132 site 5 indicates presence
and site 3 gives the value. The first absence identifies the handoff.
The [receiver](../../../Rule30/MovingReelHinge.lean) has these properties.

* At tick `143(M−1)`, site 9 is high exactly when the chosen label
  is N. At tick `143M` it still has that value.
* For the same Y and the same arbitrary suffix, the whole western
  field through site 5 at the second entry is identical for either
  result. The first command changes the retained state.
* For Y zero the challenge arrives on both branches. State N blocks
  the alarm. State Z admits it. For Y positive the Y test can set
  the marker before the challenge.

In the separate [diagnostic](../../../Rule30/MovingReelHingeRun.lean), changing
only site 9 at tick 275 in the stopping case suppresses the report
forever and restores the stream boundary eleven ticks later. The two
ordinary instructions involve no edits.

## Output and scope

Every live run emits the complete canonical state for R on the site-3
port of [Clasp](../clasp/README.md). The raw replacement is
`X^M Y^K R R`. The even clock retains half of X, rounded up. If M
is odd the phase reverses for Y. Then a live result requires even K,
so the reversal preserves exactly the required count. The
[word proof](../../../Rule30/MovingReelHingeWord.lean) covers every magnitude.

For word length n and m program labels the [injective installation](../../../Rule30/MovingReelHingeInjective.lean)
uses exactly `L = n−1 + (3n+5)(floor(log₂(m+3))+2)` slots. It can
differ from the common fixed period-143 exterior only between
`−40−4576L` and `−40`.

Only the one-bit choice of the second instruction is returned here.
The Y inputs and the raw replacement stream are prepared from the
original tokens. The second command produces a complete selected
answer. Returning that answer for instruction R, even when R is Q,
is still open. In particular, the stopping time of this fragment is
fixed and the result does not handle an unknown number of iterations.

```sh
lake build Rule30.MovingReelHingeInjective
python3 -m research moving_reel_hinge 0 0 --edit
python3 -m research moving_reel_hinge 1 0
python3 -m unittest discover -s tests -p test_moving_reel_hinge.py
```

The finite replay reconstructs the needed cone by default. Add
`--full` for the complete patch. Permanent silence follows from Lean.
