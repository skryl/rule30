# A Mealy output and the next state on one path

A four-state Mealy machine reads one bit d in state (A,B). It returns
an output H(d,A,B) and moves to the state F(d,A,B). The output can
distinguish old states even when the transition merges them. Both
functions can be arbitrary.

One unedited Rule 30 orbit now makes those observations possible on
a single path. Choose any initial pair, binary stream and transition
table. The table F can also vary from step to step according to a
prescribed program. A fixed detector sees the input and both live
state bits **simultaneously**, so it can apply any chosen output
predicate H. A second detector on the same path reads both bits of
the new state. The row is independent of the choice of H.

## The 125-cell window

At every tick t use x(t) = −12 − floor(6t/13). Compute the integer
whose bits from least to most significant are the 45 current sites
x−38 through x+6. The two detectors test distinct values.

| Integer | Observed bits | Only matching dates |
|---:|---|---:|
| 9938641800340 | d at x+46, A at x+86, B at x+76 | 7247 + 94380j |
| 23943106602816 | New pair at x+76 and x+81 | 93047 + 94380j |

The first matcher uses 48 raw sites in the window from x−38 to x+86.
It fires with a positive output exactly when

    t = 7247 + 94380j    and    H(d_j,q_j) = 1.

Here q₀ is the startup pair and q_{j+1} = F_j(d_j,q_j). Every other
tick, including startup, is ruled out. At the input date, x+57
also equals d XOR (A AND B) before applying any external predicate.
At the second date, the observed pair is q_{j+1}. The next input
display shows precisely these two generated values as its operands.
Neither the path nor the tests branch on history. Fixed-phase samples
at the two periods in the table also work without marker comparisons.

[The main theorem file](../../../Rule30/DrumEastLampMealy.lean) proves
`clock`, `before`, `hits`, `resultClock`, `after`, `accepts` and
`reuse`. The local predicate H is part of the observer. The update F
is performed by Rule 30. The machine has two active state bits and a
preloaded input stream.

## Keeping the old state visible

The compiler uses eleven [Lamp](../east_lamp/README.md) slots per group.
The first two perform these reversible operations for a fixed d.

    (A,B) → (B,X) → (X,Y)
    X = A XOR (B AND d)
    Y = B XOR X XOR d

The first operation displays the three unmodified bits together. The
second reads d from initial site −23086 − 137940j. The western
encoding can contain further copies and depends on earlier input
calibrations. Startup bits occupy sites +209 and +219. The east
from +698 can be arbitrary.

To recover the old pair in the truth table, compute B = Y XOR X XOR d
and A = X XOR (B AND d). The [nine-slot compiler](../east_lamp_double/README.md)
therefore needs only the original F with this inverse substituted.
The [program proof](../../../Rule30/DrumEastLampMealyProgram.lean) checks
the inverse, the raw input site and the complete state trajectory.

A front operation can use either of two pin polarities. Reversing
both the pin and the suffix polarity leaves the written bit unchanged.
The compiler reserves the positive front mark for the opening operation
of a group. The [guard proof](../../../Rule30/DrumEastLampMealyGuard.lean)
excludes it at every other date, including all ordinary gates, all
other conditional routes and all ticks between instruction boundaries.
The final XOR remains the unique second mark.

## Finite words and replay

[Finite](../../../Rule30/DrumEastLampMealyFinite.lean) gives exact all-time
classification for both detectors on an eventually periodic west
and a blank east. On a patch with blanks outside
[−10641 − 137940n, 697], both guarantees hold from tick zero through
7247 + 94380n.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_mealy 10 --a 0 --b 1
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
lake build Rule30.DrumEastLampMealyFeedback
```

The example scans all 196,008 ticks through 196007. It uses increment
on one and reset on zero, with A the low counter bit.

| Tick | Observation |
|---:|---|
| 7247 | Input 1, state 01 |
| 93047 | New state 11 |
| 101627 | Input 0, state 11 |
| 187427 | New state 00 |

For H(d,A,B) = (NOT d) AND A AND B the sole positive hit is 101627.
A detector reading only the post-reset pair 00 could not distinguish
which state the reset consumed.

In a separate [causal comparison](../../../Rule30/DrumEastLampMealyFeedback.lean),
change the generated second port at tick 96252, site −43919. The
input display at 101627 now shows state 10 on the same input 0, so H
does not fire. Both runs still end in 00. The theorems `futureInput`
and `future` prove the corresponding updated state trajectory for
every later display and result date under any sequence of tables.
[The replay test](../../../tests/python/drum/test_drum_east_lamp_mealy.py) checks this change
on the actual orbit.

All new theorem names belong to
`Rule30.DrumEast.Lamp.Branch.Mealy`.
