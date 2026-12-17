# The fully protected Drum detects every change

Assume x agrees with the [period-13 field](../drum/README.md) C
at every site i < 25 at tick zero. With **any periodic eastern tail**,
the fixed 11001 detector at −4 through 0 eventually reports
**if and only if x differs anywhere from C**.

[Retreat.clock](../../../Rule30/HiddenTileDrumDecision.lean) gives a stronger
obstruction for Queue. Every Fast clock with this initial western
field triggers the detector regardless of the simulated program,
even without an eastern periodicity assumption. Moving the head
farther east or adding a long relay cannot give a negative instance.
This rules out this particular installation. The proof requires
the cold margin through site 24. Other initial interfaces and other
detectors remain open.

## Finite tests

For a right tail of period p > 0 starting at r ≥ 0, put R = r+13p.
[Retreat.finite](../../../Rule30/HiddenTileDrumDecision.lean) reduces the test
to comparison with C on sites 0 through R−1 in the initial row.
The executable Lean test is Retreat.decideAlarm for any Encoding.
[Retreat.byDeadline](../../../Rule30/HiddenTileDrumTail.lean) also proves that
any report occurs for the first time by tick 27R+134.

## Why a quiet orbit would be rigid

Write j for the first site differing from C at tick t, and put
q = (t+7j) mod 91. The [continuous receiver](../drum_full/README.md)
keeps j ≥ 16 under silence. Examine the three cells starting at j.

* A [724-node certificate](../../../Rule30/HiddenTileDrumRetreat.lean)
  forces an alarm for 304 of the 364 possible phase and prefix pairs.
* On the other 60 pairs, a phase cost V between 0 and 136 increases
  the lower bound on agreement at each step. For successive first
  discrepancies j and k with phases q and q′ the certificate gives
  7k + V(q′) ≥ 7j + V(q) + 12. All sites farther east are free.

Consequently [Retreat.Silent.fast](../../../Rule30/HiddenTileDrumSpeed.lean)
forces agreement at every nonnegative site i satisfying

~~~text
7i + 136 < 7·25 + 12t.
~~~

This describes agreement with a reference orbit. Information still
travels at most one site per tick. The proof also gives a finite
version when the detector stays silent through 7N+134 and i+t ≤ N.

Every fixed right-moving ray now agrees eventually with C forever.
A Queue tap reverses after a fixed number of ticks at every starting
time, incompatible with the field's odd period 91. For the periodic
tail result, take t = ⌊7R/5⌋. The tail still repeats every p sites
from r+t onward. The agreement interval contains a full common
period of length 13p there, forcing equality of the two whole rows.
At each phase sixteen cold output cells uniquely determine one old
bit by left permutivity, independently of the two eastern bits.
Rewinding therefore forces x = C at tick zero.

The Python generator uses the standard library and drum_absorption.py.
The Lean kernel checks its output independently.

~~~sh
python3 -m research drum_retreat | cmp - Rule30/HiddenTileDrumRetreat.lean
~~~
