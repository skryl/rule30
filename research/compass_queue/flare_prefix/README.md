# A generated first mark after arbitrarily many zero commands

Watch **0011 at sites −2 through 1** every ordinary tick from
installation. For the cyclic tag program `1,0` with phase 1 marked,
the [Flare](../flare/README.md) prefix construction gives an
exact detector on the empty tape and every input **0ᵗv**, with
t ≥ 0 and v a single bit. Phase numbers start at zero.

* On a final zero the detector is silent forever. This also holds
  on the empty tape.
* On a final one with t even, all t zeros and the final input one
  are unmarked. The phase-zero instruction appends one. Its first
  generated symbol is the first marked command, at step t+1.
* For t odd the final input one is itself marked at step t.

The encoding takes one inverse Rule 30 step per leading zero before
installation. The prefix length controls this preparation. During
the run there is no external command schedule, probe, or modification.
The detector is the same on every input.

**Scope.** Only the leading zero commands have unbounded count. They
cannot append. The encoding prepares their duration and the position
of the final [Queue](../fast/README.md) in advance. The result
does not identify a mark at an unknown time in a general computation.
The earlier commands of an arbitrary table could write new data or
keep running forever.

## Physical trajectory

The finite patch starts at site 9, has 35+103t cells and uses the
period-143 left exterior and a blank right exterior. There are two
separate parts to the simulation. Each leading zero consumes one
ordinary tick. The remaining one-symbol Queue uses four ticks per
strobe. The detector never changes.

| Observation | Final 0 | Final 1 with t even |
| --- | --- | --- |
| First t ordinary ticks | One zero per tick | One zero per tick |
| Next command | Empty after 12 ticks | Appends 1 after 196 ticks |
| Moving site 223+104t at tick t+196 | 0 | 0 |
| Shield | Permanent by t+9 | No |
| First low pair at site 12 | Never | 143+19t |
| First 0011 at sites −2 through 1 | Never | 1602+209t |

The moving write site is low on **both** branches. The false low
on the exhausted branch has no effect. In the positive run the
corresponding moving ray is high one tick before the write. At
the new launch it is the highest differing ray between a generated
one and a hypothetical zero with the same tail. This is tap 4.

In a separate diagnostic run, change only that newly written cell
from zero to one. The first 0011 is then at **3329+209t**. This
proves a 1,727-tick timing effect. The altered run still reports.
The comparison does not show that the generated symbol alone decides
whether any alarm ever occurs.

## How the prefix is installed

Set a = 9+104t. Place the Flare wall through a+3, then the same
fourteen-bit spacer 0x37AB in increasing-site, low-bit-first order.
At a+18 begin the retained suffix at tap 4. From that tap upward
the packed word is 0xA1D8 on one, 0xA175 on zero, and 0xA113 on
empty. The six-bit header 55 stores both instructions. The resulting
row is the destination after the prefix.

Compute t predecessors, solving each row from the blank right side
by the identity

```
x[i] = y[i+1] XOR (x[i+1] OR x[i+2])
```

for an output row y. On the periodic wall, an occurrence of 010
forces a one just to its left in every predecessor. Such occurrences
are close enough to bound the possible damage to the wall to 32
cells per inverse step. Moving the destination 104 sites per prefix
symbol compensates for the −39 phase change, since 104+39=143.
Thus the low contact at site 9 starts armed. The proof excludes all
earlier 0011s without knowing anything about the upper response.

## What the physical prefix records

A passive reader can locate the first departure from the wall and
the rightmost one. If k leading zeros remain, the difference of
their positions takes the following values.

| k | Distance | First six cells at the departure, packed |
| --- | --- | --- |
| 3m | 27+23m | 42 when k=0, otherwise 10 |
| 3m+1 | 30+23m | 41 |
| 3m+2 | 44+23m | 30 |

The finite inverse calculation allows every higher continuation.
At the first departure the word 42 appears exactly when all the
leading commands have completed. The distance gives k uniquely.
The rightmost one and the last sixteen cells then recover the
elapsed command count and final symbol. No step index is given
to this reader. Locating the two boundaries can require an unbounded
search. The four-cell stationary detector uses neither boundary.

## Why the restriction matters

Without the inverse prefix, keeping only tap 4 and higher identifies
some distinct input rows. In particular the short installation of
`001` equals that of `0`. The former reaches the marked instruction
at step three and the latter never does. The proof includes this
counterexample. The prefix construction gives those inputs different
patches. Its encoder only handles a sequence of zeros followed by
one final bit, or the empty tape.

## Replay and kernel checks

```sh
make orbit_fast
python3 -m research compass_queue_flare_prefix --word ''
python3 -m research compass_queue_flare_prefix --word 00000
python3 -m research compass_queue_flare_prefix --word 00001 --diagnostic
python3 -m unittest discover -s tests -p test_compass_queue_flare_prefix.py
lake build Rule30.CompassQueueFlareWidth
```

The [replay](compass_queue_flare_prefix.py) checks finite cones,
including the two moving boundaries and the ordinary four-cell word.
Permanent silence and the results for arbitrary lengths are kernel
proofs. All names below are under
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare`.

| Lean module | Result |
| --- | --- |
| [Rounds](../../../Rule30/CompassQueueFlareRounds.lean), [Closed](../../../Rule30/CompassQueueFlareClosed.lean) | Full upper evolution and entry into the permanent shield |
| [Load](../../../Rule30/CompassQueueFlareLoad.lean), [Copy](../../../Rule30/CompassQueueFlareCopy.lean) | Installation, actual Queue command, header and changed tap |
| [Signal](../../../Rule30/CompassQueueFlareSignal.lean), [Edit](../../../Rule30/CompassQueueFlareEdit.lean) | Three ordinary runs, the alias, and a separate timing diagnostic |
| [Back](../../../Rule30/CompassQueueFlareBack.lean), [Wait](../../../Rule30/CompassQueueFlareWait.lean) | Fixed exteriors, exact inverse preparation and quiet prefix |
| [Prefix](../../../Rule30/CompassQueueFlarePrefix.lean), [Verdict](../../../Rule30/CompassQueueFlareVerdict.lean) | `Prefix.simulation`, `Prefix.localized`, `Prefix.unbounded`, `Prefix.changed` |
| [Edge](../../../Rule30/CompassQueueFlareEdge.lean), [Rim](../../../Rule30/CompassQueueFlareRim.lean), [Width](../../../Rule30/CompassQueueFlareWidth.lean) | `Rim.previous`, `Prefix.entry` and `Prefix.decoded` |
