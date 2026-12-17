# Two records choose which word to change

Install two natural numbers X and Y and an independent finite payload.
Number the binary records X₀, Y₀, X₁, Y₁, …, least significant first.
A physical test of two consecutive records decides which word changes.

| First bit | Second bit | Change |
| --- | --- | --- |
| 0 | 0 | Set the second bit to one |
| 0 | 1 | Set the first bit to one |
| 1 | 0 | Clear the first bit |
| 1 | 1 | Clear the first bit |

All other records survive. Neither the number of commands nor the
address range is fixed at input. Both arms occur at arbitrarily large
addresses on **every installed trajectory**. Both words can be
arbitrarily large at the same command.

The gate has an actual receiver. Between two samples its bit changes
exactly on the first line of the table. On a recurring family of
commands that bit goes from zero to one. It returns literally as a
selector during a later command. Changing just this completed result
in a comparison makes the later scan continue through its ordinary
stop and reverses an adjacent XOR.

This is a variable return on the [Gray register](../gray/README.md).
The raw Rule 30 evolution runs continuously. The observer tests two
candidate return dates, using the same two offsets before each.
The first successful test specifies the next command boundary.
The gate cannot inhibit the earlier rays or cancel intervening Rule 30
updates. The construction gives a particular dynamics on two words.
It has no freely programmable instructions or stationary halt detector.

## Example

```sh
make orbit_fast
python3 -m research compass_turn 0 0 --steps 8 --data 0
python3 -m research compass_turn --compare 0
python3 -m unittest tests.python.compass.test_compass_turn
lake build Rule30.CompassTurnEncoding
```

The two digits at a candidate are readings of one moving ray.
A slash separates successive candidates. The first pair of equal
digits accepts.

| Tick | X | Y | Rank | First address | Pairs | Changed | Next X | Next Y |
| ---: | ---: | ---: | ---: | ---: | --- | --- | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 | 01/00 | Y₀ | 0 | 1 |
| 78,624 | 0 | 1 | 3 | 2 | 01/00 | Y₁ | 0 | 3 |
| 874,368 | 0 | 3 | 12 | 0 | 00 | X₀ | 1 | 3 |
| 1,014,624 | 1 | 3 | 13 | 1 | 00 | Y₀ | 1 | 2 |
| 1,165,248 | 1 | 2 | 14 | 0 | 11 | X₀ | 0 | 2 |
| 1,326,240 | 0 | 2 | 15 | 4 | 01/00 | Y₂ | 0 | 6 |

In the second example the initial words are both zero and the payload
is empty. The first gate writes a one at tick 15,264, site 15,249.
The second command begins at 78,624. During that command the same one
is present at tick 328,608 on ray −15, its stop for Y₁. The next tick
toggles the adjacent ray. In a separate comparison, complementing
only that first gate output changes the stop to a pass and the adjacent
toggle to a hold. There is no assumption that the edited row is an
encoded pair.

## Two possible returns

Interleave X and Y to obtain the reflected Gray code of a unique
rank n. Let j be the first zero in the binary expansion of n and
write L = 2^j. The physical scan stops at tap j. The next two
binary bits of n are both zero exactly when records j and j+1
are both zero. These record values vary independently.

The candidate ranks are n+1 and n+1+2L. At n+1 the only changed
record is j. When the first test rejects, let m = n+L. At m the
first zero is j+1. From n to m only rank bit j has changed, so
records j and its predecessor, when present, have changed. The step
from m to m+1 toggles record j+1. Adding L to m+1 flips rank bit j
once more, restoring both earlier records. Thus the second candidate
differs from n in exactly record j+1.

Use the Gray device at physical launch number 9n+8. This spacing
allows the entire two-sample test to finish before either candidate.
The upper pattern preserves the two relevant records. In units of
the header clock P the time function is

```text
C(n) = 9(n+1) · (18(n+1)+1).
```

The tick difference between ranks n and m is P times C(m)−C(n).
Record j is physically toggled before the first candidate. The
corrected result arrives at rank n+L as the raw stop decision for
j+1. At that date the physical second receiver toggles precisely
when the first bit was zero. The direction from logical zero to one
is equivalent to rejection of the first candidate. On the short arm
this later observation lies at or beyond the return. On the long
arm the write finishes inside the command.

## The physical test

Use tap j+3 as a third, independent bit. One unit for the following
argument is 2L header clocks. Let B(k) be this raw bit k units after
the reference time C(L) minus 16 units. The tap has the exact law
B(k+4) = NOT B(k). Consequently an odd number of the four successive
differences B(k) XOR B(k+1) is one.

There is one exceptional difference. If it is one, sample its two
endpoints. If it is zero, sample the following three-unit interval.
In either case the samples differ exactly for a phase shift divisible
by four. Shift both samples by another four units if needed to make
the first reference bit zero. The two offsets are now fixed for this
board and address. This procedure uses only a forward calibration.

For n+1 = L(2u+1) and candidate number p starting at zero, the time
C(n+1+2Lp) is an integral number of units after C(L). That number
is congruent to u+p modulo four. Hence the first two samples differ
exactly when u is divisible by four, the joint-zero test above.
A second test after a rejection always accepts. All eight choices
of first bit, second bit and old receiver occur at each j on genuine
initial rows. The XOR law also holds with arbitrary replacements of
the receiver and every lower cell just before the test.

## Recurrence and feedback

From any rank the command sequence encounters arbitrarily large
j for which it visits, in order,

```text
2^j−1,  4·2^j−1,  15·2^j−1,  16·2^j−1.
```

The first command changes record j+1 to one. It stays one up to the
second command, where it is the stop for j+2. The third command
changes record j to zero. It stays zero up to the fourth command,
where the scan passes j+1. The third rank also has high set bits
in both words.

The first command's separate joint-zero gate has written a one at
tap j+3. On the second command's long arm, the scan stops at this
very tap. A one-cell replacement immediately after the first gate
changes the later decision for every j. The receiving cell's own
value can differ after the replacement. The intervention theorem
compares the XOR actions.

## Verification

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Turn`.
The input uses the Gray compiler with the rank adjustment above.
Both tails are fixed zero periods. An initial radius plus twice the
elapsed ticks suffices for the decoder to recover both words and the
payload given only its length.

| Modules | Results |
| --- | --- |
| [Logic](../../../Rule30/CompassTurnLogic.lean), [Step](../../../Rule30/CompassTurnStep.lean) | `inputs`, `all_inputs`, `far`, `change`, `acts` |
| [Quartet](../../../Rule30/CompassTurnQuartet.lean), [Clock](../../../Rule30/CompassTurnClock.lean), [Signal](../../../Rule30/CompassTurnSignal.lean) | `oriented_action`, `aligned`, `Panel.gate`, `Panel.first` |
| [Route](../../../Rule30/CompassTurnRoute.lean), [Arm](../../../Rule30/CompassTurnArm.lean) | `Panel.forward`, `transfer`, `short`, `long` |
| [Fence](../../../Rule30/CompassTurnFence.lean), [Visits](../../../Rule30/CompassTurnVisits.lean), [Retain](../../../Rule30/CompassTurnRetain.lean) | `attain`, `paths`, `both`, `farRetained`, `nearRetained` |
| [Edit](../../../Rule30/CompassTurnEdit.lean), [Feedback](../../../Rule30/CompassTurnFeedback.lean), [Options](../../../Rule30/CompassTurnOptions.lean) | `Panel.diagnostic`, `feedback`, `table`, `arbitrary` |
| [Observe](../../../Rule30/CompassTurnObserve.lean), [Loop](../../../Rule30/CompassTurnLoop.lean), [Encoding](../../../Rule30/CompassTurnEncoding.lean) | `Panel.choice`, `transition`, `simulation`, `unbounded`, `prepare`, `loop` |

The [replay](compass_turn.py) plans windows using the predicted
states and checks the decisions, whole decoded words, payload and
physical writes on a single unedited orbit. The right-moving frame
permits dropping rays strictly below all observations. The
[tests](../../../tests/python/compass/test_compass_turn.py) also compare complete small
installations, gate truth tables and the separate diagnostic.
The eight-command AVX-512 example reached tick 14,571,648.
The infinite claims come from Lean.
