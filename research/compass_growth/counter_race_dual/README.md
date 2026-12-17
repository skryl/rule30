# A second halting decision after the first comparison

The [selector comparison](../counter_race_select/README.md)
can now pass control to a second physical decision, still using
the same stationary **0011 at sites −2 through 1**. If Y runs
out with its selector high, the ordinary program keeps decrementing
X. Each additional decrement uses the same five sites. X can
then halt or continue into unbounded growth.

## Try one launch three ways

```sh
lake build Rule30.CompassGrowthCounterRaceDualTwice
python3 -m research compass_growth_counter_race_dual 2 1 --bit 1 --backend python
python3 -m research compass_growth_counter_race_dual 2 1 --bit 1 --flip-y --backend python
python3 -m research compass_growth_counter_race_dual 2 1 --bit 1 --flip-y --flip-x --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_dual.py'
```

| Diagnostic applied to the same seed | First detector hit |
|---|---|
| None | 9222 |
| Flip the computed Y terminal at tick 44, site 4589 | 18473 |
| Also flip site 12 at tick 18446 | Never |

The ordinary run uses no interventions. The second experiment
preserves the input label, both register fields and all other
sites of the tick-44 row. It changes the Y exit from halt to a
drain of X. At tick 9250 the five X pins say positive. At tick
18446 they give a fresh zero and a stop signal. The third
experiment changes one of these five pins. That changes only
site 13 in the **entire next row**. No new launch is constructed
between the two changes.

The independent amounts matter. Try `4 2 --bit 1` for an unedited
Y exit into two further successful X decrements, followed by a
zero that continues into growth. Try `1 2` for an X halt before
Y runs out. Add `--legs 1` to follow a continuing transfer.

## Actual pin readings

Write L(i) = 22 × 2^i, B(i) = 209 L(i) + 26 and T(i) = B(i) + 29.
Index i counts prior successful X decrements.

At tick B(i) − 1 inspect sites 0, 1, 2. The triple 100 writes
a one at site 1, completing the stationary alarm on the next
tick. This is the low Y zero. Otherwise the triple is 101.
In this case inspect sites 9 + 104 L(i) and 10 + 104 L(i).
They agree on high Y zero and disagree on positive Y. Doubling
gives enough room to see a pure reference there on every positive
test, even if the longer Y line has already emitted its own wave.

At tick T(i) − 1, if the program is still running, inspect the X
test at the fixed sites 10 through 14. Its output appears one
tick later.

| X test | Sites 10–14 | Next sites 11–13 |
|---|---|---|
| Positive | 11010 | 001 |
| Zero and continue | 01010 | 101 |
| Zero and halt | 01110 | 100 |

On a halt, the low bit at site 13 releases a pulse that hits the
detector 26 ticks after the write. On a continuation, the high
bit protects the detector forever. Both the first-hit and
infinite-silence guarantees include every ordinary tick.

## The ordinary 84-label machine

The comparison uses two Boolean copies of each Y and X test.
A further drain label tests X alone. All five labels carry a
phase r in 0 through 12. Initially r = 2. Each successful X
decrement updates r to 2r modulo 13. The remaining labels are
one refund, one bonus, one halt and the sixteen labels of
[joint growth](../counter_joint/README.md).

| Instruction | Positive | Zero |
|---|---|---|
| DECJZ Y | Decrement Y, toggle the selector and enter the X test | Halt on low or enter the X drain on high |
| DECJZ X | Decrement X and return to the Y test | Halt on low or refund one Y and start the fast transfer |
| Drain with DECJZ X | Decrement X and repeat | Halt on low or add one X and start the slow transfer |

For input X, Y and selector b, the outcomes are ordered.

1. If Y ≤ X and b equals Y modulo 2, halt with first hit B(Y).
2. Otherwise if X modulo 12 belongs to {1, 2, 3, 5, 7, 10},
   halt with first hit T(X) + 26.
3. Otherwise the fast transfer starts with Y − X when X < Y.
   The slow transfer starts with one X when Y ≤ X.

The residue test is a property proved about the physical line
and a fixed control table. The encoder does not evaluate it.

## Where the two bits come from

The initial nonnegative half depends only on Y and b. Begin
with 22 identity gates, then double the number of gates Y
times. Each extension starts with a complement and otherwise
uses identities. At tick L(i) the live bit is at
13 + 105 L(Y) − L(i). On a successful Y withdrawal it and
the previous two pins read 10p and write the opposite bit one
site to the left. At tick L(Y) it reaches the upper socket.

The negative half depends only on X. At position 13 − T(X)
install a **constant zero**. Everything above that position
in the negative half is periodic. The two right neighbors of
the moving zero follow this same known wall along a diagonal.
The transported value follows ordinary Rule 30 for T(X) ticks.
At site 13 its difference from the reference wall still equals
the original difference. The period-143 wall returns to its
original phase at T(X), where its site 13 is high. The resulting
output is the complement of the wall value under the original
literal. Evaluating that identity yields the twelve-step cycle
in the ordinary finite control.

The initial guard below this literal is obtained by a leftward
inverse using a fixed pad and the boundary histories strictly
before T(X). The operation never asks for the terminal value.
The Python inverse computes entire temporal columns by suffix
XOR. By default the replay crops the guard strictly below every
sample cone. Use `--full` to build the complete patch. Both
exterior periods are independent of the input.

## What remains open

This is one fixed ordinary counter program. It has a physical
second decision after arbitrarily many additional decrements.
The rightward X signal is already in flight before the Y result.
Y determines whether this later decision can take effect in the
program. The two tests do not implement a general register write
that can relaunch the comparison. The selector schedule and X
cycle are fixed. The measurement times and the moving Y shield
probe are external. The stationary detector is autonomous. Launch
width and waiting time grow exponentially in the counter inputs.

## Lean results

Names are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual`.

| Theorems | Guarantee |
|---|---|
| [fixed, literal, forward, complete](../../../Rule30/CompassGrowthCounterRaceDual.lean) | The constant X input and boundary-only guard transport a physical bit |
| [trace, dark](../../../Rule30/CompassGrowthCounterRaceDualStrip.lean) | Both terminal strips stay dark through the socket write |
| [separate, isolated](../../../Rule30/CompassGrowthCounterRaceDualUpper.lean), [pure, installed](../../../Rule30/CompassGrowthCounterRaceDualWall.lean) | Independent launch regions and shield timing |
| [wins, later, silent](../../../Rule30/CompassGrowthCounterRaceDualResult.lean) | Early and late first arrivals or silence forever |
| [xs, writeX, PinsX.change, editX](../../../Rule30/CompassGrowthCounterRaceDualPins.lean), [probe, pulse, awake, asleep, editY](../../../Rule30/CompassGrowthCounterRaceDualRead.lean) | Actual input bits, writes and intervention results |
| [chooseY, chooseX, chooseD](../../../Rule30/CompassGrowthCounterRaceDualMachine.lean), [simulation](../../../Rule30/CompassGrowthCounterRaceDualSim.lean), [encoded, correct, behavior](../../../Rule30/CompassGrowthCounterRaceDualCode.lean) | One instruction at a time on the binary input and exact stationary verdict |
| [transport, toggled, inputY](../../../Rule30/CompassGrowthCounterRaceDualControl.lean), [forceLow, protectedX, postX](../../../Rule30/CompassGrowthCounterRaceDualPress.lean), [forcedChoice, forceHigh, twiceEdited, chain](../../../Rule30/CompassGrowthCounterRaceDualTwice.lean) | One-site control, every later drain instruction and the second one-site test |
