# A computed selector releases a pulse into an independent comparison

The [split-input comparison](../counter_race/README.md) now
has a physical control line in the Y field. Every successful Y
withdrawal toggles its literal selector. At the terminal, the
actual resulting bit chooses whether to emit a leftward wave.
An independent X field can prevent even an emitted wave from
reaching the detector.

For initial bit b, the original stationary **0011 at sites −2
through 1** occurs exactly when

```text
Y ≤ X    and    b = Y mod 2.
```

If it occurs, its first tick is 5434 (Y + 1) + 26. The ordinary
input is a binary pair and a single bit. The encoder does not
compute the comparison or the parity.

## What is connected

There are two distinct tests of a live selector. The first checks
the ordinary orbit as the two-counter machine runs. The second
replaces just one cell in a separate diagnostic run.

1. On the ordinary orbit, an actual Y zero pin and the actual
   terminal selector choose the machine's next instruction. A
   low terminal emits the wave. A high terminal installs a
   protective boundary. The X field evolves independently.
2. At **any reached Y read i**, replace the value of the selector
   by v. Leave all other cells unchanged, including both register
   fields. The detector then fires exactly when Y ≤ X and
   v = (Y − i) mod 2. When the test succeeds, the absolute
   first hit remains 5434 (Y + 1) + 26.

Thus when Y ≤ X, reversing that one cell reverses the eventual
verdict, including at a read with arbitrarily many subsequent
transitions. When X < Y, both values stay silent. The later
comparison is essential to the causal result.

## Replays

```sh
lake build Rule30.CompassGrowthCounterRaceSelectPress
python3 -m research compass_growth_counter_race_select 1 1 --bit 0 --backend python
python3 -m research compass_growth_counter_race_select 1 1 --bit 0 --flip --backend python
python3 -m research compass_growth_counter_race_select 2 2 --bit 0 --at 0 --backend python
python3 -m research compass_growth_counter_race_select 1 2 --bit 0 --at 0 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_select.py'
```

| X | Y | b | Diagnostic | First 0011 |
|---|---|---|---|---|
| 1 | 1 | 0 | None | Never |
| 1 | 1 | 0 | Flip the terminal at tick 52, site 5421 | 10894 |
| 2 | 2 | 0 | None | 16328 |
| 2 | 2 | 0 | Flip the live selector at tick 26, site 8177 | Never |
| 1 | 2 | 0 | None | Never |
| 1 | 2 | 0 | Flip the live selector at tick 26, site 8177 | Never |

The final two rows use exactly the same upper fields as the two
preceding rows. The smaller X changes only negative sites.
The `--at` flag takes a zero-based Y test number. The `--flip`
flag selects the terminal test. Without either option the replay
uses no interventions. Add `--legs 1` or a larger count to follow
the continuing transfers.

## The fixed 23-label program

There are two copies of each comparison label indexed by the
current bit, two increment labels, one halt and the sixteen
labels of the [joint growth loop](../counter_joint/README.md).

| Instruction | Positive exit | Zero exit |
|---|---|---|
| DECJZ Y with bit p | Decrement Y and enter the X test with the opposite bit | Halt on low, take the X bonus on high |
| DECJZ X with bit p | Decrement X and enter the Y test with the same bit | Take the Y refund |

An X bonus increments X and starts the one-unit X to Y transfer
with X − Y + 1 units. A Y refund restores the last withdrawal and
starts the three-unit Y to X transfer with Y − X units. Both
continuations grow indefinitely on the same physical trajectory.

## Launch and timing

Write L(i) = 26 (i + 1). All negative sites depend only on X.
They carry the original lower field for amount 19 (X + 1).
Its projection would install the high socket at
T = 5434 (X + 1) + 55. Site 0 and all positive sites depend
only on Y and b. They carry the [Boolean line](../counter_line/README.md)
with 26 identity gates followed by Y copies of the identical
block consisting of one complement and 25 identities. Only
site 13 + 105 L(Y) contains the initial b. The two periodic
exteriors and the lower field are identical for both choices.

At time L(i), for i ≤ min(X,Y), inspect site j = 11 + 104 L(i)
and its neighbors. The raw triple is 100 on positive Y and
110 on zero. The next tick at j is one on positive. The live
control is at 13 + 105 L(Y) − L(i). On a successful withdrawal
the selector and its two preceding pins read 10p. The next
tick writes the opposite bit one site to the left. On Y zero
the selector itself is at the terminal j + 2.

At the following X read, time t = L(i) + 1, inspect site
11 − 5434 (i + 1) − 55 + t. Compare it to the periodic wall
at the same site and phase. A mismatch means X is empty.
The mismatch survives one more tick one cell right. Reversing
the input alone reverses that write.

All advancing probes are external measurements. Successive
comparison probes may be far apart. The detector is a fixed
four-site test checked at every ordinary tick. In the replay
the cone is reserved for both choices of b. The exact cropped
inverse used by the [refill series](../counter_race_series/README.md)
avoids constructing the unused distant lower field. The replay
checks the intervening pins, source steps, selector values,
shield entry on continuing runs, and every detector tick through
the requested horizon. Infinite silence follows from the proof.

## Scope and Lean results

This gives a fixed ordinary counter program with a causal
selector and an independent comparison. The upper toggles
are prescribed and the lower front is monotone. A general
programmable loop that can rearm the stationary detector
after a protected continuation is still missing.

Names below are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select`.

| Results | Guarantees |
|---|---|
| [separate, isolated, cut](../../../Rule30/CompassGrowthCounterRaceSelect.lean) | Independent X and Y fields and single-site input |
| [below, armed](../../../Rule30/CompassGrowthCounterRaceSelectWall.lean), [wins, silent, verdict](../../../Rule30/CompassGrowthCounterRaceSelectResult.lean) | Unedited comparison and all-tick detector |
| [xRead, yRead, yWrite](../../../Rule30/CompassGrowthCounterRaceSelectPins.lean), [carry, toggled, arrived](../../../Rule30/CompassGrowthCounterRaceSelectWire.lean) | Literal probes and physical selector transport |
| [program, chooseX, chooseY](../../../Rule30/CompassGrowthCounterRaceSelectMachine.lean), [simulation](../../../Rule30/CompassGrowthCounterRaceSelectSim.lean) | Ordinary instructions and both growth handoffs |
| [encoded, launch, correct, behavior](../../../Rule30/CompassGrowthCounterRaceSelectCode.lean) | Binary pairs, one selector and the stationary theorem |
| [laterTop, laterLow](../../../Rule30/CompassGrowthCounterRaceSelectFresh.lean), [impact, flipped, screened, report](../../../Rule30/CompassGrowthCounterRaceSelectImpact.lean), [causal](../../../Rule30/CompassGrowthCounterRaceSelectPress.lean) | The selector edit at every reached read and the exact final contact |
