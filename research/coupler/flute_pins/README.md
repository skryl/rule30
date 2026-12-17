# A generated NAND bit controls the next read

[Flute](../flute/README.md) has a fixed output at site 0. Two independent
bits in the initial row generate a NAND at site 1 at tick 16. The same
cell holds the complementary answer at tick 32. On the branch with the
first input high, a single-cell diagnostic proves that the generated
bit controls this second answer.

## Installation

Use the Flute clock west of 0. For inputs `r,s`, write the following
19-bit word at sites 0 through 18, least significant bit first.

```
0x54c9c + 4096 r + 512 (1−s)
```

Only site 12 depends on `r`. Only site 9 depends on `s`, storing its
complement. Everything from site 19 east is arbitrary. All four cases
produce the same entire first round of output.

| Inputs | Site 1 at tick 16 | Site 1 at tick 32 | Successive output values | Only alarm |
|---|---:|---:|---|---:|
| 00 | 1 | 0 | 4, 0, 1, 1, … | 28 |
| 01 | 1 | 0 | 4, 0, 1, 1, … | 28 |
| 10 | 1 | 0 | 4, 0, 1, 1, … | 28 |
| 11 | 0 | 1 | 4, 4, 0, 1, … | 44 |

The detector watches for eleven zeros followed by a one at site 0 on
every tick. From tick 48 onward every round outputs value 1 forever.

## Why the second answer is causal

On either input with `r=1`, replace only site 1 at tick 16 by `b`.
The next read at that same site at tick 32 is **always `1−b`**.
Forcing a one makes the sole alarm occur at tick 28. Forcing a zero
moves it to tick 44. The diagnostic changes the second result with all
other cells left intact. The four executions in the table use no edits.

The proof checks all exterior choices while the two answers are being
generated. It also proves a closed set of 13-cell states which forces
value 1 indefinitely. The set starts from 512 candidates, then shrinks
to 424, 171 and finally 125 states after successive 16-tick preimage
checks. The next check gives the same set. In the early-report case
the system enters it by tick 32, in the late case by tick 48.

This supplies stationary compute, reread and recovery on one orbit.
The resulting quiet state prevents further decisions at this port for
these installations. A reusable connection to changing unbounded
storage remains open.

## Verification

| Lean module | Result |
|---|---|
| [CouplerFluteLock](../../../Rule30/CouplerFluteLock.lean) | Closed silent set |
| [CouplerFluteRoute](../../../Rule30/CouplerFluteRoute.lean) | Checked prefix transitions |
| [CouplerFluteNand](../../../Rule30/CouplerFluteNand.lean) | Generated NAND and exact alarm |
| [CouplerFluteFeedback](../../../Rule30/CouplerFluteFeedback.lean) | Reread and intervention |
| [CouplerFlutePins](../../../Rule30/CouplerFlutePins.lean) | Two literal inputs and complete result |

`coupler_flute_pins.py` independently reconstructs the closed set and
can replay the uninterrupted and diagnostic trajectories.

```sh
lake build Rule30.CouplerFlutePins
python3 -m unittest discover -s tests -p 'test_coupler_flute_pins.py'
```
