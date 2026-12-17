# A physical Pitch lamp drives the next slot

A single ordinary Rule 30 orbit now repeats the **phase-zero, no-toggle**
case of [Pitch](../../penta/pitch/README.md). Its input is the single site at −1.
Changing that bit leaves every other initial cell alone. Each slot
returns the packet to phase zero and drives the first pin of the next
slot. The same western tape works for both starting bits. There are no
assignments during the run.

The copy version repeats its incoming bit. A second version complements
it each time, giving 0, 1, 0, 1, … or 1, 0, 1, 0, … . A single diagnostic
change to an eligible lamp reverses **every** subsequent input in either
version. This tests physical dependence, including for an input that
stays low forever.

## What occurs during a slot

For every Pitch size R ≥ 2 a slot lasts D = 20R blocks. Block j starts
at tick 39j with its input pin at site −1−18j. The lamp occupies that
same site eight ticks later. The eight packet cells begin at site −18j.
The circuit also tracks three cells immediately west of the pin.

| Local block h | Physical behavior |
| --- | --- |
| 0 | The phase-zero packet accepts the input b. |
| 1 to 15R−1 | All pins stay low. The lamp at h ≡ 4 mod 5 equals b and the lamp at h ≡ 2 mod 5 is low. |
| 15R | The stored phase is 2 for a high input and 0 for a low input. |
| 15R to D−2 | The packet continues its low-pin rotation. |
| D−1 | A custom closing block restores the packet and drives the next pin. |
| D | The 12-cell block is identical to the starting block except for the optional pin complement. |

All of the first D−1 blocks satisfy the local Tern transition and lamp
laws. The last block uses its own Rule 30 construction. The repeating
western commands induce an ultimately periodic western background.
The initial east from site 8 onward can be arbitrary.

## The causal test

Choose any lamp at h = 4+5k with 0 ≤ k < 4R−1 in any slot. In a
second run invert only that site at its sampling tick. At the next
block boundary the 12-cell register equals the other branch and the
unread western commands remain intact. Every later slot then begins
on the opposite branch. For R = 6, slot 0 starts at tick 0 and its
first eligible lamp is site −73 at tick 164. The next input appears
at site −2161 at tick 4680.

The [slot theorem](../../../Rule30/DrumPitch.lean) covers any scheduled
low-register child tap from the existing Pitch interpreter. The
[emission theorem](../../../Rule30/DrumPitchTag.lean) checks both register
choices of the sampling mask while the actual register stays low.
[Local routing](../../../Rule30/DrumPitchFlip.lean) verifies the intervention
and [the coordinate proof](../../../Rule30/DrumPitchRun.lean) follows its
effect through unboundedly many future slots.

## Scope

These samples are repeated observations of one stored bit. Every one
feeds the **same next slot**. Full Pitch sends selected lamps at block
j to distinct destination slots j+N. It also needs independent data,
masked blank positions and a register that can toggle with the input.
The construction here gives one physical recurrence. The universal
delay, a stationary alarm and universality remain open.

## Replay

```sh
make orbit_fast
python -m research drum_pitch --size 6 --start 1
python -m research drum_pitch --size 6 --invert
python -m unittest discover -s tests -p test_drum_pitch.py -v
```

The finite replay truncates the western tape at the last requested
slot. Both examples check 360 blocks and run 69 independent one-cell
interventions. The first gives boundary bits 1, 1, 1, 1 and the second
gives 0, 1, 0, 1. The Lean proof uses the infinite tape.
