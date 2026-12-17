# Tracing every late alarm to a change at site five

A single physical site accounts for every low alarm of the
[Quick register](../lamp_loop/README.md) from tick 23 onward. In the
first of the three rounds ending at the alarm, **site 5 changes**.
Putting back the value it had one tick earlier on a comparison copy
prevents this alarm. The first two register writes still agree on
both copies, as do both gate patterns on every preceding tick.

The actual computation simply runs Rule 30 with no interventions.
The stationary alarm remains `000` on sites 0 through 2. The separate
comparison locates the changed data responsible for each hit. No
record of the past is supplied to the alarm. The alarm is compulsory
on this family and does not decide halting.

## The two trajectories

The [all-hit theorem](../../../Rule30/LampFifthResult.lean) holds for
every ready initial word. A ready word starts at site 1 with two equal
copies. If both are zero then site 3 must also be zero. Allow arbitrary
finite data to the east. Each round lasts eight ordinary ticks. The
rightmost one of a nonzero word moves east by eight cells per round.

For an alarm at tick T ≥ 23, take T − 23 as relative tick zero.
The [physical comparison](../../../Rule30/LampFifthAlarm.lean) gives
the following guarantees.

| Relative tick | Actual orbit and comparison |
| ---: | --- |
| 1, 3, 4, 5 or 7 | One selected change at site 5. The comparison alone restores the bit from the immediately preceding tick. |
| 7, 8 | The first gate and the duplicate register agree across the two orbits. Both orbits may already have reported an earlier low. |
| 15, 16 | Both report a high gate and write the register `11`. |
| 17 | Both start the next instruction. |
| 23 | The actual gate shows `000`. The comparison shows `001`. |
| 24 | The actual register is `00`. The comparison register is `11`. |
| 25 | The comparison starts its next instruction. The actual register is in recovery. |
| 33 | The actual next instruction starts. |

The gate tests first differ at relative tick 23. The instruction-start
pattern `00101010` on sites −6 through 1 first differs at 25. The
values elsewhere can differ earlier. The starts of these complete
experiments occur in every 1,208 consecutive ticks. Earlier hits at
7 and 15 have fewer than two preceding complete rounds.

On the empty payload, positive word 3, site 5 changes from one to zero
at tick 5. The first alarm is at 23. A later change from zero to one
at 61 is responsible for the alarm at 79. Restoring the zero at 61
preserves the earlier alarm at 63, the `00` at 64 and the `11` at 72.

## Finding the change

The [selection rule](../../../Rule30/LampFifthSync.lean) makes its
choice **before** the change. It does not use the subsequent outcome
or the time of the later alarm. It gives a diagnostic date for each
round. The theorem guarantees the comparison when the third gate is
low.

* With a high initial pair, read sites 2, 3, 5 and 6 at relative tick
  2. Denote the bits by a, b, c and d. If a is high choose tick 5.
  Otherwise, if b is high choose 4 for unequal c and d, and 7 for
  equal c and d. If a and b are both low choose 7 for low c, and
  choose 4 or 3 for high c according as d is high or low.
* With a low initial pair, read sites 4, 5, 6 and 8 immediately. If
  site 4 is high, choose 1 for high site 5 and 4 for low site 5.
  Otherwise choose 3 when site 8 is high and site 6 low, and 7 in
  all other cases.

A [packed proof](../../../Rule30/LampFifthEvery.lean) checks all
assignments in the required 21-site cone. The altered cell can be
part of the instruction's command field or one of its later updates.
The [wall calculation](../../../Rule30/LampFifthCopy.lean) proves when
the comparison rejoins the ordinary ready states.

## Limits

* [Four taps](../../../Rule30/LampFifthBound.lean) are necessary for a
  predictor reading a single row at tick 2 on all enabled short, short,
  long triples. Each of four dates 3, 4, 5 and 7 is forced on some
  input. Recovery additionally requires tick 1 on word 312.
* [Only site 5](../../../Rule30/LampFifthLimit.lean) works among all
  fixed positive sites for a one-tick restoration during ticks 1–7 on
  **every** enabled short, short, long triple. The comparison must keep
  the first high gate and both intermediate duplicate writes high and
  suppress the third alarm.
* With three intervening high writes and the **fourth** gate low, each
  fixed positive site fails on some input. Even an arbitrary flip at
  that site during ticks 1–7 cannot both preserve the first high gate
  and high register pair and keep the next three rounds silent. This
  obstruction concerns a single fixed site and a universal guarantee.
  Individual longer delays remain possible.

## Replay

Run from the repository root. The Python replay samples each tick and
compares the real rule with separate single-site substitutions.

```sh
python -m research.general.lamp_fifth.lamp_fifth
python -m research.general.lamp_fifth.lamp_fifth --word 312 --through 400
python -m unittest tests.python.general.test_lamp_fifth -v
lake build Rule30.LampFifthResult
```
