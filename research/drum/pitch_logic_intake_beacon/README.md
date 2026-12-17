# A fixed spatial word reports a three-input gate

Pick any [three-input truth table](../pitch_logic_intake_ternary/README.md)
and a receiver number k ≥ 0. Set +15, +54 and +92 to a, c and d.
Watch one fixed contiguous word at that receiver on every tick,
starting at zero. At its **first occurrence**, the adjacent cell
is the chosen function of a, c and d.

| Receiver | Word begins | Word ends | Payload site | First tick |
|---:|---:|---:|---:|---:|
| 0 | −33,664 | −8,053 | −8,052 | 17,472 |
| 5 | −33,844 | −8,233 | −8,232 | 17,862 |
| k | −33,664 − 36k | −8,053 − 36k | −8,052 − 36k | 17,472 + 78k |

One initial background works at every distance simultaneously.
Its western tail is ultimately periodic. The east from +8,581
is arbitrary. The gate changes the initial western program.
The 25,612-cell word is independent of the gate, assignment and
receiver. A single receiver stays in place throughout the run.

## Why there is no early match

Operation 11 uses three 19-bit commands. At 39-tick intervals the
packet moves 18 sites west and alternates between labels 3 and 1
for output zero or 4 and 0 for output one. Labels 3 and 4 have the
same first 19 cells and differ only in cell 19.

Starting when the packet is ready, a 76-cell word suffices.
It comprises one block of western stock and those 19 cells.
A match forces cell 14 to differ from its image one block later,
18 sites west. In contrast, the still unconsumed western stock
agrees with its image everywhere west of the packet. The light
cone excludes every match at least three blocks away. For the
final two blocks a 16-cell subword rules out all 78 remaining
offsets, using 171 bits of known western stock.

The full word includes 448 extra blocks of stock. An earlier match
would propagate through those blocks to a short-word match after
the packet is ready, at an equally early offset for the more
distant station. This contradiction covers the entire startup.

The ordinary orbit has no interventions. In a separate diagnostic
run, set just the payload at receiver k to v at its first report.
Starting at that instant, the short word first appears at receiver
k+n after 78n ticks and its adjacent bit is v. This holds for
every n, including zero.

The word reports **both** answers on a fixed schedule. The theorem
does not establish a halt-only alarm, permanent silence after a
negative answer, or an unbounded computation.

## Verification

- [Beacon](../../../Rule30/DrumPitchLogicIntakeBeacon.lean) proves the two
  packet cycles and the forced mismatch.
- [Prefix](../../../Rule30/DrumPitchLogicIntakeBeaconPrefix.lean) certifies
  packed western words by left permutivity.
- [Trigger](../../../Rule30/DrumPitchLogicIntakeBeaconTrigger.lean) proves
  the short-word first hit.
- [Orbit](../../../Rule30/DrumPitchLogicIntakeBeaconOrbit.lean) gives the
  physical spatial test, startup exclusion and writable payload.
- [Literal](../../../Rule30/DrumPitchLogicIntakeBeaconLiteral.lean) joins the
  literal inputs, gate, stationary receivers and periodicity.

The replay extracts the exact western prefix needed for the tested
cone. At receiver 5 all 2,048 gate and input combinations were also
checked by rejecting earlier matches on the first 64 bits and
reading the entire word and adjacent bit on the first candidate.

```sh
python -m research drum_pitch_logic_intake_beacon --station 5
python -m research drum_pitch_logic_intake_beacon --station 9 --write 2 1
python -m research drum_pitch_logic_intake_beacon --station 5 --all
python -m unittest discover -s tests -p 'test_drum_pitch_logic_intake_beacon.py'
```
