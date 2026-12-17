# A retained physical digit and its live carry

The [geometric countdown](../probe_distance/README.md) now drives
a three-bit register and a retained arithmetic mode on the same row.
One run lasts n positive steps and a final zero opening. Each positive
step consumes **64640 ticks**. A single original bit selects subtraction
of one or addition of three modulo eight.

The import is `Rule30.DoubleTapeProbeControl` in namespace
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel`.
The complete register is in `Wheel.Bank`.

## Initial row

Use the original emitter with p = 0, so the marker is at
14 + 58176n and sites −2 through 10 contain 3415, least significant
bit first. The following eight additional cells suffice. The low
two-bit digit is d = 2a + c, the high bit is b, and the stored
amount is d + 4b. The mode r = 0 selects −1 and r = 1 selects +3.

| Ray | −10 | −9 | −8 | −7 | −6 through −3 |
| --- | --- | --- | --- | --- | --- |
| Bit | b | c XOR r | a | c | 1111 |

All rays below −10 and above the marker guard are free.
`Bank.init.single` changes the mode by flipping only site −9.

## What happens in one step

After T = 64640i ticks, read ray j at physical site T+j.
For i ≤ n, `Bank.Ready.program` proves the amount is the initial
amount plus i times the chosen step modulo eight. The geometric
input now stores n−i. The same physical cells relative to the
moving origin perform the following operations.

| Offset | Ray | Result |
| ---: | ---: | --- |
| 11 | 0 | The live zero flag [i=n] |
| 16 | −8, −7 | u = d if zero and d−1 modulo four otherwise |
| 16 | −10 | g = b XOR [d<2] |
| 16 | −9 | 1−r |
| 17 | −9 | z = [u=0] XOR r |
| 64640, positive steps | −10 | g XOR z |
| 64640, positive steps | −8, −7 | u |

The low digit written at tick 16 returns unaltered at the next
opening. Its actual zero flag z controls the high bit. In decrement
mode the high bit flips precisely when the initial d was zero.
The other mode reverses the high-bit change. In both modes the
next register again has the layout above, with the same mode.
There is no later tape, steering signal or arithmetic instruction.

## Interventions

The ordinary rule is checked separately from the interventions.

* `Wheel.Ready.select` changes the sample at tick 11. The resulting
  low write at tick 16 is a hold or a decrement as requested.
* `Bank.Ready.retain` allows **all sixteen** patterns on the four
  cells at rays −10 through −7 after tick 16 of a positive step.
  If they contain g, 1−r and u, the next opening contains u,
  r and high bit g XOR z with z measured at tick 17.
* `Bank.Ready.reverse` flips just ray −9 at tick 16. The measured
  wire flips, the next high bit flips and the mode changes for all
  later steps. `Bank.Ready.lowFlip` flips just ray −7. This changes
  the wire and the next high bit exactly when ray −8 was zero.

Thus the early write has a verified causal role in later arithmetic.
The step law needs no interventions. There is no claim that the input
can rearm after the geometric zero, that the high bit can already
extend to an arbitrary number of digits, or that the moving wire is
a stationary all-time detector.

## Verification

The kernel checks stock-backed transitions of 3232 ticks. Independent
cones are placed side by side with full margins, so a single packed
evolution proves all 32 phase transitions of one mode.
`Wheel.parallel` extracts each cone. Twenty transitions give one
positive step. The proof of the early write works for every higher
continuation compatible with the marker. The return law then uses
the fact that the full 16-state register covers every four-bit
pattern at the early write.

```sh
lake build Rule30.DoubleTapeProbeControl
make orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_probe_wheel.py
python3 -m research double_tape_probe_wheel 8 1
python3 -m research double_tape_probe_wheel 8 1 --plus
python3 -m research double_tape_probe_wheel 3 1 --flip 0 -7 --flip 1 -9
```

The eight-step examples reach the zero visit at tick 517120 and
return to the starting amount in both modes. The last example uses
two deliberate one-cell changes. The unedited amounts 1, 0, 7, 6
become 1, 5, 0, 3. All measurements are from direct Rule 30 cone
evolution.
