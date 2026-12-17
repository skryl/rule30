# Two comparison gates share one recovered bit

Three independent literal inputs x, y and z enter a single Rule 30
row. A first gate computes x XOR y. A second site, constant across all
eight inputs one tick earlier, now carries x and supplies it to the
next comparison with z. A NOR combines the two results. Watch 01 at
sites 0 and 1 on **every tick**. Its first occurrence is at tick
60n+121 if x = y and y ≠ z, and it never occurs otherwise.

The parameter n is any nonnegative integer. It changes the distance
and arrival time, with no change in the number of gates. This is a
two-comparison circuit with a stationary alarm. Repeated recovery of
an arbitrary operand throughout an unbounded cyclic tag run remains open.

## Installation and raw sites

Use the [twelve-cell countdown](../../watch/far/README.md) with both counts
d = 2n+1 and no additional instructions. Instead of a two-operand
opcode load the odd payload

```
0x53d | (x << 7) | (y << 1) | (z << 9).
```

The two backgrounds have periods 155 and 1. Each input change alters
exactly one initial cell. Let O = 25+24n. Coordinates in this table
are **offsets from O**.

| Tick | Offset | Value |
| ---: | ---: | --- |
| 0 | 19, 13, 21 | x, y, z |
| 2 | 18 | Always one |
| 3 | 16 | A = x XOR y |
| 3 | 18 | Recovered x |
| 6 | 21 | B = NOT (recovered x XOR z) |
| 8 | 17, 18, 19 | 1, A, B |
| 9 | 18 | NOR(A,B) |

At tick 60n+120, **absolute site 2** holds the same answer.
The low pair at the detector becomes 01 one tick later for
a positive answer. On a negative answer the probe enters the
permanently silent invariant.

## Three independent checks of the wiring

* Change only A at tick 3 and offset 16. The second comparison
  stays unchanged. The NOR sees the altered A, and the receiver
  gets exactly that result.
* Change only B at tick 6 and offset 21, or change both A and B.
  These also give the exact answer obtained by substituting the
  chosen gate values in the NOR.
* In a separate trial, change only the recovered x at tick 3,
  offset 18. A at that tick is intact and B at tick 6 reverses.
  The eventual answer is now (x = y) AND ((NOT x) OR z).
  For x = y = 1 this reverses the verdict for either z. This
  third change can also affect the other inputs to the later
  NOR, so it has a different formula from a direct B change.

## Replay

```sh
python3 -m research compass_bell_aperture_reuse 1024 110
python3 -m research compass_bell_aperture_reuse 1024 110 --change x
python3 -m research compass_bell_aperture_reuse 3 101 --change ab --full
python3 -m unittest discover -s tests -p test_compass_bell_aperture_reuse.py
lake build Rule30.CompassBellApertureReuse
```

With n = 1024 and input 110, the first alarm is at tick 61561.
The trial changes site 24619 at tick 3. The detector stays silent
and by tick 61620 the replay has reached the certified prefix for
permanent silence. The default replay builds the part of the row
inside the light cone. The full option builds the entire finite patch.

## Lean verification

The namespace is
`Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse`.

* [Lane](../../../Rule30/CompassBellApertureReuseLane.lean) proves the spatial
  shift, single-site edits and receipt at any distance.
* [Core](../../../Rule30/CompassBellApertureReuseCore.lean) checks all gate
  inputs and allowed changes in the kernel.
* [Circuit](../../../Rule30/CompassBellApertureReuseCircuit.lean) locates
  the operands and the two gate results in physical rows.
* [Reuse](../../../Rule30/CompassBellApertureReuse.lean) proves `installed`,
  `literals`, `normal`, `alarm_iff`, `switches`, `recovered` and
  `reversed`. The ordinary result and the intervention results
  concern separate trajectories.
