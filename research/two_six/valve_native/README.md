# One live decision steers a second Rule 30 gate

The ordinary [moving reader](../valve_learn/README.md) has a small native
branch for its one-instruction DECY loop. It works for **all initial
counter values** with the existing [input encoder](../valve_loader/README.md).
There are no extra cells or trigger bits. The first command selector
can be replaced by a single raw observation. All later dispatches
produce exactly the original records, times and physical rows.

Let `t` be the first completed load. Each row below is measured on the
same Rule 30 trajectory. Depth counts sites west from the right edge.

| Tick | Absolute site | Depth | Raw bit |
| --- | --- | --- | --- |
| t | t−2 | 16 | X = 0 |
| t+2 | t−6 | 22 | Y = 0 |
| t+3 | t−5 | 22 | Y > 0 |
| t+4 | t−6 | 24 | X = Y = 0 |
| t+9 | t | 23 | X = Y = 0 |

The third-tick cell directly selects division by three or no change.
It also controls the last row physically. Force only that cell to
`b` and continue Rule 30 for six ticks. The last cell then holds
`[X = 0] AND NOT b`. Thus the edit reaches the second decision exactly
when X is empty. The unchanged run alone carries the complete dispatch
guarantee.

## Why the gate is there

The leading base-six digit `d` of `2^X 3^Y` is one of 0 through 4.
A residue of 5 would force both counters to vanish, giving residue 1.
The first ten input bits are the four-bit DECY table, the label marker
6 and the three bits of `d`. The first eight already determine the
eastern 25 cells of the initial row. On those cells the ten tap depths
are 1, 3, 4, 6, 7, 9, 15, 16, 21 and 22.

The unique tap phase forces `t` modulo 1024. These small finite witnesses
suffice for unbounded source lengths and arbitrary load completion times.

| d | t mod 1024 | X = 0 | Y = 0 |
| --- | --- | --- | --- |
| 0 | 333 | 0 | 0 |
| 1 | 973 | 1 | 1 |
| 2 | 77 | 0 | 1 |
| 3 | 717 | 1 | 0 |
| 4 | 845 | 0 | 1 |

At depth 22 the second tick computes the parity of the three digit bits.
On these five digits that is exactly the Y-zero test. The third tick
inverts it. Lean checks the local continuation for both forced values.

The gate repeats every 1024 ticks on the original orbit, reporting the
**initial** pair again. The external reader still discovers the load,
positions the probes, arranges writes and decodes subsequent commands.
A fresh native gate on each newly written record remains open.

## Verification

All Lean names are in `Rule30.Two.Six.Valve.Native`.

| Module | Result |
| --- | --- |
| [Native](../../../Rule30/TwoSixValveNative.lean) | Packed initial and loaded words, phases, period |
| [Orbit](../../../Rule30/TwoSixValveNativeOrbit.lean) | `seeded`, `taps`, `cycles` |
| [Load](../../../Rule30/TwoSixValveNativeLoad.lean) | `phase`, `launch`, `prime` |
| [Source](../../../Rule30/TwoSixValveNativeSource.lean) | `encodes`, `loaded` for any X and Y |
| [Gate](../../../Rule30/TwoSixValveNativeGate.lean) | `signal`, `contact`, `Signal.joint` |
| [Run](../../../Rule30/TwoSixValveNativeRun.lean) | `one`, `Trace.sensitive`, `actual`, `available` |
| [Dispatch](../../../Rule30/TwoSixValveNativeDispatch.lean) | `direct`, `advance`, `equivalent` |

```sh
lake build Rule30.TwoSixValveNativeDispatch
python -m research two_six_valve_native --x 0 --y 1
python -m unittest discover -s tests -p 'test_two_six_valve_native.py'
```

The example loads at 174797, chooses division at tick 174800, site
174792, and emits the dependent result at tick 174806, site 174797.
Forcing the decision low gives 1. Forcing it high gives 0.
