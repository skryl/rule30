# Direct feedback from a stored arithmetic digit

A one- or two-tick physical measurement can drive the next instruction
without a fresh branch phase search. In the [relay loop](../valve_relay/README.md)
a single edit changes this measurement at the **same stationary site
and the same tick** on both futures. The subsequent destination labels
and all later checkpoint results stay exactly as before.

The rule applies to every arithmetic instruction of every stored
two-counter program. It forwards both zero flags to the next instruction.
The [17-cell arithmetic gate](../valve_alu/README.md), its timed writes
and the first instruction's initial branch lookup remain. An external
controller tracks addresses, samples cells and selects write dates.
The contact moves between instructions. It is stationary for the
measurement alone. This leaves an autonomous scheduler and a fixed
halt detector open.

## A local identity on any Rule 30 row

At site j let L₂,L,C,R be the cells at j−2, j−1, j, j+1. Set the
delay and mask by the following table.

| R | Delay | Mask |
|---|---:|---|
| 0 | 1 | L |
| 1 | 2 | L₂ XOR (NOT L) |

`Valve.Echo.local_sample` proves that the cell at **site j** after the
indicated delay equals C XOR mask. Both settings depend only on the
neighbors. After changing C alone, the same read at the same date
must change. No condition is needed on any exterior cell.

At the physical contact let C be bit 0 of the newly written first
base-six digit. The arithmetic controller already holds the two
upper physical samples M and H for closing that digit. Undo the
mask on the new stationary measurement to obtain B. For the
packed state 2^X·3^Y the two flags are

```
X is zero   B
Y is zero   H OR (M XOR B)
```

The second identity uses that the only digits divisible by three
are 0 and 3. Both have a zero high bit and equal lower bits.

## Verified continuation

* `Echo.early` puts the sample at or before the next instruction
  boundary. The two trajectories can have different boundary dates.
* `Echo.independent` factors both futures through a common context
  and the supplied row. That context omits the earlier row and the
  edit flag. `Echo.correct` identifies the two forwarded bits for
  either legal digit.
* `Echo.trace` proves that after the first instruction all branch
  searches can use these flags. `Echo.Valid.run` allows arbitrary
  finite intervention lists. The actual physical boards are unchanged
  from the earlier controller's execution.
* `Echo.opposite`, `Echo.branch` and `Echo.persistent` instantiate this
  controller at an arbitrarily late increment in the stored loop.
  On the two futures, both decisions use the same stationary site
  and delay. The next destination is 0 without the edit and 2 with it.

## Replay

```sh
lake build Rule30.TwoSixValveEchoLoop
python -m unittest discover -s tests -p 'test_two_six_valve_echo.py'
python -m research two_six_valve_echo --display
python -m research two_six_valve_echo --compact --display --max-rays 29
```

The compact replay uses the separate two-bit program header described
in [the relay notes](../valve_relay/README.md). At tick 758,184 the
contact is site 758,163. At tick 758,185 that same site reads 0 on
the original row and 1 after the edit. The two-bit flags are (0,1)
and (1,0). The resulting physical branch labels appear at ticks
61,706,664 and 164,467,112 respectively. Neither branch requires
sampling the unchanged 17-cell reference head for a new zero test.
