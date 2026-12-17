# One physical bit selects the next two-counter command

`Valve.Cursor` executes every stored program using one initial
program and log read. From then on, the controller never scans for
a label, sentinel, prior instruction or stored table. It carries a
finite command and two increasing layout counts between instruction
checkpoints. The physical source digits remain on the Rule 30 row.

The next complete command consists of a destination label and one
of five arithmetic modes. Both alternatives are ready before sampling.
A single raw stationary bit selects one. The table, retained context,
contact site and sample date are identical on both futures.

## Execution

Let N count log letters before the sentinel and W count digits in the
active record. Let q be the current command's destination. The current
source starts at letter N−W. Write q+1 label markers, followed by W+1
digits from the [physical arithmetic sweep](../valve_alu/README.md).
The next layout is

```
N' = N + q + W + 2
W' = W + 1
```

Each operand read uses only the addressed digit, its neighbor and
one retained digit. The counters are positions and lengths. They
carry neither register value.

The [stationary contact](../valve_echo/README.md) occurs at the first
new digit. Its two upper samples, the surrounding cells, and the
instruction at q determine a command for each possible read. The
ticket contains those two alternatives, the site and delay, the
geometry and the arithmetic context needed for the remaining digits.
It contains no earlier row. The sample is available by the next
checkpoint and both continuations have the same N' and W'.

* `Cursor.full` identifies the current physical record and next label
  at every checkpoint. `Cursor.orbit` proves exact board equality
  with the original chronology. `Cursor.equivalent` uses the selected
  destination's halt status, including an initially halted program.
* `Cursor.Ready.run` allows arbitrary finite lists of interventions.
  `Cursor.Ready.same_lengths` proves the next layout is independent
  of the edit at this instruction.
* In the [stored loop](../valve_relay/README.md), `Cursor.Loop.either`
  proves the two commands are (0, halve) and (2, stay), in an order
  set by neighboring cells. `Cursor.Loop.physical` and
  `Cursor.Loop.persistent` continue both trajectories for all time.

The dynamic tap lookup, dyadic waiting intervals and indexed sweep
remain external. The two layout counts grow without bound. The
selected halt status is available at instruction checkpoints and
does not exclude false signals at intermediate ticks. Autonomous
scheduling and a fixed halt detector remain open.

## Replay

```sh
lake build Rule30.TwoSixValveCursorLoop
python -m unittest discover -s tests -p test_two_six_valve_cursor.py
python -m research two_six_valve_cursor --display
python -m research two_six_valve_cursor --compact --display --max-rays 29
```

The tests disable log and table scans after initialization. In the
separate compact three-label replay, the controller prepares (0, halve)
and (2, stay) at tick 758,184. Site 758,163 selects the next command
at tick 758,185. The two checkpoint ticks are 6,132,136 and 8,229,288.
Both layouts have N'=6 and W'=2. The physical destination markers
appear at 61,706,664 and 164,467,112, as in the original replay.
