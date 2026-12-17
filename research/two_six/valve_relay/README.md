# One stored bit changes all later two-counter checkpoints

The program used in `Rule30.Two.Six.Valve.Relay.Loop` is

| Label | Instruction | Next label |
|---|---|---|
| 0 | Increment X | 1 |
| 1 | Test X | 0 after decrement, 2 if zero |
| 2 | Halt | 2 |

Start at label 0 with both counters zero. There is a physical contact
during every increment instruction, however late. Leave that cell
unchanged and the machine cycles forever. Flip only that cell once
and the next decrement takes the zero branch. From that point onward
the active record reports HALT at every instruction checkpoint.

The two futures use exactly the same controller and continuation.
Every intermediate row after the edit is ordinary Rule 30. There
are no other changes to the row and no reinstallation. This tests
feedback in an externally scheduled execution. It leaves open an
autonomous scheduler and a fixed detector that excludes signals
between checkpoints.

## Why the edit survives

The [arithmetic sweep](../valve_alu/README.md) writes its low digit
first. At this instant the increment produced 2, representing X=1
and Y=0. The target cell is bit 0 of that stored digit. The edit
changes 2 to 3, representing X=0 and Y=1. All higher digits of
this particular result are zero.

In general the writing position is the first changed cell from the
right at delay 2^i. Flipping this very cell changes the same site in
the delayed row. Its status as the first changed site survives. Every
earlier address and its value are also preserved. The following tap
positions can move.

* `Relay.toggled` and `Relay.initial` prove these address facts.
  A following 7 ensures the edited cell lies within the support
  bounds. The original 17-cell reference head stays intact.
* `Relay.opposite` closes the digit. Keep the two earlier arithmetic
  samples and search for those two upper bits followed by a 7. The
  search uses only multiples of 2^(i+1), preserving both the new low
  bit and the entire old log. There are at most 32 possibilities.
  `Relay.idle` proves the unchanged row needs zero delay.
* `Relay.cycle` completes the sweep on either row. All remaining
  arithmetic outputs come from the physical gate. The unchanged
  execution agrees with the original writer at exactly the same times.
  An edit replaces just the first digit d by d XOR 1. For general
  inputs this still gives a well-formed base-six record, though it
  need not represent a number of the form 2^X·3^Y.
* `Relay.Live.repeat` handles arbitrary lists of interventions.
  `Relay.Live.trajectory` recovers the ordinary unedited two-counter
  semantics whenever the active record encodes a counter pair.

## Which physical signals change

`Loop.installed`, `Loop.late` and `Loop.changed` place the edit on the
ordinary unshifted line during the kth loop. `Loop.physical` and
`Loop.orbit` put every subsequent checkpoint on that physical future
at strictly increasing times. `Loop.reply` and `Loop.branch` give
opposite sampled zero bits and actual destination labels 0 and 2.
`Loop.persistent` proves that the active halt test succeeds precisely
on the edited future after the first following instruction.

There is a useful causal restriction. The edited digit is west of
the [header](../valve/README.md). Rule 30 cannot carry its change east
faster than that header moves. `Loop.identical` proves the *entire*
header trace is identical on both futures at equal absolute times.
The scheduler reads the changed digit and selects a different phase
of that stream. `Loop.timing` proves the distinct read dates are
necessary. The test above checks the active record. The invariant
observer for the original unedited history has no obligation to
accept a modified history.

## Replay

```sh
lake build Rule30.TwoSixValveRelayWorld
python -m unittest discover -s tests -p 'test_two_six_valve_relay.py'
python -m research two_six_valve_relay --display
python -m research two_six_valve_relay --compact --display --max-rays 29
```

The Lean theorem uses the full stored program format for all programs.
The Python column backend costs exponential space in the number of
rays. A full three-label program would already require 33 rays at
boot. The first replay uses the full format for one INC-X instruction
that loops to itself. Its intervention changes the next sampled zero
bit, while the only possible label stays 0.

The second replay uses a separate compact encoding to exercise both
exits of the three-label example. Two physical bits select the axes
for the increment and decrement. The control graph is fixed. The
clock rereads those bits and the active record on both futures. This
numerical experiment has a different header and different dates
from the full-format theorem.

| Compact replay | No edit | Flip one cell |
|---|---:|---:|
| Contact tick | 758,184 | 758,184 |
| Physical site | 758,163 | 758,163 |
| Closeout delay | 0 | 0 |
| Packed result | 2 | 3 |
| Next instruction tick | 6,132,136 | 8,229,288 |
| Zero sample tick | 6,132,460 | 8,229,452 |
| Zero bit | 0 | 1 |
| Destination label | 0 | 2 |
| Display tick | 61,706,664 | 164,467,112 |
