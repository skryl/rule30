# Switch · a stationary conditional stop

The [two-stop gate](../bell110_gate/README.md) now gets its stop
request from the returning state on an autonomous Rule 30 orbit. One common
program can produce an alarm for one initial state and stay quiet forever
for another. Both [short detectors](../bell110_clock/README.md)
remain exact at every ordinary tick, even as the instructions change.

## Try the same program twice

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_braid_bell110_switch 'r!.' --start A
python3 -m research forward_loom_braid_bell110_switch 'r!.' --start C
python3 -m research forward_loom_braid_bell110_switch 'r!.' --start C --cancel 1
```

Starting in **A**, the rotation gives B. The conditional stop leaves B
running and the hold leaves it there. Starting in **C**, the same rotation
gives A. This time the stop command changes A to the absorbing state **!**.

The cause is visible in the row. On the second run, at tick **139,855** sites
0 through 7 contain the low bits of 180. An ordinary hold on A would produce
176. The difference is a single high at site 2. Seventeen ticks later the
eight receiver cells at −9 through −2 are blank and D at −1 has gone low.
At tick **141,193** both detectors fire. In the third run a diagnostic
intervention suppresses just that high. A continues and the alarm stays
quiet. Both of the first two runs use only their initial row.

## Controls

Each lap takes 69,936 ticks. The commands differ solely in which 17-bit
instruction is installed at the end of the return. The labels represent
four states carried by the physical packet. In the Lean files A, B, C
and ! are called `high`, `middle`, `low` and `rise`, respectively.

| Command | Return word | From A | From B | From C | From ! |
|---|---:|---|---|---|---|
| `.` Hold | 85066 | A | B | C | ! |
| `x` Exchange B and C | 84400 | A | C | B | ! |
| `r` Rotate | 71348 | B | C | A | ! |
| `m` Merge B into C | 72260 | A | C | C | ! |
| `!` Stop A | 64162 | ! | B | C | ! |

These commands implement all **64 maps** that keep ! fixed. Each takes
five laps after compilation. For example, `compile_map("B!C")` sends
A to B, B to ! and C to C. The alarm can start during the five-lap block.
No later instruction can hide the event. The single site 2 controls a stop
on the A packet. Other packets may have a high there for unrelated reasons.

At each lap boundary the outgoing packet starts at site −9 and the arm
is at −1. A and ! have an identical eight-cell blank packet and opposite
arm bits. B carries 111 and C carries 001 at offsets 7, 5, 4. All sites
from zero upward are free at initialization. A fixed stream of commands
sets the same western half-line for all four inputs. An ultimately periodic
stream gives an ultimately periodic western background.

## Exact observation

When lap k starts in !, the alarm occurs at **69,936 k + 1,321**. It never
occurs otherwise. Either literal test is sufficient.

* Read `0111101010000` at site −878, starting at any tick.
* Look for `1000011110110011101` in one row at sites −890 through −872.

[Round](../../../Rule30/ForwardLoomBraidBell110SwitchRound.lean) proves the physical
transition, [Stream](../../../Rule30/ForwardLoomBraidBell110SwitchStream.lean) repeats
it and [Period](../../../Rule30/ForwardLoomBraidBell110SwitchPeriod.lean) handles
periodic tails. [Prefix](../../../Rule30/ForwardLoomBraidBell110SwitchPrefix.lean)
transfers the early part of the fixed-clock proof. The final part uses
[five smaller certificates](../../../Rule30/ForwardLoomBraidBell110SwitchData.lean),
one for each command. Each has a 3,285-cell strip and 1,970 sensor samples.
[Alarm](../../../Rule30/ForwardLoomBraidBell110SwitchAlarm.lean) proves that every
possible start time is covered, including windows that cross a return.
[Library](../../../Rule30/ForwardLoomBraidBell110SwitchLibrary.lean) proves the map
compiler and [Pin](../../../Rule30/ForwardLoomBraidBell110SwitchPin.lean) verifies
that replacing site 2 on the selected packet determines the physical alarm
1,338 ticks later while preserving the remaining program.

```sh
python3 -m research forward_loom_braid_bell110_switch --check-strip
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_bell110_switch.py'
```

The simulator checks both alarm patterns at every tick through the first
possible alarm following the supplied program. This is finite-state control.
The program picks when to test. The live state decides whether the stop
request succeeds. Generating this decision from an unbounded queue is open.
