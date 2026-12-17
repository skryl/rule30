# Regenerating a Braid station indefinitely

A 15-cell Rule 30 station can read a saved result with a fresh input,
emit its answer and rebuild itself to repeat the process. Its position
moves **16 cells west every 29 ticks**. The stored bit becomes a real
operand of the next gate, even though the moving latch has been reset.
The construction always has two independent data cells, one stored bit
and one incoming pin.

## One round

Number sites from the current station origin J. Reading the 15 bits in
increasing site order, with the first as the low digit, gives
`21010 + b + 8192 d`. Here d is saved at J + 13 and b enters at J.
The latch at J + 8 is zero. All cells east of J + 14 may be arbitrary.

| Tick | Physical action |
| ---: | --- |
| 0 | A 23-cell command reads d and b. |
| 17 | A nine-cell Braid packet starts at J − 6. Its latch at J + 2 is the answer. |
| 29 | A 22-cell reset command has rebuilt the 15-cell station at J − 16. Site J − 3 holds that answer. Site J − 8 is zero. The next pin is at J − 16. |
| 46 | The next read has consumed the saved answer with the next pin. |

The modes are `nor` for NOR, `or` for OR, `keep` for d AND NOT b,
and `imply` for d implies b. Each command can be selected independently.
For example, repeated NOR with zero pins complements the saved bit at
every round. A diagnostic change to just the first emitted answer at
site 2 and tick 17 changes every subsequent read forever. The
[recurrence proof](../../../Rule30/ForwardLoomBraidRelayLoop.lean) shows the
altered value and its complement at exact recurring spacetime positions.

## What is installed

The western control can be chosen before the initial operand cells or
the entire eastern tail. A sequence of N complete rounds takes 45N
control cells and 15 initial station cells, with blank exteriors allowed.
Infinite programs have an infinite control half-line. Eventually
periodic programs admit a periodic western exterior shared by all data
on that program, although its period can depend on the program.

After any number of rounds, a final read can feed the stationary
[Intake](../intake/README.md) writer. The two-low detector is
correct **starting at arrival**. Earlier motion can trigger unrelated
gaps at that same site. The exact infinite-left inverse is used in the
delivery theorem. The finite replay includes the inverse through the
sampled cone. Its source comparison still concerns the marked issue
of 11. Further work is needed for quiet startup and intrinsic empty-queue
detection.

This is an arbitrarily long sequence of active reads and writes on a
fixed amount of data. Later incoming pins are encoded by the initial
control. Functional completeness of NOR does not grant arbitrary
wiring, unbounded active storage or Turing universality.

## Reproduce

```sh
python -m research forward_loom_braid_relay
python -m research forward_loom_braid_relay --finish 001
python -m unittest discover -s tests -p test_forward_loom_braid_relay.py
lake build Rule30.ForwardLoomBraidRelayLoop
```

The second example starts six rounds at site 213, reaches the stationary
receiver at tick 191 and signals at tick 405. It also reports the
unrelated double low at tick 3.

All declarations are in `Rule30.ForwardLoom.Braid.Relay`.
[Relay](../../../Rule30/ForwardLoomBraidRelay.lean),
[Guard](../../../Rule30/ForwardLoomBraidRelayGuard.lean) and
[Safe](../../../Rule30/ForwardLoomBraidRelaySafe.lean) certify all commands by
kernel reduction. [Turn](../../../Rule30/ForwardLoomBraidRelayTurn.lean) and
[Pins](../../../Rule30/ForwardLoomBraidRelayPins.lean) establish exact
regeneration and independent changes. [Series](../../../Rule30/ForwardLoomBraidRelaySeries.lean)
proves all reads on one orbit. [Period](../../../Rule30/ForwardLoomBraidRelayPeriod.lean)
covers finite and periodic installations. [Exit](../../../Rule30/ForwardLoomBraidRelayExit.lean)
proves delivery to the stationary receiver.
