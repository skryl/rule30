# Live counter and first underflow

A program is a sequence over `+`, `-` and `.`, starting with counter zero.
One Rule 30 orbit executes the instructions on a fixed clock. Every
instruction generates a zero flag, uses it in local logic and keeps
an unbounded count available for the next instruction. An attempted
decrement of zero raises a raw alarm.

At command index `j`, starting with zero, observe a **single cell** at

```text
tick   7 + 1275j
site  −19 − 541j
```

The first high occurs exactly at the first underflow. When every command
is legal, all these samples stay low forever. The theorem applies up to
and including the first high. It leaves later behavior unconstrained.
The clock and moving sample line are prescribed. Searching the entire
space-time diagram for a high would not work.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twin_guard '++.-+---'
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twin_guard.py'
```

The example first signals underflow on its last command at tick 8932,
site −3806. The runner records actual cells with the available fast
backend. A separate diagnostic can toggle an alarm after observing it.
The tests verify the raw pulse count, all sixteen Boolean tables,
unconsumed instruction words, fixed periodic tails and the diagnostic.

## Input and arithmetic

At tick `t`, ray `n` means site `t−n`. Each instruction is two literal
908-bit records on the initial row. Each record contains a 195-ray gate
and the same 713-ray word MINUS from [the two-speed race](TWIN_RACE.md).
A short launch prefix puts the count at zero at tick 4, ray 22.
The commands start at ticks `4+1275j`, rays `22+1816j`. Words occupying
later rays remain ready for use when reached.

| Command | Records | Gate 1 | Gate 2 | Result |
| --- | --- | --- | --- | --- |
| `+` | 11 | add 1 | hold | i + 1 |
| `-` | 00 | hold | subtract 1 | i − 1 if positive |
| `.` | 10 | add 1 | subtract 1 | i |

The first gate receives `i`, represented by that many full 15-tick
periods before a marker. It writes a new marker and preserves every
period. MINUS then adds 33 or 34 periods according to that marker.
The first record spends 33 periods and the second spends 34. Thus
the net change is the population of the two command bits minus one.

The two initial words have a fixed phase independent of earlier
instructions, later instructions and the running count. A repeating
tail of `l` commands gives a repeating western input of period
`1816l`. The replay uses a single repeating HOLD unless given a
different periodic suffix.

## Where the decision happens

Let `t,n` be the starting tick and ray of an instruction, `b` its first
record bit and `z` the predicate `i == 0`.

| Tick | Ray | Computed value |
| --- | --- | --- |
| t + 1 | n | z |
| t + 2 | n + 1, n + 2 | two copies of z |
| t + 2 | n + 3 | b |
| t + 3 | n + 3 | z XOR b |
| t + 3 | n + 4 | z AND (NOT b) |
| t + 135 | n + 194 | i ≠ 0 |
| t + 633 | n + 912 | next gate's alarm |

Only a decrement starts with zero, so the AND cell is precisely
the underflow flag. In fact all sixteen Boolean functions of `z,b`
occur at individual fixed cells within ten ticks. These cells share
one computation. They are not sixteen independent output wires.

Three intervention proofs distinguish the control mechanism from
observation. On a positive input, raising just the first zero flag
causes a fresh zero at the end of the gate. On a SET record, lowering
just the XOR cell does the same. On a valid decrement, raising just
the alarm cell resets the count and makes the next gate signal
underflow 630 ticks later. Each trial changes exactly one cell.
All three leave the continuation intact. Ordinary execution uses
none of the interventions.

## Computational strength and limits

The family of programs `+` repeated m times, then `-` repeated n times,
then HOLD forever, alarms if and only if `m < n`. All have the same
periodic exterior and the same finite alphabet. Suppose a finite-state
reader remembered only a state after the increment prefix. Two different
prefix lengths m and k with m < k must reach the same state. Appending
k decrements and the identical exterior then demands different answers,
a contradiction. This proves a nonregular language for the literal
program encoding.

The command stream remains prescribed. The local decision already
controls a physical reset gate, but ordinary execution generates that
reset only when the old count is zero. The machine still needs a live
decision that selects different useful future arithmetic, and a way to
retain or address a second independent unbounded store. The result is
a one-counter underflow test. Universality remains open.

## Lean certificates

Under [Rule30](../../../Rule30) the files have prefix
`BobbinRelayRailTwinStageRaceGuard`.

* `Run`, `Read`, `Port`, `Branch`, `Xor` and `XorRun` prove count
  preservation, the generated bits and the causal control port.
* `Update`, `Stable`, `Stock` and `Program` implement the instruction
  stream at ordinary positive times and prove its raw layout.
* [Alarm](../../../Rule30/BobbinRelayRailTwinStageRaceGuardAlarm.lean)
  proves `Stable.firstUnderflow` and `Stable.infinite`.
* `Table` and `Trip` prove the Boolean tables and intervention on the
  underflow cell.
* [Family](../../../Rule30/BobbinRelayRailTwinStageRaceGuardFamily.lean)
  proves `Stable.common`, `Stable.comparison` and `Stable.unbounded`.
