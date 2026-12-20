# A generated bit becomes the next instruction

The [Quint register](QUINT.md) can turn a live Boolean value into a
[binary command](QUINT_BINARY.md), execute that command and return a
fresh Boolean value. The next step can use that value to generate
its own command. Lean proves this indefinitely on one Rule 30 orbit.

The [70-tick Twin instruction](QUINT_TWIN.md) also supports every
two-input Boolean function. Its two input bits can be independently
replaced at entry with all other cells of the row held fixed.

## One job

A job supplies a Boolean table and a bit `o`. The input is a live bit
`b`. The east endpoint of the entering register is `j`. Sites below
are absolute Rule 30 coordinates relative to that endpoint.

| Tick | Sites | Meaning |
|---:|---|---|
| 0 | j−4 and j−72 | Live value b and complemented operand ¬o |
| 42 | j−30 | Generated command d = b XOR o |
| 42 | j−29 through j−16 | Binary register in state 0 if b is low, 4 if high |
| 102 | j−53 through j−40 | Original register encoding both b and d |
| 522 | j−212 | New live bit, equal to the chosen table applied to b and o |

The next job starts at tick 522 with its east endpoint at `j−208`.
It generates the next command at tick 564, site `j−238`.

### Generating the command

The first 42 ticks are a local gate. This entire 73-cell input can
be set between **arbitrary surroundings**. Only two positions vary.

```text
west                                                                 east
O1110110101010111100011010000110110110001000000001010011011010001100B0010
```

Here `O` is the complement of the operand and `B` is the live bit.
The resulting 15 cells have the command at their western edge, with
the retained register immediately to its east. The 73-cell guarantee
ends there. Executing the command and later jobs uses additional
western data. In the longer installation a different operand can
change other western cells too.

### Consuming the command

All four command results are physically distinct. The binary command
acts on the register for six ten-tick cards.

| Live b | Command d | State after 102 ticks | Recovered operand b XOR d |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 0 |
| 0 | 1 | 3 | 1 |
| 1 | 0 | 4 | 1 |
| 1 | 1 | 0 | 0 |

A fixed program of fourteen 30-tick instructions then maps those states
back to a single live bit. Only the table determines this program.
To implement any of the sixteen two-input Boolean functions, send each
of the four states to 1 for a true table entry and 3 for false. The
remaining state 2 is unused. The instructions include an erasure E
that maps 3 to 1 while fixing every other state. Together with P and Q,
this permits every map from five states to five states.

## Try the causal test

```sh
python3 -m research.general.lamp_stop.quint_wire XOR:1 XOR:0 AND:0
python3 -m research.general.lamp_stop.quint_wire XOR:1 XOR:0 AND:0 --flip-command 0
python3 -m research.general.lamp_stop.quint_wire XOR:1 --alarm --scan
python3 -m research.general.lamp_stop.quint_wire XOR:1 --alarm --scan --flip-command 0
python3 -m unittest tests.python.general.test_lamp_stop_quint_wire
```

The first two runs start low. In the second run the simulator inverts
the very first generated command **after** recording it. Each later
operand stays the same. The first two raw commands are enough to see
that the intervention matters.

| Trace | Ordinary | One diagnostic flip |
|---|---|---|
| Entering bits plus final answer | 0110 | 0000 |
| Operand bits | 100 | 100 |
| Generated commands before any edit | 111 | 100 |
| Register states after each command | 300 | 111 |

The last two runs use a single job with the stationary alarm.
Ordinarily it reports at tick 51551. The intervention suppresses it.
The replay with `--scan` checks all ticks through 51552. The theorem
covers all time.

Job names can also be hexadecimal truth tables. The bits of a mask,
from least significant to most significant, correspond to inputs
00, 01, 10 and 11. For example `0x6:1` is `XOR:1`.

## What continues indefinitely

For an infinite XOR stream the output of each job is its own command.
An edit of **any** command changes **every** later command. This
remains true when the operand stream is periodic and both possible
initial live values use one common eventually periodic western exterior
and a blank east. The two initial rows differ at exactly one site.

This proves recurrent causal use of one live bit. The additional
operand stream and tables are installed in advance. An arbitrary
infinite stream can require an aperiodic exterior. For an eventually
periodic stream, the proved spatial period bound can be very large,
and the exterior may depend on the stream. The finite detector still
needs the number of jobs when the row is installed. A detector for
an unknown stopping time and a reusable unbounded memory remain open.

## Proofs

- [Input cards](../../../Rule30/LampStopQuintWireCards.lean), [complete 73-cell window](../../../Rule30/LampStopQuintWirePatch.lean) and [generated command](../../../Rule30/LampStopQuintWirePort.lean)
- [Binary execution and edits](../../../Rule30/LampStopQuintWireRead.lean)
- [Boolean tables](../../../Rule30/LampStopQuintWireLogic.lean) and [chained command sensitivity](../../../Rule30/LampStopQuintWireRun.lean)
- [Finite exteriors](../../../Rule30/LampStopQuintWireWest.lean) and [stationary all-time detector](../../../Rule30/LampStopQuintWireAlarm.lean)
- [Infinite loading](../../../Rule30/LampStopQuintWireStream.lean), [periodic exterior](../../../Rule30/LampStopQuintWirePeriod.lean) and [all future commands](../../../Rule30/LampStopQuintWireLoop.lean)
- [Simulator](quint_wire.py) and [tests](../../../tests/python/general/test_lamp_stop_quint_wire.py)
