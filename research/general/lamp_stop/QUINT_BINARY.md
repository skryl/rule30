# One command bit, five states and an all-time alarm

The [five-state register](QUINT.md) also admits a binary instruction set.
At an instruction boundary, call the east endpoint of the 14-cell
register `j`. Its immediate western neighbor at `j−14` is the command
bit. The next instruction begins 70 ticks later with its endpoint at
`j−28`.

| Incoming state | Cells in order from west to east | Command 0 | Command 1 |
|---|---|---:|---:|
| 0 | `11111111011010` | 1 | 3 |
| 1 | `11111111001100` | 3 | 4 |
| 2 | `11111111110001` | 0 | 1 |
| 3 | `11111111110110` | 2 | 2 |
| 4 | `11111111000111` | 4 | 0 |

Read each column as a permutation of the states. Composing exactly
ten commands realizes every one of the 120 permutations. For example,
`0001011100` reverses their order. There are seven ten-tick cards per
instruction. The ordinary Quint encoding of the answer appears after
six cards, with a state-0 bit at `j−26`. The seventh card restores the
binary entry format for the next command.

For the first instruction, changing the command changes exactly one
cell of the entire initial row with the rest of the program fixed.
For each later instruction the same statement applies at its actual
entry tick on the orbit. An edit there replaces that command while
retaining the state and all later instructions. Changing a later
command in the **initial encoding** can require changing many cells.

## The same stationary detector

Both instruction sets can send the final answer to a detector
watching the same 193 absolute sites −194 through −2. The detector
sees **one match** if the final state belongs to the selected class.
Otherwise it sees **no match at any tick**. Lean verifies this over
all times, including the period before any instruction has run to
completion. The detector never reads the instruction position, program
length or moving register.

| Register | Default accepted states | Inverted | Time to receiver input for n commands |
|---|---|---|---:|
| Original I/P/Q | 3 | 0, 1, 2, 4 | 30n + 7 |
| Binary | 1, 4 | 0, 2, 3 | 70n + 5 |

Appending P in the original encoding admits exactly state 0 from the
preceding program. For binary commands, states 1 and 3 provide a
convenient pair of distinct outcomes.

The receiver works by waiting for the first relevant difference at the
western edge of the final register. In the original encoding, six
ticks of common boundary behavior lead to a bit that is high only in
state 3. In the binary encoding four ticks lead to a zero followed by
a bit that is high only in states 1 and 4. In either case a last
Rule 30 update combines that bit with a fixed polarity bit. The
result goes directly into the same [terminal](../../../Rule30/GridRevisitPhaseDock.lean).
If the result is zero the terminal emits the fixed alarm.

For receiver time `d`, let `m = floor((11(d + 147) + 49) / 10)`.
The possible report tick is `d + 68m + 158`. The installer uses the
length and polarity to place this apparatus. Its finite patch has a
checkerboard exterior to the west and a blank exterior to the east.
The western preparation is identical for all incoming register states,
even when their answers differ.

## Two causal tests

The ordinary run needs no interventions. These optional tests change a
single cell **after** sampling its value.

```sh
python3 -m research.general.lamp_stop.quint_alarm 01 --state 3 --binary --scan
python3 -m research.general.lamp_stop.quint_alarm 01 --state 3 --binary --scan --flip 70 3401
```

Here the starting endpoint is 3443. The first instruction changes state 3
to state 2. The bit at site 3401 is now the next command. Left alone,
it sends the register to state 1 and triggers the detector at tick
22471. Flipping it instead sends the register to state 0 and suppresses
the alarm.

```sh
python3 -m research.general.lamp_stop.quint_alarm IQI --state 1 --scan
python3 -m research.general.lamp_stop.quint_alarm IQI --state 1 --scan --flip 60 2864
```

The second test uses the original encoding. The ordinary orbit stays
in state 1 and never fires. At tick 60 the edit changes the moving
**state** from 1 to 3 while leaving the final command I intact.
The detector then fires at tick 18819.

The replay checks every tick through one beyond the possible report
date with `--scan`, or the last three ticks by default. The proof
also covers all later ticks. Each finite program is encoded before
launch. The receiver does not supply a mechanism to keep appending or
choosing new instructions indefinitely.

## Proofs and replay

- [All ten-command permutations](../../../Rule30/LampStopQuintBinaryCode.lean)
- [Seven-card register transitions](../../../Rule30/LampStopQuintBinaryCards.lean)
- [Common western preparation](../../../Rule30/LampStopQuintBinaryLink.lean)
- [Physical program prefixes](../../../Rule30/LampStopQuintBinaryRun.lean)
- [Single-cell command replacement](../../../Rule30/LampStopQuintBinaryPin.lean)
- [Receiver and common boundary behavior](../../../Rule30/LampStopQuintReceiver.lean)
- [I/P/Q alarm](../../../Rule30/LampStopQuintAlarm.lean) and [edited branch](../../../Rule30/LampStopQuintAlarmInput.lean)
- [Binary alarm](../../../Rule30/LampStopQuintBinaryAlarm.lean) and [edited command](../../../Rule30/LampStopQuintBinaryAlarmInput.lean)
- [Compiler and register replay](quint_binary.py) and [alarm replay](quint_alarm.py)

```sh
python3 -m research.general.lamp_stop.quint_binary --permutation 4 3 2 1 0
python3 -m unittest tests.python.general.test_lamp_stop_quint_binary
```
