# One register writes into another

Load two independent cells U and X at sites 0 and 8. A sender
computes NOT X. Its output reaches a receiving cell, where a second
gate combines it with U. A later marker records U OR X and the next
gate reads that value. The marker and its successor return every
108 ticks.

```sh
python3 -m research routed_writes 01
python3 -m research routed_writes 01 --flips 010
```

The first replay has no intervention. The second flips the receiving
cell at tick 8. The table shows each value immediately before any flip.

| Tick | Site | Role | Ordinary | Diagnostic |
| --- | --- | --- | --- | --- |
| 5 | 13 | Sender output | 0 | 0 |
| 8 | 12 | Receiver high | 0 | 0 |
| 11 | 11 | Receiver low | 0 | 1 |
| 31 | −1 | Marker high | 1 | 0 |
| 35 | −3 | Next gate | 0 | 1 |
| 139 | −49 | Marker high again | 1 | 0 |
| 143 | −51 | Next gate again | 0 | 1 |

## Where the bits travel

With y = site − tick, the initial string from y = 0 through 20 is
`U1100110X110111010001`. The first five cells are the receiver,
followed by three spacers and a 13-cell [bank](../bank/README.md) with X and 1
as its input pair. The right tail is blank. A fixed 36-cell command,
packed from its lowest site as `0x990278da9`, lies immediately to the
left. Only the two cells U and X vary with the input.

At tick 5 the output at y = 8 is NOT X. The receiving cell at y = 4
holds this value at tick 8. At tick 11 the cell at y = 0 holds
U XOR (NOT X). To see how each write affects the next, independently
flip those three cells after observing them. Denote the flip flags
by a, b and c, in time order. The three observed values become

    NOT X
    (NOT X) XOR a
    U XOR (NOT X) XOR a XOR b

The marker at tick 31 has high bit Q = U OR (X XOR a XOR b XOR c).
The high bit at tick 35 equals NOT Q. With U = 0, a single flip at
any of the three writes reverses both results. At tick 31 + 108k and
35 + 108k the sites −1 − 48k and −3 − 48k report the same Q and NOT Q.

## What survives

In all 32 cases, including every diagnostic, the marker starts the
[three-phase controller](../bank/README.md) with its entire infinite program
intact. The initial left background has one fixed phase and period
for all inputs. The replay reconstructs as much of it as the chosen
display needs. The initial transfer happens once. The three phases
then recur indefinitely.

| Lean file | Result |
| --- | --- |
| [Transfer](../../../Rule30/Crossing/Transfer.lean) | Three physical writes and their effect on the marker |
| [Deliver](../../../Rule30/Crossing/Deliver.lean) | Common tails, protected unread program and restored bank |
| [Readout](../../../Rule30/Crossing/Readout.lean) | Physical sites and diagnostic dependence at every return |

```sh
lake build Rule30.Crossing.Readout
python3 -m unittest discover -s tests -p test_routed_writes.py -v
```
