# Nine sweeps per division

A short operation has a useful limitation. Each group of nine sweeps
reduces 25 input packets to five, with a correction at the boundary.
For a fixed initial cut and control word, **at most one population
residue can continue to the next group**. Following n groups restricts
the original packet count to a single residue modulo 5^(n+1).
So this fast divider alone cannot repeatedly select two branches
based on the next data digit.

A concrete 134-letter controller works for four successive divisions
on every initial population of 2,730 + 3,125k packets. The controller
disappears on the fourth. A fresh controller or a phase signal is
never supplied during these runs.

## The packet rule

The five packets are `1`, `1`, `23`, `2`, `2`, repeated in that order.
The two-digit packet moves the cursor by one. After 25 packets the
entire sequence of packet identities and cursors repeats. The index
i from 0 through 24 labels a **packet boundary**, not a location
in a Rule 30 orbit.

Each boundary has a nine-digit phase history. Sending its packet
through that history advances to the next boundary's history.
Only boundaries 10, 13, 14, 15 and 18 emit a packet. In sequence
they emit one copy of `112322`. This is a finite set of
[25 checked identities](../../../Rule30/BobbinLogicReturnPressureNine.lean).
Joining them proves the transformation for arbitrary finite strips.

At the right edge of a strip lies the controller C. Its first exit
phase has to be the second phase at the left edge. Since it adds
the number of 3s in C to its first input phase, this fixes its
first input phase. Together with the packet identity at the right
edge, that determines the entire nine-sweep input history.
Check the other seven intermediate phases and take the final exit as
the next starting cursor. The actual surviving letters of C become
the new controller.

[Nine.forced and Nine.lift](../../../Rule30/BobbinLogicReturnPressureNineWalk.lean)
prove that this transition is deterministic and that any finite
successful path supports arbitrarily large populations.
[Nine.widths](../../../Rule30/BobbinLogicReturnPressureNineWidths.lean)
proves the restriction on population residues. In particular,
a run that follows the divider for n groups with x packets also
follows it with x + 5^(n+1)d packets, for every natural d. It then
has 5d extra packets and exactly the same surviving control word.
The restriction concerns trajectories using these 25 histories.
Other histories or encodings remain possible.

## Four successive divisions

The [native search](pressure_nine.cpp) starts at the empty controller
with both cuts at zero and works backward. At one step it finds a
shortest control producing the specified output and cuts. It uses
bidirectional breadth-first search on the 5^9 phase histories paired
with a position in the target word. Repeating that choice is greedy
and makes no global minimality claim.

The [literal binary replay](bobbin_logic_return_pressure_nine.py)
applies the five original appendants to an ordinary binary tape.
For the smallest accepted population it gives these checkpoints.

| Sweeps | Commands | Packets | Control letters |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 2,730 | 134 |
| 9 | 104,396 | 548 | 68 |
| 18 | 127,426 | 108 | 28 |
| 27 | 132,546 | 23 | 10 |
| 36 | 133,638 | 5 | 0 |

[Four.binary and Four.exactWidths](../../../Rule30/BobbinLogicReturnPressureNineFour.lean)
prove the literal source result and exact accepted widths. Five
packets remain in this example. An empty controller is distinct
from source exhaustion or a physical halt alarm.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_pressure_nine
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_pressure_nine
lake build Rule30.BobbinLogicReturnPressureNineFour
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/pressure_nine.cpp -o /tmp/pressure-nine
/tmp/pressure-nine 4
```
