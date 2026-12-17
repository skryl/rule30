# A stored result chooses the next March command

On every iteration, [Duo](../../moving_reel/march_duo/README.md) computes a bit c
from the current operands a,b. It stores b,c behind 26 identical
cells and reads them back. Now one of the returning cells is
**the high bit of the next 13-cell command**. That cell alone
selects between clearing both lanes and routing a one to the lane
specified by b. The two outputs feed the next iteration.

| Generated c | Header | Returned pair |
| --- | --- | --- |
| 0 | `15df` | 00 |
| 1 | `05df` | 01 if b=0, 10 if b=1 |

The header is hexadecimal, with the low bit to the west.
For example, repeat the gate c = NOT a with both initial inputs
zero. Every round has exactly the same installation. The headers
read `05df, 05df, 15df` over and over.

```text
00 → 01 → 10 → 00 → 01 → 10 → …
```

The [feedback theorem](../../../Rule30/MarchSwitchProgram.lean) covers every
round on one unedited Rule 30 orbit. The [diagnostic](../../../Rule30/MarchSwitchRead.lean)
separately sets only the high bit, for either value of each operand
and stored result. Both possible instructions preserve the following
western program. The other cells of the returning payload, including
any copies of c, stay fixed at intervention time.

## Where to look

Literal independent inputs occupy sites 12 and 11. At tick 52 the
first round begins at x = −26. The following coordinates are relative
to a round beginning at site x, with a programmed delay d.

| Elapsed ticks | Site | Operation |
| --- | --- | --- |
| 26 | x−1 | Present a |
| 52 | x−14 | Present b |
| 130 | x−65 | Queue holds b,c |
| 312+52d | y = x−156−26d | Both operands in a 41-cell record |
| 330+52d | y+7 through y+19 | Read the header, ending with NOT c |
| 486+52d | y−58 | New round begins with b AND c, (NOT b) AND c |

The [18-tick ray](../../../Rule30/MarchSwitchRay.lean) places the data origin
at y+20. This exposes the cell at y+19 as the command high bit. One
[conditional pass and five KEEP passes](../../../Rule30/MarchSwitch.lean)
use the same boundary for both choices, for arbitrary remaining
eastern data. The [round](../../../Rule30/MarchSwitchRound.lean) and
[installer](../../../Rule30/MarchSwitchLine.lean) allow arbitrary predetermined
gates and delays. An eventually periodic schedule has a
[common eventually periodic west](../../../Rule30/MarchSwitchExterior.lean)
for all four input pairs. The east is blank from site 24.

There are three reachable output pairs. Clearing loses b.
The gate sequence and delay schedule remain fixed at initialization.
Preserving other independent memory while selecting an unbounded
sequence of operations is still open.

## Reproduce

```sh
lake build Rule30.MarchSwitchExterior
make orbit_fast
python3 -m unittest discover -s tests -p test_march_switch.py
python3 -c 'from research.march.switch.march_switch import replay; print(replay("3", 0, 0, 6))'
```

The [replay](march_switch.py) constructs the necessary portion
of the infinite seed for a requested number of rounds. The optional
`toggle` names a single round for a diagnostic flip. [Tests](../../../tests/python/march/test_march_switch.py)
include every gate and input pair, with and without intervention.
