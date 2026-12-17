# A second intervention separates local contact from transmission

Use the [ordinary Canal installation](../overview/README.md) with
initial tape 1, sender at b = 41n and fixed detector 01 at sites 0
and 1. The generated write at tick 196 is low at site b+248.
At tick 1,131 the evolving row has a second low bit at b+4.
The first row below is the original run. Each other row is a
comparison in which one or both indicated bits are changed.

| Value at b+248, tick 196 | Value at b+4, tick 1,131 | First local 01 at b | First 01 at detector, n ≥ 1 |
| --- | --- | --- | --- |
| 0 | 0 | 1,142 with 0x0ADB | 1,142 + 129n |
| 0 | 1 | Never | Never |
| 1 | 1 | Never | Never |
| 1 | 0 | 1,142 with 0x06FB | Never |

Raising only the generated write makes the later bit high on its
own. Forcing that later bit low again restores a local contact at
the same time. The surrounding sixteen bits differ. At the next
station to the west, the modified row enters a permanent silent
set by tick 1,325. At zero separation the local pair itself is
the detector and both contacts report.

The unmodified row at tick 1,131 has **0x405F4** on sites b+1
through b+19, with the low bit at b+1. Replacing all higher cells
arbitrarily still gives the original arrivals. Setting b+4 high
gives **0x405FC** instead, with immediate permanent silence under
the same unrestricted higher continuation. This nineteen-bit
switch law uses the actual generated row. The claim for the
two interventions together uses the full edited history.

Import [WatchHeadCanalDeflect](../../../Rule30/WatchHeadCanalDeflect.lean).
The main results in Sentry.Canal are `present`, `launchKey`,
`lockKey`, `pin`, `contrast` and `rejected`.
Run `python -m research watch_head_canal_gate 3` to compare the four
histories at separation three. The replay restarts the exact
finite patch at tick 1,131. Each permanent silence result follows
from the Lean closure proof.
