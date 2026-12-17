# Recognizing a write that changes its source

The [Quick register](../lamp_loop/README.md) repeatedly sends a one
from site 4 to site 2 and then writes a **zero back to site 4**.
The next instruction starts one tick after the write. Restoring the
old one on a separate comparison copy reverses that instruction's
command without changing its start time. The original trajectory uses
ordinary Rule 30 throughout.

Three stationary tests describe increasingly detailed events. Each
tests a single row and has no memory, phase input or supplied dates.
A launch occurs at a round boundary, eight ticks before the write.

| Test | Sites read | What a report means | Waiting bound from any tick |
| --- | --- | --- | ---: |
| Literal pattern `1101` | 1 through 4 | A transfer of one starts now. At its own launch or within seven more rounds a transfer of one will overwrite the source with zero. | 1,160 ticks to a report |
| Exact overwrite | 1 through 12 | This very transfer of one will overwrite its source with zero. | 1,216 ticks to a report |
| Every switch | 13 specified sites, or a test within the 19-cell interval −6 through 12 | The next round boundary has the opposite bit at site 4. | 1,200 ticks to a report |

The two exact tests are fixed Boolean functions of the observed cells.
These bounds hold on every finite word satisfying the register invariant.
Each detector reports indefinitely. Its eventual firing alone cannot
serve as a selective halt test. The results concern the near end of a
growing word and do not establish access to arbitrary distant memory.

## What happens on the orbit

At a launch with sites 1 through 4 equal to `1101`, site 4 supplies
a one. Four ordinary ticks later the capture at site 2 holds that one.
Four more ticks later both register copies are one. Site 4 receives
the captured bit XOR an eastern input from the capture row.

When the eastern input is one, the source changes to zero. This
[overwrite](../../../Rule30/LampRenewWrite.lean) has two distinct
physical consequences, checked with separate copies of the trajectory.

* Changing the capture to zero restores the old source value and
  switches the interval between instructions from eight ticks to sixteen.
* Restoring only the written data at site 4 preserves both register
  copies. The next command at site 5 reverses on the same instruction
  row, by the Rule 30 update at that site.

The four-site pattern is enough for a bounded guarantee. Starting from
any such transfer, the old source stays high on each round boundary
until a high transfer changes it. Every intervening instruction is
short. To [prove the bound](../../../Rule30/LampRenewBound.lean), keep
all twelve-site prefixes beginning with `1101`, remove paths as soon
as the desired transfer launches and allow a fresh arbitrary eastern
neighbor at each tick. The live prefix counts before filtering at
successive round boundaries are 256, 44, 61, 53, 42, 34, 21 and 13.
The last thirteen all launch the write. Allowing more freedom than
a real exterior preserves every real trajectory.

Seven further rounds are sometimes necessary. The
[sharp example](../../../Rule30/LampRenewResult.lean) uses word
`0x595d0e7b`, with site 1 at the least significant bit.

| Tick | Event |
| ---: | --- |
| 0, 8, 24 | The four-site signal appears, but each transfer leaves the source high. |
| 56 | The exact overwrite test fires for the first time. |
| 60 | Site 2 captures one. |
| 64 | Site 4 changes from one to zero. |
| 65 | The next instruction uses that zero. Restoring the old value changes its command. |
| 71 | The fixed gate sees `000`. The restored copy sees `001`. |
| 73 | The restored copy starts another instruction. |
| 81 | The unedited orbit starts its next instruction. |

## Two exact tests

For [high-transfer overwrites](../../../Rule30/LampRenewAlarm.lean)
require `1101` on sites 1 through 4. The eight cells at sites 5
through 12 address a 256-bit table, with the low bit at site 5.
Exactly 197 addresses produce the overwrite. The table follows by
evolving the finite prefix for eight ticks under the known boundary.
The last bit required for site 4 is its eastern neighbor at distance
eight on the launch row. The replay uses the resulting constant bit
table. There is no future observation.

For [all switches](../../../Rule30/LampRenewEvery.lean) including
writes of one, require both sites −7 and −6 high. This identifies the
round boundary. Read sites 1 and 3 through 12. The two register copies
agree, so site 1 supplies both bits for the local calculation. Compare
the current and next value of site 4 by a fixed 2,048-bit table.
A [second version](../../../Rule30/LampRenewWindow.lean) substitutes
clock sites −6, −5, −4 and −1, requiring `1010` there. The entire
test then fits in the 19-cell interval −6 through 12.

The [stream theorem](../../../Rule30/LampRenewStream.lean) covers the
first report from any ordinary tick and every succeeding report.
Reports alternate between falling and rising switches. At each one,
restoring the old value alone changes the four-cell field of the next
instruction. A falling switch always leaves the register enabled and
changes the next command under restoration. A rising switch can instead
start the long recovery interval, during which the new bit returns to
site 1 twice.

## Why the site counts are sharp

The lower bounds apply to **exact reporting on the launch row** with
arbitrary Boolean logic, already for inputs starting with two high
register copies. They impose no restriction on spacing or the side of
the register where the observer may look. They make no claim about a
later test, a test that tolerates false reports, or a reader with memory.

For [transfer overwrites](../../../Rule30/LampRenewLower.lean), ten
pairs of valid input words force each of sites 3 through 12 separately.
One pair of reachable rows differs only at the register copies, so
the observer must include at least one of sites 1 and 2. If it includes
only one, a row from the wrong phase agrees on the observed positive
sites with a genuine launch. A further observation is necessary.
The twelve-site test attains the bound.

For [all switches](../../../Rule30/LampRenewCount.lean) a different
set of pairs again forces the ten data sites and one register copy.
Wrong-phase examples at ticks 2 and 4 agree on the entire positive
half with true launches. Another example at tick 1 agrees through
site 18. No individual western cell separates phase zero from all
three phases, so at least thirteen sites are needed. Moreover every
cell from −5 through 0 agrees between phases zero and one. To distinguish
the tick-1 example a test must reach site −6 or farther west, or extend
past site 18. It must also include site 12 and at least one nonpositive
site. A contiguous interval must therefore have at least nineteen cells.

## Reproduce the results

```sh
python -m research.general.lamp_renew.lamp_renew
python -m research.general.lamp_renew.lamp_renew --example
python -m unittest tests.python.general.test_lamp_renew -v
lake build Rule30.LampRenewResult
```

The default replay checks both exact tests on each ordinary row against
the actual value eight ticks later. The example also checks the strip
and the two diagnostics separately.
