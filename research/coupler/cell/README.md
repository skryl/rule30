# A ten-cell program that reloads after 22 ticks

At a stationary [Wicket](../wicket/README.md) let `a` be the first
site east of phase-2 Flare. Word bits are listed little-endian.
At `a..a+9` write `0x1aa`. Sample the next site `a+10` at ticks
`22j`. The samples are passive readings of ordinary Rule 30.

| Elapsed ticks from a low sample | Guaranteed prefix at the same station |
|---|---|
| 0 | 11 cells, `0x1aa` |
| 11 | 12 cells, `0x88a` |
| 22 | 10 cells, `0x1aa`, with a new sample |

The program reloads through **any number of low samples**, with
no assumption on the remaining east. The new sample can carry
fresh information. In the initial 18-cell panel
`0x279aa + 1024u + 32768v`, the first sample is `u`. If it is
low, the second is exactly `v`. The first Wicket low is at tick
44 if and only if `u=1` and `v=0`. Other branches may report later.

More generally, after `k` low samples the first Wicket low can occur
no sooner than tick `22k+44`. If the 17 cells starting at `a` read
`0x1f48a` at tick `22k+11`, the sample at `22k` was high and
the bound is attained. Every correctly phased fixed receiver
`i ≤ a−14` then sees its first report at `22k + 2(a−i) + 51`.
This condition is sufficient. A high sample alone need not release
at the bound. If all samples are low, no such receiver ever reports.

The verification projects 18 sites and admits both possible eastern
extensions at each tick. [Cell](../../../Rule30/CouplerCell.lean) derives
the projection from Rule 30. [Table](../../../Rule30/CouplerCellTable.lean)
checks the transfers, [Wait](../../../Rule30/CouplerCellWait.lean)
iterates them and [Result](../../../Rule30/CouplerCellResult.lean)
proves the two-bit test and the timing formula.

The missing step is a source on the same physical orbit supplying
the required delayed sample and release prefix. The conditional
iteration law does not establish an infinite stream of low samples,
or a queue-controlled release.
