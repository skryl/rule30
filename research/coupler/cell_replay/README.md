# A delayed one-bit test after 81 or 272 reloads

The [ten-cell program](../cell/README.md) operates on two ordinary
Rule 30 rows differing only at `a+200`. Its ten program cells start
at `a`, with phase-2 Flare to the west and zeros beyond the pin.
The fixed receiver is at `a−14`. The pin sets the time of arrival.

| Pin | Successful reloads | First high at `a+10` | First Wicket low | First receiver 010 ends |
|---|---:|---:|---:|---:|
| 0 | 272 | 5,984 | 6,039 | 6,074 |
| 1 | 81 | 1,782 | 1,837 | 1,872 |

The initial data east of `a−1` are the phase-11 row of the
[198-cell chart](../compact/README.md) followed by zeros, with
the pin set as indicated. The chart supplies only initial bits.
The orbit has no external drive. Every low at `a+10` reloads
the program after 22 ticks. On both rows, 22 ticks after the first
high the 15 cells at `a` read `0x4b8a`. This forces a release
33 ticks later for every remaining continuation to the east.
Both branches eventually release. A separate diagnostic clearing
the high cancels its scheduled report and excludes every report
through the next ten ticks.

The alternate 17-cell condition in [Cell](../cell/README.md) also
occurs on real rows. Five certified finite patches attain the
earliest possible release after one to five reloads respectively.

- [Replay](../../../Rule30/CouplerCellReplay.lean) checks a finite cone
  of any specified number of reloads.
- [Pins](../../../Rule30/CouplerCellPins.lean) supplies all seven rows.
- [Strike](../../../Rule30/CouplerCellStrike.lean) proves the first report
  and equality of the two initial rows outside the single pin.
- [Veto](../../../Rule30/CouplerCellVeto.lean) proves the causal test.
- [Native replay](../cell/coupler_cell.py) checks each full light cone
  and a second cone with the diagnostic edit.

This gives finite timing control at one fixed station. It leaves
open whether an indefinitely running queue can provide the same
sample sequence until an unknown halt time.
