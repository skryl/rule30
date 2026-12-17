# A stationary alarm on a growing clock

At every tick, compare sites 0 and −8, and sites −1 and −9. Report
if either pair differs. The same four sites work for every input
and all time. The observer keeps no state and needs no schedule.

The alarm eventually reports exactly when **A OR B** is true. A
bit generated after ten ticks chooses the timing. Positive runs
also grow moving clocks of unbounded least period. Their growth
and subsequent reports do not test whether a universal source
program has halted.

## Replay

```sh
python3 -m research penta_toll_swift_bell --details --next
python3 -m research penta_toll_swift_bell --delay 7 --through 2400
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_bell.py' -v
```

For a nonnegative delay parameter `n`, put `D = 8(n+3)`. The
background repeats `11100000` in both directions, starting at
site 0. Write literal bits A and B at `D+3` and `D+5`. There are
no further writes in the ordinary run. At tick 10, site `D−2`
contains `A OR NOT B`. The last column below uses a separate
comparison run with just that generated bit reversed.

| AB | Generated bit | First ordinary report | First report after reversal |
| --- | --- | --- | --- |
| 00 | 1 | Never | D+8 |
| 01 | 0 | D+8 | D+16 |
| 10 | 1 | D+16 | D+8 |
| 11 | 1 | D+16 | D+8 |

On every branch with first report `F`, each interval from `t` to
`2t−F` inclusive contains a report for `t ≥ F`. Reversal tests
sensitivity. The alarm itself never reverses a cell.

## Where the later reports come from

Label a moving cell at tick `t` by `j = site + t − D`. The initial
clock has least period five on its ray. A zero column in these
coordinates separates successive clocks. A new clock either keeps
the previous period or doubles it. In a doubling, the new bit
complements after one old period, while the bit eight cells west
repeats. At least one of those two dates has a mismatch.

Any such mismatch west of the station forces a report by the time
light can reach site 0 from the mismatch. Reversing the generated
bit in a separate comparison changes the second channel when the
change reaches site −9. The first channel is still unchanged then.
Consequently the combined alarm can stay high if that first channel
is already high.

With `AB = 01` and `D = 24`, the replay settles periods 5, 10 and
20 on rays 8, 83 and 106 by ticks 10, 380 and 600. Two independent
single-cell comparisons illustrate both outcomes.

| Period | Tick and site | Stationary sample | Channels before | Channels after |
| --- | --- | --- | --- | --- |
| 10 | 385 at −278 | 654 | 01 | 00 |
| 20 | 610 at −480 | 1081 | 11 | 10 |

The tests check both examples against separately evolved full
light cones. The optional `--next` solves the circular recurrence
for the settled 20-bit word. It finds a return after 842,348
columns and predicts period 40 at ray 842,455 by tick 16,847,560.
This last number is a finite circular-word calculation. The replay
does not evolve the full cone to that date or formally certify that
particular number.

## Proof map

- [Stationary comparison and causal deadline](../../../Rule30/PentaTollSwiftWakeBell.lean)
- [Least periods](../../../Rule30/PentaTollSwiftWakeBellPeriod.lean),
  [doubling and reports](../../../Rule30/PentaTollSwiftWakeBellPower.lean)
  and [the persistent background defect](../../../Rule30/PentaTollSwiftWakeBellEther.lean)
- [Finite row calculation](../../../Rule30/PentaTollSwiftWakeBellTable.lean),
  [generated gate](../../../Rule30/PentaTollSwiftWakeBellGate.lean)
  and [all ordinary and comparison branches](../../../Rule30/PentaTollSwiftWakeBellRoute.lean)
- [Literal installation](../../../Rule30/PentaTollSwiftWakeBellInstall.lean),
  [first and recurring reports](../../../Rule30/PentaTollSwiftWakeBellResult.lean)
  and [the same station at unbounded clock widths](../../../Rule30/PentaTollSwiftWakeBellVisible.lean)
