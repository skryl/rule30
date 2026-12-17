# One stationary input gates a second station

An input at **site 12** controls a raw bit at **site 9 on tick 4**.
A low there reaches the next waiting station at **site 2 on tick 48**.
Its detector is simply **101 at site 0**, checked at every ordinary tick.
For the other input the detector stays silent forever. All higher cells
from site 26 onward are free, even on the silent branch.

The first table below includes a diagnostic copy. Flip only site 9 on
tick 4 after the upstream computation. Both outcomes swap, with exactly
the same reporting date. The ordinary run has no intervention.

| Input at 12 | Site 9 at tick 4 | First 101 at 0 | First 101 after the diagnostic flip |
|---|---|---|---|
| 0 | 1 | Never | Tick 48 |
| 1 | 0 | Tick 48 | Never |

## A two-input command

A second layout computes OR with the same detector. The two raw input
cells are now sites 12 and 13. Flipping the intermediate site on a
positive trial suppresses the alarm forever. Flipping it on the
all-zero trial is insufficient to produce a report in this layout.

| Inputs | Site 9 at tick 4 | First 101 at 0 |
|---|---|---|
| 00 | 1 | Never |
| 01 | 0 | Tick 36 |
| 10 | 0 | Tick 48 |
| 11 | 0 | Tick 68 |

The two layouts use the same period-seven western stock. For negative
sites, use zero exactly at sites congruent to 1 modulo 7. Pack the
first 26 nonnegative cells with the low bit at site 0.

```python
single = 0x1ffc2fd | (a << 12)
either = 0x2e4c2fd | (a << 12) | (b << 13)
```

## Why the detector works

The station visits every four ticks. A high at site 2 on a visit
restores the western half and sites 0 and 1. The trace at site 0
during the visit is `1001`. No pair of highs two ticks apart appears
in this repeated word. A low instead gives `101` at the beginning of
the visit. The same station shifted by seven sites computes the
upstream bit. Both pins initially hold a high.

[Clock](../../../Rule30/QuickLibrarySteerPicketClock.lean) and
[Alarm](../../../Rule30/QuickLibrarySteerPicketAlarm.lean) verify the visit
and the first possible detector hit. The
[table](../../../Rule30/QuickLibrarySteerPicketTable.lean) covers every
unspecified extension of each prefix. One class of prefixes only
transitions to that same class, guaranteeing all-time silence.
The others count down to a low. [Run](../../../Rule30/QuickLibrarySteerPicketRun.lean)
and [Gate](../../../Rule30/QuickLibrarySteerPicketGate.lean) prove the two
ordinary outcomes and the diagnostic comparison.

This is one selective hop. The upstream bit is produced at a known
visit. An arbitrary stream of arrivals and an unknown-time halt
packet from the tag computation remain open.

```sh
python -m research quick_library_steer_picket 1
python -m research quick_library_steer_picket 1 --edit
python -m research quick_library_steer_picket 1 1 --suffix 011001
python -m unittest discover -s tests -p test_quick_library_steer_picket.py
lake build Rule30.QuickLibrarySteerPicketGate
```

The replay returns the backend, the upstream reading before any flip
and the first date of 101. Only the proof establishes silence beyond
the replay interval.
