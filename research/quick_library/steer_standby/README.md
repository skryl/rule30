# An indefinitely waiting stationary receiver

Read **six consecutive lows at site 0**, starting on any ordinary tick.
The receiver starts from the same row regardless of when a request
might arrive. Its unedited Rule 30 clock is quiet forever. A diagnostic
high at any one of three contact slots sets a latch. Every subsequent
frame contains another alarm, even if that was the only high delivered.

The contact is a **physical input specification**. The replay sets a
designated cell high at the requested tick. Rule 30 runs everywhere
else. Supplying such a change from a running tag program on one
unedited orbit remains open. In fact, every initial continuation from
site 10 eastward leaves this particular initial clock quiet. A source
appended there alone cannot drive it.

## Three opportunities per visit

Each frame lasts 18 ticks. Use the following mask bits independently.
Zero skips the opportunity. A request sets the indicated site to one.

| Mask bit | Offset in frame | Site |
|---:|---:|---:|
| 1 | 3 | 1 |
| 2 | 7 | 1 |
| 4 | 9 | 3 |

The receiver stores a bit in ten physical cells, sites 0 through 9.
At frame boundaries these read `0x2aa` before a delivery and `0x3ad`
thereafter, low bit first. All other cells to the east may be arbitrary
at frame entry. After the first successful contact, the other eligible
inputs already read high. Duplicate deliveries have no further effect.

| Condition | Site 0 over the frame |
|---|---|
| Waiting | `001010101010101000` |
| First high at offset 3 | `001000000010100010` |
| First high at offset 7 | `001010100010100010` |
| First high at offset 9 | `001010101010100010` |
| Already latched | `100000000010100010` |

The waiting pattern has at most five consecutive lows, including across
boundaries. In each latched frame nine lows follow the initial high.
Any subset of requests may be lost. As long as a high reaches an
eligible slot at least once, a listener starting arbitrarily late
will see the six lows. The detector itself needs no frame alignment.
The theorem makes no assumption that a train of arbitrary physical
pulses automatically hits a slot.

## Installation

Start with `0x2aa` in the register. Sites −18 through −1 are
`0x31b12` in the same low-site-first convention. The full west is
given by the following 18-bit column recurrence. Bit zero is tick zero.

1. Begin with A = `0x35dfd`, B = 0, at site −1.
2. Put the low bit of A in the initial row.
3. Move one site west. Replace A, B by
   `rotate_right_18(A,1) XOR (A OR B), A` and repeat.

After the first 20 sites the column pair repeats every 8,370 sites.
Thus the western exterior has a fixed finite period.
The [clock proof](../../../Rule30/QuickLibrarySteerStandbyClock.lean) checks
that recurrence and its boundary. [Table](../../../Rule30/QuickLibrarySteerStandbyTable.lean)
checks possible prefixes during each of the five paths. [Pulse](../../../Rule30/QuickLibrarySteerStandbyPulse.lean)
and [Frame](../../../Rule30/QuickLibrarySteerStandbyFrame.lean) verify high
arrivals and every intermediate tick. [Run](../../../Rule30/QuickLibrarySteerStandbyRun.lean)
and [Alarm](../../../Rule30/QuickLibrarySteerStandbyAlarm.lean) prove indefinite
waiting, repeated deliveries and detection after every cutoff.

## Replay

```sh
lake build Rule30.QuickLibrarySteerStandbyAlarm
make orbit_fast
python -m research quick_library_steer_standby 0000
python -m research quick_library_steer_standby 1 --wait 1000
python -m research quick_library_steer_standby 00477 --suffix 111001
python -m unittest discover -s tests -p test_quick_library_steer_standby.py
```

With 1,000 empty frames and mask 1, the first delivery is at tick
18,003 on site 1. The first alarm window at site 0 begins on
that same tick and completes five ticks later. The replay checks
all three pins, both frame words and every sample of site 0.
Lean covers infinite waiting and infinitely many future alarms.
