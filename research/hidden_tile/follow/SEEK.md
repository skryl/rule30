# A one-cell probe of an unbounded period-34 field

A field stores bits f(0), f(1), … from west to east. At installation
the operator may **clear a set of physical cells**, chosen independently
of the stored data. Then ordinary Rule 30 runs unaided. The fixed word
`1110101010` at sites 0 through 9 eventually appears exactly when at least
one requested bit was high.

The query is destructive. A clear on an existing zero leaves the row
unchanged. An existing one changes to zero while the rest of its 31,671-cell
encoding remains intact. This overlap means the query performs local
masking at initialization. It is not a separately generated runtime
address or an unbounded sequence of reads.

| Quantity | Value |
| --- | --- |
| Slot k | Sites 161 + 31,671 k through 31,831 + 31,671 k |
| Probe k | Site 9,090 + 31,671 k |
| Least addressed one | k |
| Countdown | K = 11 + 39 k |
| First detector match | Tick 514 + 2,388 K |
| No addressed one | No match at any tick |

Theorems cover arbitrary bit sequences. For a finite installation take
all stored bits past a finite cutoff to be zero. Both infinite backgrounds
then have fixed absolute phases and periods 40,596 west and 31,671 east.
An arbitrary infinite sequence is a useful general theorem, not a finite
encoding of such an input.

## How a clear becomes a pulse

Each bit b occupies 34 [phase instructions](hidden_tile_follow_phase.py).
In processing order, from east to west, they are

```
00000000000000000 101111   b !b 0   00001011
```

Both valid encodings stay dormant forever while waiting. Either passes
an arriving base pulse to the west, again in the base state, after
23,868 ticks. At initialization the probe cell is exactly b. Clearing a
stored one changes the middle three instructions. A 2,868-cell light
cone suffices to show that this patch now produces a low pulse at tick
900, independent of all cells past its eastern edge. The eight trailing
instructions convert that pulse into base at tick 6,732.

Therefore the first addressed one at k launches a base pulse that passes
through k intact slots before reaching the [countdown](COUNTDOWN.md).
The total time is 6,732 + 23,868 k = 612 (11 + 39 k). Even infinitely
many additional launches farther east cannot change that first event.
After the hit, the detector's first cell travels west in the persistent
register. It is read 612 sites farther west every 1,776 ticks.

## Checks

[Slot behavior](../../../Rule30/HiddenFollowSeek.lean),
[complete row and independent clear requests](../../../Rule30/HiddenFollowSeekLoad.lean)
and [all-time detector](../../../Rule30/HiddenFollowSeekAlarm.lean) are
proved in Lean. The last file includes `intersection`, `random_access`,
`first` and `readout`.

With `orbit_fast` built, the following command scans every tick through a
bound depending only on field length.

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_seek 1011 0111 --follow 5
```

The first string is stored data. Ones in the second request clears.
Here positions 2 and 3 launch, so the AVX512 replay finds the first match
at 213,046 and then five high register samples. The tests also scan all
sixteen two-slot combinations.
