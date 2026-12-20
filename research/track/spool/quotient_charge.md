# Writing the selected appendant back into the delay

A [weighted pulse and divider](quotient_pace.md) expose a mixed queue's
head in a raw cell. This extension uses that cell to change the stored
value. In a two-command cyclic tag system, the pulse now encodes the
queue after one more complete command. The next actual head and its
append control also appear in the same run.

The result is one conditional write for an arbitrary finite tail.
The input and output layouts differ. Iterating this step without
reloading the input remains open.

## The source and the reserved slot

The source cycles through the two appendants `1` and `0`. A 1 at
the head requests the current appendant. A 0 skips it. In either
case the old head is erased. The initial source word consists of
pairs `b, NOT b`. Each pair needs one independent physical data slot.
After consuming the original pairs the source has returned to the
first command and generated an arbitrary word.

Write this word as a head `b` followed by a tail `w` of public length
`n`. Let `q` be the little-endian value of `w`. A length and a value
together preserve all trailing zeros. The input bank uses weights
1, 32, 64, 128 and so on. A slot's data plate is the complement of
its input bit. There is no second copy of the initial word and no
second weight on the first head.

| Stage | Time | Information present |
| --- | --- | --- |
| First arrival | 68 A + 34 (32 q + b) | Full weighted value |
| Divider contact T | 146 + 68 (A + 16 q) | Raw b and the entire tail in the timing |
| New departure R | 549 + 68 (A + 16 q + b) | Stored tail and optional append |
| One tick later | R + 1 | Next head when the original tail is nonempty |
| Two ticks later | R + 2 | Complementary control for the second appendant |

Here `A` comes only from the bank dimensions. At the middle stage
the time is identical for the two possible heads if the tail is fixed.
The next stage writes the selected appendant into the low slot
of a new 68-tick count. Its **logical** position is after all tail
symbols, regardless of where it sits in the number. In this layout
the least significant bit of the **tail** remains the next head.

For clarity, the mathematical reader computes
`N = (R − 549) / 68 − A`. It takes `n` bits from `floor(N / 16)` in
little-endian order, then adds a final `1` if `N` is odd. The moving
signal itself supplies the next head at a raw site without this
computation. The numerical reader is still needed to display the
entire resulting queue.

## What to watch

Put the first arrival seam at 0. Sites below are ordinary physical
sites at their stated ticks. All exterior cells may start at 0.

| Tick | Site | Meaning |
| --- | --- | --- |
| T | T − 156 | Generated head |
| R − 1 | R − 713 | Presence of the new singleton appendant |
| R | R − 712 through R − 705 | Common packet `01111100`, west first |
| R + 1 | R − 712 | Next head when n is positive |
| R + 2 | R − 711 | Low means append `0` on the next command |

The 548-site plate is phase-aligned at initialization using only
the known baseline. It cycles every 1088 ticks. The cell immediately
to its west has twice that period. Rule 30 carries the charge through
403 ticks for a 0 or 471 ticks for a 1. The first departure from the
plate's regular boundary is exactly R in both cases. It occurs on a
moving ray. This is a data event, **not** a stationary halting alarm.

The test below generates `110` from the paired source `10 10 01`.
At tick 710134 the generated head is high. In the unedited run the
common packet arrives at tick 710605. The stored queue is then
`101`, consisting of the tail `10` and the newly appended `1`.
Clearing only the high head at that tick produces the same common
packet at tick 710537. The tail `10` remains intact and the new
append slot is empty. The next head is 1 in both cases.

```sh
make orbit_fast
python -m research.track.spool.quotient_charge 110 --run
python -m research.track.spool.quotient_charge 110 --run --clear
python -m unittest tests.python.track.test_track_spool_quotient_charge
```

The default run makes no edits. The optional intervention checks
causality. The accelerated replay checks every tick of the plate's
active interval up to the first departure. The Lean proof also covers
its entire prior idle interval and arbitrary input length.

## Proof map and limits

All modules below have the prefix `TrackSpoolQuotientDelayPaceCharge`.

| Suffix | Main result |
| --- | --- |
| `WideCheck`, `Wide` | The arriving high has 55 certified sites. After division there are 27 or 65 certified sites. |
| `Check`, `Cold` | Finite flight certificates and the idle clocks, including the western cell's doubled period |
| `Route`, `Read` | The same eight-bit packet on both paths, a one-cell suppression and the live next bit |
| `Board`, `Trace` | End-to-end departure from the weighted input and the raw occupancy mark |
| `Queue`, `Feedback` | Source equivalence after the append, the next decision and the single-cell intervention |

The time and width costs grow exponentially with the number of
dense symbols. The reported second decision has no second reusable
write here. The zero-length tail case does have the correct stored
queue after the first write, but the next-head site only represents
an actual next bit when the original tail is nonempty. A complete
machine would have to advance through the reserved slots, reuse
storage and drive a physical halting signal on a universal source.
