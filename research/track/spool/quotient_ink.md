# A cyclic tag sweep and two live appends

A [weighted pulse](quotient_pace.md) carries a queue. At contact two
of its heads appear in ordinary Rule 30 cells. Thirteen ticks later
two previously empty cells contain the compacted result of their
append instructions. The remaining queue can have any finite length.

The theorem concerns a fixed, restricted source. The observer knows the
suffix length, checks a moving window and samples designated cells. The
new bits are physically present. There is no proof yet that the new queue
can repeatedly drive the same instruction interface, or that a halt can
reach a fixed detector after unboundedly many sweeps.

## Which program is running?

The four commands in order append `1`, `0`, `1`, `1` when their input
is 1. Every command drops one bit and advances the phase modulo four.
For a desired mixed word `ab…`, start with `a,!a`, then put `0,0,c,!c`
for each subsequent letter `c`. Each pair selects one of the first two
commands, and each pair of zeros skips the other two. The sweep leaves
`ab…` at phase 2. The encoded input has one independent choice per letter.
The Rule 30 compiler uses one slot for each such choice.

The next two commands each request a 1 if selected. Write the surviving
suffix as `w`. At the first appearance of the byte `0x90` at moving rays
0 through 7, the two heads are at rays +8 and −5. A ray j at tick t
means physical site t + j. The byte is little-endian across increasing
sites, so its literal sequence is `00001001`.

| Heads | Slots at contact | Slots 13 ticks later | New queue |
| --- | --- | --- | --- |
| 00 | 00 | 00 | w |
| 01 | 00 | 10 | w1 |
| 10 | 00 | 10 | w1 |
| 11 | 00 | 11 | w11 |

The slots at rays −10 and −6 give OR and AND. Their trailing zeros denote
unused space. A single surviving request occupies the first slot even
if it came from the second command. The phase has returned to zero.
In a diagnostic run, changing either head or both at contact changes
the writes according to this table on **all four** surrounding words.
The normal orbit has no interventions.

## Why an arbitrary suffix survives

The [parity receiver](../../general/lamp_stop/HALF.md) gets a delay
`34 × (2A + D)`. The earliest cycle count A depends only on the slot
layout. The first generated head is the low bit of D. Contact occurs
at `146 + 68 × (A + floor(D/2))`. The byte test finds this contact
without counting ticks or computing D.

In the all-length proof, use `D = 28 + a + 20b + 2P(w)`, where P places
each suffix bit at a different power of two. Extra zero-weight slots
align A. The ten cells before the receiver have period 16 in units
of 68 ticks. At the two relevant phases their words are `0x242` and
`0x262`, differing only in the second head.

The cells farther west form an odometer. A selected power of two
toggles its own sample bit. Higher powers have no effect there.
Choose each next power so far out that even the largest sum of all
lower weights cannot yet have reached the sample or its 26 eastern
neighbors. All 26 neighbors are zero at contact. This gives thirteen
ticks of protection for each suffix bit because influence crosses at
most two rays per tick. Both head edits are outside those intervals.

This is a constructive, extremely expensive bound. The default sufficient
exponents start at 293 and grow by the recurrence
`e′ = 293 + 136 × 2^(e+1)`. The proof reserves the initial level and
uses the later ones for data. There is no claim that such a layout is
practical. The [general sweep variant](../../../Rule30/TrackSpoolQuotientDelaySpreadQueue.lean)
can expose each appendant and its enable bit for **any** cyclic tag table.
That version still needs an observer to skip disabled groups and join
the rest in order.

## A much smaller replay

For the special case of one unread bit c, the replay uses five weights
`16, 1, 20, 32, 7`. The first always charges and the last never does.
The common bank has width 529,995 and A = 5,862. Its contact tick is
`399306 + 680b + 1088c`. Ray −953 gives c both at contact and thirteen
ticks later. The replay checks those two endpoints. The all-ticks
protection theorem above uses a different layout.

```sh
make orbit_fast
python -m research.track.spool.quotient_ink 111
python -m research.track.spool.quotient_ink 111 --heads 00
python -m unittest tests.python.track.test_track_spool_quotient_ink
```

The input `1000100010` produces `111`. At contact the normal run
appends `11` to the remaining `1`. Clearing both generated heads leaves
just `1`. The replay samples at the predicted contact date for speed.
The proof of the byte test excludes earlier appearances at this moving
port. The marker also appears when no halt has occurred.

## Lean results

| Claim | Source |
| --- | --- |
| Earliest byte and no preceding false match | [SpreadMark](../../../Rule30/TrackSpoolQuotientDelaySpreadMark.lean) |
| Literal enable and payload cells for every table | [SpreadQueue](../../../Rule30/TrackSpoolQuotientDelaySpreadQueue.lean) |
| Both controls determine the writes | [InkGate](../../../Rule30/TrackSpoolQuotientDelayInkGate.lean) |
| Independent choices and common geometry | [InkTape](../../../Rule30/TrackSpoolQuotientDelayInkTape.lean) |
| Protected suffix and all independent interventions | [InkWrite](../../../Rule30/TrackSpoolQuotientDelayInkWrite.lean) |
| Exact source state at the end | [InkSource](../../../Rule30/TrackSpoolQuotientDelayInkSource.lean) |
