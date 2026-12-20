# Growing eight-rule tapes on Rule 30

**[One selected letter predicts the halt](forecast.md)** in the
original universal eight-rule table. On a prepared Rule 30 board,
one stream of packets supplies the rewrite display and the stationary
alarm. A second formulation uses [two positive pops](herald.md) in a
prefixed encoding. The external transfer from a display into a new
installation remains the crucial gap.

The [four-state scan](quad.md) extends [Switch](switch.md) by a
second turn after substitution. For a nonempty input whose length
has h factors of two, one Rule 30 orbit displays full configurations
through pass 2h + 9. The schedule covers one complete controller
operation and two further turns. Two selected generated marks can
independently change the following phase in diagnostic copies.

**[Halting is decidable](settle.md) for all Weave inputs to the
repeated-pair payloads**, including `01` and `0101`. The
[extra cold letter](edge.md) can embed an arbitrary suffix in these
machines. This still leaves the larger universal payload to implement.

The [stationary alarm](bell.md) reports exhaustion at one fixed
site on a restricted input language. On the same period-five row
the [interacting turns](second.md) give all tape bits and phases
through pass 2d + 11 for positive depth and up to four cold letters.
The alarm alone covers up to 4^d cold letters and checks two ticks. The separate tape observer has a
schedule and uses physical selectors.

The [configurable-depth result](depth.md) handles any finite useful
word through 2d + 3 passes on one run at each chosen depth d. A
single generated-site edit changes every later projected tape exactly
as if one useful input bit had been different. The clock and spacing
grow extremely quickly. The first [carry across lanes](bell.md#companion-experiment-with-a-separator) also works for arbitrary input.

The [parallel lanes](lanes.md) take every binary input word through
three complete eight-rule passes. A duplicated coding gives four
passes. An optional physical delimiter makes the input width
recoverable from the current row.

The [period-five experiment](window.md) uses a common short clock for
three programs. It includes a stopping branch whose second generated
tape is read back and a stationary alarm on the same run.

## A single Rule 30 spike

Start with one high at site zero and blanks on both sides. At a
sequence of increasing dates the same run displays every generation
of one growing eight-rule program. The lengths begin
**16, 48, 32, 96, 64, 192**. Each bit has its own raw cell on the
reported row. A single diagnostic edit can suppress a whole bank
of later highs. A separate edit at the next generation can set
arbitrarily many independent values that remain readable forever.

**The limits are essential.** The source repeats one pair, the
observer specifies a growing length and the dates are enormous.
There is no program input, and no alarm in this experiment.
We prove a cancellation law that prevents interpreting all the
single-step causal tests as a working queue.

## Program and exact observation

Use the [eight-rule compiler](../../../Rule30/DoubleRelayBobbinTrackShape.lean)
with payload `0101`, starting at cursor 4 with letters `01`.
Write X0 = `10000000`, X1 = `01000000`, Y0 = `00100000`,
Y1 = `00010000`, Z = `0000`. At round k let N = 2^k.

| Row | Ordered records, repeated N times | Tick |
| --- | --- | --- |
| X | X0 X1 | 2^(216N) − 7 |
| Y | Y0 Z Y0 Y1 Y0 Y1 Z | 2^(432N) − 8 |
| Next X | X0 X1 X0 X1 | 2^(432N) − 7 |

The first X letter writes 12 bits, the second 36. On the Y pass
the first record produces nothing. The next four Y letters each
write one X letter. The cursor returns to 4, and the number of pairs
doubles. The [source proof](../../../Rule30/TrackSpoolSource.lean)
works directly with the compiler's pass and epoch functions.

Ray i means site t−i at tick t. It moves one site east each tick.
On the first 216N rays the X sample is `111000` repeated. The Y
sample is `100000` repeated. To see why, apply one forward tick to
the second sequence to get the first. Eight forward ticks on the
second give the original lone high. Every prefix of d rays returns
after 2^d ordinary ticks, regardless of the rest of the row. The
[clock proof](../../../Rule30/TrackSpoolClock.lean) combines these facts.
The schedule is independent of any observed data.

The [ordered layout](../../../Rule30/TrackSpoolTape.lean) reads 16
positions from each successive 54-ray slot starting at ray 54N
on X. On Y the slots are 108 rays wide, starting at ray 108N.
Read 48 positions per slot. All positions increase strictly, including
the padding zeros. Ray zero supplies the high selecting cursor 4.
Theorems `configuration`, `transition` and `sizes` compare the
complete observations to the source. The observer knows how many
slots to read. There is no physical end-of-tape flag on this layout.

## What a one-cell edit does

For X to Y, the actual waiting interval performs one
[inverse scan](../../general/ring_scan/README.md) on the old prefix,
including after any edit. Ordinary six-ray blocks enter this scan
in its cold state. Clearing their first high puts the next block in
the hot state and every subsequent block stays in that mode. Thus
**erasing any displayed X high removes every displayed Y high** in
the ordered layout. Other bits can also change.
[Single-site proof](../../../Rule30/TrackSpoolCut.lean)

For Y to next X, a high generates three adjacent highs in one tick.
In a [second layout](../../../Rule30/TrackSpoolBranch.lean), each
contributing Y high occupies the exact ray of its corresponding
next X high. A parent pair with source index i occupies the slot
obtained by reversing the low k bits of i. Its children at 2i and
2i+1 occupy that same slot and that slot + N. The observer performs
this fixed permutation. Each slot has 60 rays, with X1 at offset 6
and X0 at offset 24. Both layouts describe the same unedited runs.

Changing the 4N contributing highs at Y independently sets the 4N
high positions of the next X row. A zero removes a record's high
and can leave an invalid source record. Every choice persists at
all later X and Y readings on its ray, always inherited by the
even-indexed child. There is no fixed upper bound on the number
of independent choices attainable this way. The changes are external
interventions. The normal trajectory has no writes from outside.

**Why the two effects do not compose.** Between successive X dates
the entire old prefix returns exactly, for every initial value of
that prefix. Thus clearing an X1 removes all four contributing Y
highs of that pair but changes only the X1 on the same ray one
tick later. Matching the four observed Y zeros with four isolated
edits at Y would instead remove all four next X highs. Neighboring
cells outside the proposed representation still matter.
[Retention and cancellation](../../../Rule30/TrackSpoolHold.lean)

## Replay

```sh
lake build Rule30.TrackSpoolBranch
python3 -m research.track.spool.track_spool 2 --cut-x 1 --cut-y 10110010
python3 -m unittest tests.python.track.test_track_spool
```

The [replay](track_spool.py) jumps to the exact prefixes by inverse
scans. A separate interpreter executes ordinary cyclic tag pops and
compares each full tape and cursor. In the second round removing
ray 66 gives Y highs `0000` followed by X highs `1011`.
The [tests](../../../tests/python/track/test_track_spool.py) also
check all 256 choices of the eight Y highs on that round and
compare shorter prefixes with direct forward ticks.
