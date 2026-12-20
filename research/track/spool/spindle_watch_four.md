# Two signals that take turns controlling each other

A [Watch](spindle_watch.md) command ends with a resident bit and an
incoming gate result. Both survive their collision. On the same row
of Rule 30, they can initialize either a two-bit program or an
autonomous loop. The loop exposes two signals at fixed offsets inside
a moving packet. Each signal controls whether the other changes.

The program can run indefinitely on ultimately periodic tails. Its
live state has four values. A universal simulation would still need
access to unbounded memory, including a way to reuse the rewritten
queue in the eight-rule construction, and a physical halt signal.

## Try it

```sh
python -m research.track.spool.spindle_watch_four 0 1 --cycles 4
python -m research.track.spool.spindle_watch_four 0 1 --cycles 4 --edit 0
python -m research.track.spool.spindle_watch_four 0 1 --cycles 4 --edit 3
python -m research.track.spool.spindle_watch_four 0 1 --ops 0132 3021 0123 --out 7
python -m unittest tests.python.track.test_track_spool_spindle_watch_four
```

The two input arguments select the resident and drive. The ordinary
Rule 30 runner uses AVX-512 when available. It starts from one initial
row and samples raw cells. Only the explicit diagnostic runs change an
intermediate cell.

## Follow the unedited loop

Write X and C for two **single sites** at offsets 11 and 8 from the
western end of the aperture. The controller alternates two plates.

| Plate | Time | Frame shift | Effect on the sites |
| --- | ---: | ---: | --- |
| U | 14 | −23 | Keep X. If X is high, toggle C. |
| V | 11 | −20 | Keep C. If C is high, toggle X. |

For the default Hold commands with resident 0 and drive 1, the
12-cell aperture begins at tick 1650. The first six half-turns give

| Tick | X | C | Next operation |
| ---: | ---: | ---: | --- |
| 1650 | 0 | 1 | U holds C |
| 1664 | 0 | 1 | V toggles X |
| 1675 | 1 | 1 | U toggles C |
| 1689 | 1 | 0 | V holds X |
| 1700 | 1 | 0 | U toggles C |
| 1714 | 1 | 1 | V toggles X |
| 1725 | 0 | 1 | U holds C |

At complete U,V boundaries the live states cycle through 01, 11 and
10. Input 00 stays at 00. The program always alternates U and V.
The choice between a change and a hold comes from the other signal.

In the CLI the western Watch contact is at frame coordinate zero.
The frame coordinate of a cell is its ordinary site minus the tick.
After `i` half-turns, sample at

```text
tick       = T + 12 + 25 floor(i/2) + 14 (i mod 2)
frame base = −18 − 43 floor(i/2) − 23 (i mod 2)
site X     = frame base + tick + 11
site C     = frame base + tick + 8
```

Here T is [the Watch emission time](spindle_watch.md#timing-and-coordinates).
Each pair of half-turns moves the aperture 18 ordinary sites west.

## Change one generated cell

Two ticks before the end of a plate, the site at offset 12 from the
**next** frame base is a one-cell probe. On U its value is X XOR C.
On V its value is C. When the target before U is high, flipping this
site produces exactly the next aperture for the opposite X with C
unchanged at input. For V the corresponding condition is that X is
high, and the intervention supplies the opposite C. These conditions
are sufficient for the proof. The simulator allows other edits for
experiments.

For the example, `--edit 0` changes the U probe at tick 1662, giving
10 at tick 1664 in place of 01. The option `--edit 3` changes a V
probe at tick 1698, giving 01 at tick 1700 in place of 10. Both
cases change the full subsequent sequence on the original controller.
The proof checks the sixteen sites needed by the next two ticks,
including every allowed eastern continuation. The western program
is outside the cone of the intervention.

## A compiler for all 256 updates

At contact let a be the last waiting bit and b the generated incoming
bit. The low eight cells contain the literal X byte for a XOR b.
The next four separately encode b. An 18-site plate over twelve
ticks gives a standard aperture with the following forms. Hexadecimal
words place the western cell in bit zero.

| q | a | b | Aperture | X | C |
| ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 0 | 0 | `0x600` | 0 | 0 |
| 1 | 0 | 1 | `0x300` | 0 | 1 |
| 2 | 1 | 0 | `0xb00` | 1 | 1 |
| 3 | 1 | 1 | `0xc00` | 1 | 0 |

The four exposed sites at offsets 8 through 11 give XOR, NAND,
XNOR and a, in that order. The first eight blank cells also let the
next operation run with a stock independent of the current value.

For `--ops`, each four-digit table gives the next q on inputs 0,
1, 2 and 3 in that order. For example, `0132` toggles the low bit
when the high bit is set. A search over eleven primitives gives a
three-plate implementation of every table, always 69 frame sites
and 42 ticks. The `--out` mask then selects one of sixteen Boolean
functions by bit q and emits a literal X byte after 15 more ticks.
The emitted byte meets the input condition of another X consumer.

## How the infinite controller fits into one initial row

Program plates are prepared in advance. Each has a finite register
representing a sliding window of its inverse Rule 30 calculation.
One step of the stock generator passes a bit from each register
to its eastern neighbor. Repeated instructions share the same
register sequence, so an eventually repeating program needs only
finitely many registers. Repetition of a whole generator state
then forces eventual repetition of the initial western stock.

The Python function `ring` computes the needed prefix of that stock
for the requested number of visits. Extending the replay keeps every
previously installed site. This is a construction of the initial
row. After tick zero there is no generator or observer feeding data
into the run. The western preimage can depend on the initial resident
and the chosen program. The drive bit and the Forward gate values
can be changed independently at fixed depth.

## Lean results

Files share the prefix `Rule30/TrackSpoolSpindleWatch`.

| Modules | Result |
| --- | --- |
| [Pair](../../../Rule30/TrackSpoolSpindleWatchPair.lean), [Four](../../../Rule30/TrackSpoolSpindleWatchFour.lean) | The actual Watch contact, adapter and raw aperture |
| [FourChip](../../../Rule30/TrackSpoolSpindleWatchFourChip.lean), [FourCompiler](../../../Rule30/TrackSpoolSpindleWatchFourCompiler.lean), [FourExit](../../../Rule30/TrackSpoolSpindleWatchFourExit.lean), [FourRun](../../../Rule30/TrackSpoolSpindleWatchFourRun.lean) | All 256 maps, all 16 outlets and continuity of later stock |
| [Ring](../../../Rule30/TrackSpoolSpindleWatchRing.lean), [RingPeriod](../../../Rule30/TrackSpoolSpindleWatchRingPeriod.lean), [RingInverse](../../../Rule30/TrackSpoolSpindleWatchRingInverse.lean) | Infinite preparation and ultimately periodic background |
| [FourLoop](../../../Rule30/TrackSpoolSpindleWatchFourLoop.lean), [FourForever](../../../Rule30/TrackSpoolSpindleWatchFourForever.lean) | Arbitrarily many two-bit commands, initialized by a real sweep |
| [FourLatch](../../../Rule30/TrackSpoolSpindleWatchFourLatch.lean), [Edit](../../../Rule30/TrackSpoolSpindleWatchFourLatchEdit.lean), [Run](../../../Rule30/TrackSpoolSpindleWatchFourLatchRun.lean), [Start](../../../Rule30/TrackSpoolSpindleWatchFourLatchStart.lean) | Both control directions, a one-cell alternative and its full future on an ultimately periodic row |

## A third signal

The [fixed-background extension](spindle_watch_rail.md) adds a
single-site control, a generated extra cell that decides a later
branch, and perpetual answer transport on a common period-334
western carrier.
