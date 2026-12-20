# A generated eight-rule bit controls a recurring queue

The [Reel decoder](spindle_reel.md) and the
[two-slot queue](spindle_watch_fifo.md) now share a physical handoff.
Choose an accepted lane and a high-phase program bit equal to one.
At that position the outgoing Z byte contains a literal bit b. The
rest of the serialization and the following write epoch use it.
Eleven more ticks deliver a two-slot tape `0b`. On this same row,
`01` runs forever and `00` empties after two reads.

This tests one command. It gives no unbounded reload of the eight-rule
machine and no stationary detector.

## See a real handoff

```sh
python -m research.track.spool.spindle_watch_fifo_tap 00100 101
python -m research.track.spool.spindle_watch_fifo_tap 00100 101 --edit
python -m research.track.spool.spindle_watch_fifo_tap 00000 101
python -m research.track.spool.spindle_watch_fifo_tap 00100 101 --pos 2 --delay 4
python -m unittest tests.python.track.test_track_spool_spindle_watch_fifo_tap
```

The short examples use payload `101` in the eight-rule family. The
selected input is lane 2, the first accepted lane. It appears only
once. Toggling that input changes only the two adjacent initial cells
−2 and −1. The intervention takes a different route. It starts with
the original row, lets Rule 30 generate the high-phase Z byte, then
flips just one site before resuming ordinary evolution.

| Event | Tick | Site | Original | Edited | Other input |
| --- | ---: | ---: | --- | --- | --- |
| Generated mark before edit | 55 | −37 | 1 | 1 | 0 |
| Generated mark after edit | 55 | −37 | 1 | 0 | 0 |
| Queue entry | 217 | −148 | 01 | 00 | 00 |
| First read completed | 251 | −169 | 1 | 0 | 0 |
| Second read completed | 285 | −190 | 01 | ε | ε |

The queue sites are the starts of its raw 15-cell packets. The bit
at offset 13 becomes the next head at offset 9. The script samples
all earlier tape records, the mark and the queue from one orbit.
Use `--ordinal` to choose a compressed position, `--pos` to select a
different one in the payload, or `--delay` to insert 14-tick transports
before each queue read.

## Which bit controls the loop?

Write r for the number of low thinning rounds. Compressed position j
comes from input lane (2j + 1)·2ʳ. The board moves that lane to the
west so that the queue has room to continue indefinitely. Its old
slot gets a constant zero. The readout accounts for that one address
change and continues to assemble literal records in the original
order. The other lanes occupy their original positions. No queue
action requires the external readout to run.

There are two useful program interpretations.

* In a [Herald frame](../../../Rule30/TrackSpoolHerald.lean), position
  zero is low exactly when the current controller command halts.
  The queue becomes empty on that installation.
* In an ordinary live frame, any specified next leading letter has an
  address in the compressed word. Its bit is high precisely when that
  letter comes next. A matching letter keeps the queue active.

For the unchanged fixed eight-rule source, the next-letter test at
position **162321** recognizes the final letter. On a separately
supplied board for each controller command, at most one board still
has a nonempty queue after two reads. Such a board exists exactly
when the compiled input program halts. The positive case certifies
a real selected source site and a live frame. The full command and
the next write can be decoded on the same board as that signal.

The quantifier over these installations matters. They are indexed
by external iteration of the command substitution. A single starting
board has no demonstrated mechanism for generating that entire
sequence. The queue uses a moving, scheduled observation, and the
fixed source's payload is far too large for these small replays.
The specialization is a Lean theorem.

## Proof map

- [11-tick adapter](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTap.lean)
  and [infinite western stock](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapStock.lean)
- [Serialization and intervention](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapLane.lean),
  [single-copy board](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapBoard.lean)
  and [earlier projection](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapProjection.lean)
- [Causal handoff at any payload one](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapCause.lean)
  and [controller semantics](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapSource.lean)
- [Fixed eight-rule specialization](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapFixed.lean)
  and [positive-case validity](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactTapPresent.lean)
