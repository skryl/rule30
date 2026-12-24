# A moving pair finds its own reading positions

Start at site zero on the [Beacon installation](../beacon/README.md).
The first 1 starts the reader. From then on, a pair of adjacent cells
can follow a run without a table of tap positions, a reference orbit
or an initial copy of the word. A scheduled 0 on **one** selected
side of the pair signals exhaustion. A 1 leads to a later data read.

[Result](../../../Rule30/QueueDialPinRoveResult.lean) proves a unique
scheduled signal exactly when the source terminates, including the
empty initial word. This covers the fixed compilation from two-counter
machines. See [Pin](README.md) for the external universality theorem.

**The two timing scales and the choice of when to start each scan
remain external.** Only the sensor pair moves. The Rule 30 cells
are never edited. This leaves a gap to an autonomous halt detector.

## Procedure

At the first high at site zero, record the elapsed time D. Start with
front scale H = 1 and rear scale R = max(1, 2D). Wait one tick at
site zero and move east for seven ticks. The right side is now at
site 7. At the beginning of each command start a timer.

1. Check the right cell, then the left. If both are zero, move one
   site west on the next tick and try again. At the first one, keep
   that side and start moving east one site per tick.
2. At elapsed time 8H, a zero on the selected side means halt.
   Otherwise continue east. At 12H the same side gives the head bit.
3. Continue east for another 40H ticks for zero, or 38H ticks for
   one. On a one, for each bit b in the current appendant take
   (4+2b)R more ticks east and multiply R by eight.
4. Multiply H by eight, rotate the appendant table and begin the next
   scan right here. No return to a starting site is needed.

[Travel](../../../Rule30/QueueDialPinRoveTravel.lean) puts all these
reads on one continuous pair. Consecutive command segments meet at
their shared endpoint. Every turn occurs before the 8H test and
every data read precedes the next launch.

## Why it works

At command n the single-cell reference age is H(B(v)+8), where
H = 8ⁿ and v is the current word. This age and the rank below are
proof witnesses. The observer does not consult them.
[Echo](../../../Rule30/QueueDialPinRoveEcho.lean) locates the first
one behind the eastern edge. Its moving bit flips when the age
advances by an odd multiple of the largest power of two dividing
that age. This gives the following readings.

| Current word | Power of two | At start | After 8H | After 12H |
| --- | ---: | ---: | ---: | ---: |
| Empty | 8H | 1 | 0 | Skipped |
| Starts in zero | 4H | 1 | 1 | 0 |
| Starts in one | 2H | 1 | 1 | 1 |

The westward [scan](../../../Rule30/QueueDialPinRoveScan.lean)
works because both search cells are outside the cone of the isolated
one at the beginning of that scan. The first discrepancy from this
reference persists on its moving line and appears as a raw one.
The [readout](../../../Rule30/QueueDialPinRoveRead.lean) reuses this
line for the later samples. The [path](../../../Rule30/QueueDialPinRovePath.lean)
carries the pair to the next command. The next target is strictly
farther behind the eastern edge.

## Check the trajectory

With input `1` and appendants `01`, empty, empty, site zero triggers
at tick 4. The [forward replay](queue_dial_pin_rove.py) gives

| Command | Scan starts | Turn | Side | Stop test (tick, site) | Bit | Head |
| --- | ---: | ---: | --- | --- | ---: | --- |
| 0 | 12 | 13 | Right | (20, 13) | 1 | 1 |
| 1 | 478 | 481 | Right | (542, 529) | 1 | 0 |
| 2 | 894 | 897 | Left | (1406, 1386) | 1 | 1 |
| 3 | 4094 | 4103 | Left | (8190, 8152) | 0 | Empty |

```sh
lake build Rule30.QueueDialPinRoveResult Rule30.QueueDialPinRoveTravel
make orbit_fast
python3 -m research.queue_dial.pin.queue_dial_pin_rove
python3 -m unittest tests.python.queue_dial.test_queue_dial_pin_rove
```

The native check replays every sensor reading from the original
installation. The interpreter runs separately after observation.
