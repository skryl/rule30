# Two clock losses, six samples at a time

[Short.script](../../../Rule30/TrackChimeShortResult.lean) reads every command
of the fixed eight-phase interpreter by comparing the first loss of
rhythm in two vertical traces on one Rule 30 orbit. The local test
needs just six consecutive bits at one site. A stationary alarm for
halting remains open. The two sites and start dates still change with
the command, and the waiting-time comparison is external.

## One unchanged row

At site i below zero put [Flare](../../compass_queue/flare/README.md) bit 18+i.
Put the eight bits `00001101` at sites 0 through 7. Starting at site 8
put the [literal padded source](../../track/uniform/README.md), including the
actual input and the fixed header. The right exterior is zero.

The guard protects the original western clock forever. In particular
the original site −1 repeats `10111100101`. The computation produces
translated copies of this clock. The command front can disrupt the
copies. It never disrupts site −1 itself.

## Local clock test

There are eleven possible rotations of the clock. Their first five
bits are all different, so the sixth is determined. At each probe
take six successive samples, pack the earliest as the least significant
bit and call the result w. The clock has lost its rhythm exactly when

```python
(0x2850228044088000 >> w) & 1 == 0
```

No clock phase, tap or initial polarity enters this test.

## Which probe wins

The algorithm uses the [paired visits](../pulse_pair/README.md)
with an eleven-tick clock and a time multiplier of 4,096. Command i
has half-period Q = p × 2^(3i+13), where p is the padded source
period. The observer uses its two Walker counters to obtain the
scheduled epoch T.

* Starting at T, listen at site T − 1.
* Starting at T + 35Q, listen at site T + 35Q − 1.
* On each column measure the **relative** time of the first forbidden
  six-bit word. Test at most 2Q windows.
* The command bit is high iff the first waiting time is shorter.
  A tie is impossible.

Both probes start with identical, undisturbed clock prefixes. At a
common unknown age L one is still correct and the other misses its
predicted bit. A front bound gives `5 + 3i ≤ L ≤ Q + 6`. The observer
never searches for the leading ray. It measures the first change in
the same way for every program and input.

The verdict is available before T + 70Q, which precedes the next
command. The external reader records a high at that date if the
first clock won. Consecutive high phases 26, 23, 26 occur iff the
simulated two-counter machine halts. Neither the timing counters nor
the comparison of the two waits has been implemented as a fixed
physical detector.

## Exact native replay

```sh
make orbit_fast
python -m research track_chime_short
python -m unittest discover -s tests -p test_track_chime_short.py
```

For tractable dates the replay uses the smaller [Quiet](../../double_relay_bobbin_track/quiet/README.md)
binary schedule and a compact period-128 header. It runs the actual
eight appendants for payload `1`, with the same Flare plate, time
separation 35Q, relative columns and six-bit test. It checks eleven
successive measured heads against the source *after* the physical
run. Each pair used fewer than 128 samples per column. The fixed
universal table and its far larger source period are covered by Lean.

| Initial record | Measured bits | Command 10 starts | First losses | After diagnostic |
| --- | --- | --- | --- | --- |
| X0 | 10000000001 | 11,272,192 and 20,447,232 | 32 and 34 | 35 and 32 |
| X1 | 01000000000 | 11,534,336 and 20,709,376 | 32 and 28 | 28 and 31 |

The initial tapes contain eight bits. Command 10 reads data appended
during execution. The diagnostic reruns from a single flipped cell at
the earlier physical emission. This reverses both clock readings at
the first possible change and preserves all their earlier samples.
It is kept separate from the ordinary unedited run.

## Proof map

* [Board](../../../Rule30/TrackChimeShortBoard.lean) and
  [Clock](../../../Rule30/TrackChimeShortClock.lean) construct the shield and
  prove the moving-clock bounds.
* [Sense](../../../Rule30/TrackChimeShortSense.lean) certifies all six-bit
  phases, undisturbed prefixes and the first loss.
* [Tap](../../../Rule30/TrackChimeShortTap.lean) proves the physical comparison.
* [Result](../../../Rule30/TrackChimeShortResult.lean) defines the online
  algorithm and proves the fixed interpreter theorem.
* [Cause](../../../Rule30/TrackChimeShortCause.lean) verifies the intervention.
