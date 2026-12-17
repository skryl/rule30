# One Boolean reading per tick, even after a late start

Take the AND of **absolute sites 0 and 2** on every row. At each
tick the listener receives just the one-bit result. The sites stay
put. There is no phase input, queue address or external timer.

| Listener | Report when | Guarantee |
| --- | --- | --- |
| Start on the initial row | Last four AND results read `0100` | First report at the original [site-2 break](../../compass_queue/flare_heartbeat/README.md) |
| Start at any time | Last five AND results do not occur in the waiting cycle | Same first report when started at zero, then arbitrarily late reports |

Read each window oldest first. For the second test, allow exactly

```text
01101  11010  10101  01011  10111  01110
11100  11000  10001  00011  00110
```

These are the five-bit windows in the repeating word
`01101011100`, including all wraps. A fresh listener needs four
previous bits. Every three-bit word occurs in this cycle, so tests
of at most three consecutive AND results cannot give a sound
phase-free alarm. This bound is specific to this Boolean observation.
Reading [site 2 alone](../../compass_queue/flare_column/README.md) from the start
needs only two samples. Whether that column by itself also suffices
after an arbitrary restart remains open.

## What this detects

The proof applies to every [armed Flare receiver](../../compass_queue/flare/README.md).
On [Panel](../../compass_queue/flare_panel/README.md) the event is a marked
instruction. On [Pocket](../pocket/README.md), [Spark](../spark/README.md)
and [Spool](../spool/README.md) it is exhaustion on their respective
input domains. These programs and encodings retain their restrictions.

| Program | Starting tape | Start listening | First completed five-bit violation |
| --- | --- | ---: | --- |
| Panel | `10` | 0 | `10100` at 325 |
| Panel | `0101` | 99 | `01010` at 103 |
| Panel | `0011` | Any | Never |
| Pocket | `10` | 0 | `10100` at 69,592 |
| Pocket | `10` | 69,593 | `10000` at 69,597 |
| Pocket | `11` | Any | Never |

The specific late dates in the table are replays. The Lean theorem
guarantees that **every** restart eventually reports on a positive
run, without a uniform bound on how long the listener must wait.

## Why the alarm has to come back

1. The waiting word has eleven distinct four-bit windows. If the
   five-bit test stays silent, overlapping windows must therefore
   follow one rotation of this word forever.
2. Consider seven such consecutive results. Allow either exterior
   bit at both edges of the three sites 0, 1 and 2, independently
   on every update. Every possible three-cell history has the
   same three cells at the fifth tick of those seven. The proof
   intersects a forward search over four steps with a backward
   search over two. In phase order the forced values, with site
   zero the least significant bit, are
   `3 5 5 4 7 0 5 5 5 4 6`.
3. If no alarm ever comes back, sites 1 and 2 must therefore be
   periodic with period eleven starting four ticks after restart.
   The [westward wave](../echo/README.md) prevents **every**
   adjacent pair from ever settling to a period after a release.
   Hence the assumption of silence is impossible.

The first missing high changes the waiting window `10101` to
`10100`. Its suffix `0100` has never appeared. This proves the
first date independently of the argument for late restarts.

## Verification

Import [ForwardLoomChorusResult](../../../Rule30/ForwardLoomChorusResult.lean).
All theorems below are in `Rule30.ForwardLoom.Chorus`.

* [unique and quiet](../../../Rule30/ForwardLoomChorus.lean) fix the phase
  from overlaps. The test itself never computes a phase.
* [forward, reverse and fixed](../../../Rule30/ForwardLoomChorusTable.lean)
  certify the masks against all eight triples. [force and hear](../../../Rule30/ForwardLoomChorusDecode.lean)
  link these to physical samples on the actual trajectory.
* [timing and restart](../../../Rule30/ForwardLoomChorusWave.lean) handle
  every armed width. [firstFour, firstFive and everyThree](../../../Rule30/ForwardLoomChorusFirst.lean)
  compare the tests at initialization.
* The [replay](forward_loom_chorus.py) checks real Rule 30 samples
  with the packed runner and independently regenerates the masks.

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_chorus 10
python3 -m research forward_loom_chorus 0101 --start 99
python3 -m research forward_loom_chorus 10 --family pocket --start 69593 --end 69634
python3 -m research forward_loom_chorus --tables
python3 -m unittest discover -s tests -p test_forward_loom_chorus.py
lake build Rule30.ForwardLoomChorusResult
```
