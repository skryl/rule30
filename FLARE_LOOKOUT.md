# Lookout · a fixed receiver with three return states

Set every site i below 107 to Flare's `bit(38+i)`. At sites 107
through 110 put the four bits of **6, 10 or 14**, low bit first.
Every cell farther east is free. Evolve ordinary Rule 30.

After eleven ticks either site 107 is high or the row again satisfies
the whole starting condition. This includes **the entire western
half-row**. The new four bits may differ. No reset command is needed.

The first high on site 107 at a positive multiple of eleven starts
a westbound signal. Exactly **204 ticks later**, a stationary detector
at site 2 finishes its first vertical `00`. One tick after that the
first spatial `0011` appears at sites −2 through 1. Conversely, every
orbit from this family with a detector hit has such a high.
The detector never needs the phase of the eleven-tick cycle.

## What selects a release

At the start of every waiting round, take the three ordinary cells
u, v, w at 111, 112 and 113. The four-bit state selects the test.

| State | Site 107 eleven ticks later |
| --- | --- |
| 6 | u |
| 10 | 0 |
| 14 | NAND(u, v OR w) |

[Control](Rule30/FlareLookoutControl.lean) proves this table on
the full row. The system itself computes the result. The 24
starting cases propagate through [eleven-site bands](Rule30/FlareLookoutRoute.lean).
At each tick both extensions of every allowed word are checked.
The test suite reconstructs the masks independently.

Every first report admits a [single-cell veto](Rule30/FlareLookoutSwitch.lean)
on a diagnostic copy at the beginning of the successful round.
For state 6, invert site 111. For state 14, invert site 109, which
selects state 10. The edit restores the receiver eleven ticks later.
It suppresses the original report and any report less than eleven
ticks after it. It need not suppress a later test.

For the final example below, inverting site 111 at tick 1,848
moves the first double zero from 2,063 to 2,129 in a native
replay. The original and edited runs both end in reports.

## Evidence

The [nine-site calculation](Rule30/FlareLookoutBand.lean) permits
either eastern boundary bit on each tick. The allowed words after
one round [split](Rule30/FlareLookoutSplit.lean) into the same three
return states or the already verified Flare wave at flight phase 21.
[Lookout.allTicks](Rule30/FlareLookoutLoop.lean) proves the equivalence
on the unbounded orbit. It includes initialization and intermediate
ticks. A signal-free run would stay quiet forever.

For these finite replays, write all bits of the given integer starting
at 107 and use zeros to the east. A miss is a full eleven-tick round
that returns to a waiting state.

| Integer | Misses | First release | First 00 ends | First 0011 |
| --- | ---: | ---: | ---: | ---: |
| 14 | 0 | 11 | 215 | 216 |
| 6 | 20 | 231 | 435 | 436 |
| 0x6491f1526 | 168 | 1,859 | 2,063 | 2,064 |

The first two rows differ at only one initial cell, site 110.
The third example has the same four initial cells as the second.
These are finite observations of autonomous runs. There is no proof
here of an infinite waiting example or of unbounded delays under
one choice of periodic exteriors. The open task is to make a live
cyclic tag program control the successive tests and prove that no
ordinary command releases the wave.

```sh
lake build Rule30.FlareLookoutLoop
make orbit_fast
python3 flare_lookout.py 0x6491f1526
python3 -m unittest discover -s tests -p 'test_flare_lookout.py'
```
