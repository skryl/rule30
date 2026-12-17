# A continuous Queue halt test

One of the four clock walkers now supplies the entire timing
input to the alarm. Call it the witness. After setup, test on
**every physical tick** whether

* the witness occupies the fixed origin, and
* the two adjacent front cells differ from 01.

The test has no stored state, no arming signal and no side
selector. At a positive test the front pair is on the write
marker. [The Lean proof](../../../Rule30/ForwardWitness.lean) gives
equivalence with halting for every cyclic tag program and
finite input on the original Queue encoding.

This removes the rear clock connection to the
[one-reading alarm](../knock/README.md). The apparatus still has
two moving pairs and four origin walkers. Two clock walkers
now also use a physical meeting to steer the computation. The
fixed origin and moving front can be far apart. The external
walker positions remain unbounded, so an intrinsic Rule 30
halt signal is open.

## How the witness moves

Keep the rear clock and marker of [the meeting construction](../rhythm/README.md).
The front clock uses a pilot and the witness. At a read with n
bits consumed, let P be the strobe period, U = 8ⁿ and W = 8UP.
Displacements and speeds are in units of 1/512 site. Round the
pilot down and the witness up to get physical sites.

The two front walkers [transfer the width](../../../Rule30/ForwardWitnessLong.lean)
on a long leg lasting W ticks. The first row also describes their
placement after setup.

| Start (pilot, witness) | Velocities | Stop on | End |
|---|---|---|---|
| (0, W) | +8, +7 | First meeting | (8W, 8W) |
| (W, W) | −1, +7 | Pilot zero | (0, 8W) |
| (W, 0) | −1, +8 | Pilot zero | (0, 8W) |

The pilot's zero includes its finite remainder. In the first row
the pilot stays strictly behind the witness until the last tick.
Then both are at displacement 8W, an exact multiple of 512.
Rounding in opposite directions gives a physical first meeting.

On a one, the new width is ready. The pilot performs any required
[write trips](../../../Rule30/ForwardWitnessWrite.lean) from its current
position, with the witness stationary. When starting at the
witness the return test uses a meeting and the pilot's finite
remainder. On other reads, the witness returns to zero at speed
32 and the pilot either stays at 8W or moves there at speed 32.
This [short leg](../../../Rule30/ForwardWitnessShort.lean) takes 2UP ticks.

If the next contact search moves west after a short leg, the
witness steps one unit away from zero on the first search tick.
It then holds there, moving at +7 on the first long tick before
continuing at +8. Thus the physical origin is occupied for exactly
one tick at each short endpoint.

## Which endpoints signal

A true zero selects rank 3n+1. The next contact is at least three
ranks deeper. At the short endpoint the old pair is [necessarily
01](../../../Rule30/ForwardWitnessWord.lean).

When the tape is empty the next read starts like a zero. Write
Q for the current rear time unit. At age 140Q the old pair can
already be on the marker. It then differs from 01 and the alarm
fires immediately. Otherwise it reads 01, the search moves west,
and the new pair reaches the marker. At age 220Q a short endpoint
occurs on that pair. The rank is unchanged and this reading
[always signals](../../../Rule30/ForwardWitnessMeeting.lean).

The numerical ages and ranks appear only in the proof and replay
audit. The [continuous check](../../../Rule30/ForwardWitnessEvent.lean)
also covers the search, long legs and all output digits.

## Independent replay

~~~sh
lake build Rule30.ForwardWitness
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_witness.py
python3 -m research forward_witness --single --verify
python3 -m research forward_witness --rules 1,0 --word 1 --events 5 --verify
python3 -m research forward_witness --rules 01 --word 1 --events 1 --verify
~~~

On rule 0 with input 1, [the one-tick replay](forward_witness.py)
saw 01 at tick 532,044 and 11 at tick 573,009. The first positive
test stops the pilot. The optional `--echo` audit continues through
the old endpoint at tick 900,689.

On rules 1,0 with input 1 the witness visited zero three times.

| Tick | Front pair | Alarm |
|---:|---|---|
| 17,037,584 | 01 | Off |
| 18,348,307 | 01 | Off |
| 28,834,068 | 11 | On |

A direct AVX-512 replay checked all 74 sampled pairs. On the
two-digit production 01 the witness stayed away from zero through
tick 33,772,041.
