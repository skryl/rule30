# A continuous Queue alarm from three origin flags and one pair

Test the following condition on **every tick, beginning at tick zero**.

> At least two of the three walkers are at the origin, and the
> adjacent front cells differ from 01.

A positive test occurs exactly in the halting runs of any cyclic
tag program on any finite input, using the original
[Queue](../../compass_queue/overview/README.md) installation. The test has no stored
state. It does not see a phase, a command number, any fractional
remainder or a read/write mode. This adapts the short comparison
of [Witness](../../forward/witness/README.md) to the one-pair
[Axle](../axle/README.md) observer.

The three unbounded positions are external. Steering uses a common
finite controller with instantaneous access to the pair and all
origin flags. The alarm itself needs simultaneous signals from
the fixed origin and the moving pair. A fixed local signal in
Rule 30 alone remains open.

## Physical motion

Let P be the header strobe period. For a signed displacement x in
units of 1/(784P) site, the physical position is **rounded up**.
The controller keeps the remainder of −x modulo 784P. All moves
change the site by at most one. Two walkers start at displacement
one unit and the third at zero. On the first tick use velocities
7, 0 and 23, then 8, 0 and 24 through tick P. Only one physical site
is zero throughout the header.

Keep the first two clocks X,Y of Axle and use Z as follows.

* A main read begins at X = W, Y = 0. If the previous main
  read was a one or this is the first read, Z = 3W. Otherwise Z = 0.
* With the duplicate present, hold Z on west ticks and add 21
  on each tick of the long comparison. With Z initially zero,
  add one on the first west step and hold on any further west
  steps. Add 24 per long tick, reducing the first to 23 if there
  was a west step. In either case Z reaches 24W exactly when
  Y reaches 8W. Exchange X and Y.
* A one now has its next duplicate ready. On a short comparison,
  move X at −32, Y at 32 and Z at −96 until X and Z reach zero
  together. Exchange X and Y.

On genuine zero reads the next target is at least three ranks
deeper. At the short endpoint the old pair must therefore be 01.
On an empty tape, the extra zero may already signal. Otherwise
the following stop read uses another short comparison. Its rank
is unchanged and the pair necessarily differs from 01. A receiver
can stop at the first positive test. The diagnostic replay continues
through that last reading.

## Keeping every write dark

A nonempty appendant follows a one, so the duplicate is present.
During the survey, freeze Z on west ticks, add 105 per tick on
the first long comparison and add 96 on all other east ticks.
The first comparison lasts W ticks. Thus the duplicate and the
extra nine per tick give the required twelve additional units
per tick. Z now equals −3 times the Axle charge. Throughout the
survey it stays strictly positive, including at the stop read.

Exchange Y and Z. For appendant body B change only the following
velocities of [the Axle return](../axle/README.md).

| Leg | X | Y | Z |
| --- | ---: | ---: | ---: |
| Capture 1 | −512 | −3(2850 + 32B) | 49 |
| Capture 2 | 49 | 3 | 0 |
| Finish 1 | −49 | 0 | 1 on first tick, then 0 |
| Finish 2 | 64 | −392 | 191 on first tick, then 192 |

Keep the original first returns, the third capture leg, the lift
and drop cycles and the final fixed wait. After Finish 2 the roles
are already in order.

Capture 1 can carry Y through the physical origin. At all interior
ticks the two companions are strictly positive. At the last tick
Y has reached −3M with M = 32E−94Q in the Axle notation. Since
E ≥ 4Q and Q ≥ 8P, the magnitude is at least 816P, exceeding a
whole site. This matters because small negative displacements still
round up to zero. Capture 2 returns Y at exactly the previous time
and both companions are positive at the return. All lift and drop
legs keep two positive displacements. The first finish leg moves the
idle Z out immediately. The second restores the triple duplicate.

## Verification

Import [CompassDuoContinuous](../../../Rule30/CompassDuoContinuous.lean)
in namespace `Rule30.Rotor.Front.Pair.Compass.Duo`.

* [Site](../../../Rule30/CompassDuoSite.lean) defines `flash` using the
  three physical sites and the two bits. [Path](../../../Rule30/CompassDuoPath.lean)
  and [Trace](../../../Rule30/CompassDuoTrace.lean) certify continuous
  paths up to permutations of the walker roles.
* [Turn](../../../Rule30/CompassDuoTurn.lean), [Finish](../../../Rule30/CompassDuoFinish.lean),
  [Capture](../../../Rule30/CompassDuoCapture.lean) and
  [Return](../../../Rule30/CompassDuoReturn.lean) cover all return legs.
  [Survey](../../../Rule30/CompassDuoSurvey.lean), [Probe](../../../Rule30/CompassDuoProbe.lean),
  [Write](../../../Rule30/CompassDuoWrite.lean) and [Control](../../../Rule30/CompassDuoControl.lean)
  relate the signed charge and first returns to Axle.
* [Front](../../../Rule30/CompassDuoFront.lean), [Motion](../../../Rule30/CompassDuoMotion.lean)
  and [Event](../../../Rule30/CompassDuoEvent.lean) establish the only
  possible double origins. [Alarm](../../../Rule30/CompassDuoAlarm.lean)
  proves `armed` and `correct`. The theorem `continuous` covers the
  entire tick interval of a command even if all pair data during
  its nonempty write are replaced by arbitrary values.

~~~sh
lake build Rule30.CompassDuoContinuous
make orbit_fast
python3 -m unittest discover -s tests -p test_compass_duo.py
python3 -m research compass_duo --verify
python3 -m research compass_duo --word 10 --events 2 --verify
python3 -m research compass_duo --rules ',,,,,' --word '' --events 2 --verify
~~~

The [simulator](compass_duo.py) either moves every walker tick by
tick with `--single` or computes the exact interval of physical site
zero on each straight leg. It checks every tick in the intersection
of any two such intervals. Both modes apply all Rule 30 updates.

On input one and rule zero the native AVX-512 check confirms all
47 pair samples. Exactly three ticks have two walkers at site zero.

| Tick | Pair | Alarm |
| ---: | --- | --- |
| 523,859 | 01 | Off |
| 3,145,303 | 01 | Off |
| 24,116,824 | 11 | On |

The second replay preserves a zero across a lift and reads it at
tick 12,580,439, with the alarm off. On empty input and six empty
rules, both the extra zero and stop give 11, at ticks 11,271 and
93,191. The equivalence concerns occurrence, so these two positive
ticks give the same answer as stopping at the first.

The example runs are bounded. The proof has no time bound.
