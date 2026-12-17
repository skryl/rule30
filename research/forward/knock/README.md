# A single Queue front reading on a clock return

The halt test now uses **one instantaneous adjacent pair**. Arm at
the existing rear return at nominal age 144Q. When either front
walker next reaches the origin, check the front pair. The answer is
01 during every write. Anything else signals a halt.

The [Lean proof](../../../Rule30/ForwardKnock.lean) covers every cyclic tag
program, finite input and execution length on the original Queue
encoding. The alarm uses no comparison of sensor positions, side
selector, stored sample, command index or read/write mode. The
clock motion uses an extra front reading at the start of each write.

This trades the [two samples](../beat/README.md) for a later local
test and a change in walker motion. Both methods retain the moving
sensors, four origin walkers and finite controller of
[the meeting construction](../rhythm/README.md). The external
positions may grow without bound. An intrinsic Rule 30 halt
criterion remains open.

## Keeping the clock while moving it

Write P for the strobe period. After n bits have been consumed
and w remain, put U = 8ⁿ and Q = 8^(n + |w|). The front pair stays on the two rays
where it read the last one. One front walker starts a write at
the origin. The other holds W = 8UP units of displacement, in
units of 1/512 site.

At the start of a write, take the speed multiplier c to be one
if the front reads 01 and two otherwise. During the first write
trip multiply every velocity of the writer by c for the other
walker. If the writer is at A, its companion is at W + cA.
The [largest new speed](../../../Rule30/ForwardKnockMotion.lean) is 30/512.

At the rear return at 144Q both walkers are on the negative side
and heading back. The writer moves at +2. Its companion therefore
arrives at zero 4UP ticks earlier for c = 1 or 2UP ticks earlier
for c = 2. This [first return](../../../Rule30/ForwardKnockOrigin.lean)
triggers the test. Keep moving both walkers. At the writer's
return the companion is back at exactly W. The second write trip,
readback of the marker, and all other motion are unchanged.

## Why every write checks 01

The selected rank of the last one was j = 3n. Both rays repeat
after 4UP ticks. The writer returns after (64 + 4b)QP ticks,
a multiple of 4UP for either output bit b.

* If the pair already read 01, moving the sample back 4UP ticks
  preserves both bits.
* Otherwise the current target must be at rank j+1. Any rank
  at least j+2 would leave a full pair of space and hence 01.
  Adding two front units moves that target to rank j+2 or deeper.
  By the four-unit period, moving the sample back two units
  [has the same effect](../../../Rule30/ForwardKnockClean.lean).

This works again for every appended digit, even when the held
pair stays in the same place relative to the moving frame.

## Empty

Ordinary reads finish before arming. On empty the extra zero
emits nothing. The front meets the marker at 140Q and starts a
long read. The first front origin after 144Q falls at age 204Q,
with the same physical delay. Both 140 and 204 are odd multiples
of four. The same contact rank k+2 therefore [still shows a
departure from 01](../../../Rule30/ForwardKnockRead.lean), where k is the
current tape end rank. The controller can stop immediately.

## Independent replay

~~~sh
lake build Rule30.ForwardKnock
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_knock.py
python3 -m research forward_knock --rules 1,0 --word 1 --events 5 --verify
python3 -m research forward_knock --rules '1,,' --word 1 --events 1 --verify
python3 -m research forward_knock --rules 01 --word 1 --events 1 --verify
~~~

[The executable](forward_knock.py) can continue through the old
echo comparison with the `--echo` option. A direct AVX-512 replay
for rules 1,0 with input 1 checked 75 sampled pairs. Its first two
returns gave 01 at ticks 395,529 and 3,111,183. The alarm saw 11
at tick 26,736,916. An example with production 1 followed by two
empty productions used double speed. At tick 1,598,473 the
companion reached zero while the writer was at −32,768. When the
writer reached zero 16,384 ticks later the companion was back
at +65,536.
