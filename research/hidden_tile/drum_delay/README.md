# Elapsed time forces a long relay into Drum

Allow both an arbitrary placement and a moving [input edge](../drum/README.md).
A Fast Queue generated one is read at physical tick T.
If changing that tap can change the edge bit d ticks later, and
the ordinary edge keeps passing until that time, then

~~~text
2T < 237d + 171.
~~~

[Drum.relayed](../../../Rule30/HiddenTileDrumDelay.lean) proves this for both
header formats. The original tape must have run out by that command,
and the current tape must start with one. The comparison may alter any
sites at or east of the head. The detector and ordinary computation
use no edits. This strengthens the [tape length bound](../drum_queue/README.md)
when a short tape recurs late.

## Why a long wait matters

Write r for any ray whose bit reverses after p ticks, so the site
r+s+p at tick s+p holds the opposite of r+s at tick s, for every s.
Suppose the edge is still passing up to time t. Set

~~~text
g = r + t − a(t).
~~~

For g ≥ 0 the [cold cone](../../../Rule30/HiddenTileDrumCoast.lean) forces

~~~text
t < p + 40g + 57.
~~~

Indeed the two rays immediately west of a(t)−t agree with their
cold values throughout 0 to t. The edge speed and the actual
neighbor tests give this agreement. The
[657-node cover](../../../Rule30/CompassQueueFlareCoastDrum.lean) then
extends the cold interval one ray east at a cost of 26 ticks at
the start and 14 at the end. After g+1 extensions the surviving
interval cannot contain p+18 readings. No two blocks of 18 on
the period-91 cold diagonal are bitwise complements.

At t = T+d, a change at r+T can reach the test only when g ≤ 2d.
For negative g the earlier 39-pair obstruction applies directly.
Thus T < p + 79d + 57. The actual Queue launch satisfies T ≥ 3p
for its generated high tap. Eliminating p gives the stated bound.
This is a constraint on using the Drum interface. It does not
exclude longer physical routes or other receivers.
