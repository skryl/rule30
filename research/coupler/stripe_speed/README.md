# A Flare front must fall behind a queue moving at speed one

Take any ordinary Rule 30 row with an alternating eastern tail
starting at site `b`. Fix an arbitrary integer `a`. At tick `t`,
test whether all sites west of `a+t` form a [Flare](../../compass_queue/flare/README.md)
background in **any** phase. Even if the phase can change at each
test, at most

```text
2^(144 + max(0,b−a))
```

distinct ticks pass. [Visits](../../../Rule30/CouplerStripeVisits.lean)
proves this on the full physical orbit. In particular, at every
sufficiently late tick the Flare boundary must lie strictly west
of `a+t`. The count gives no deadline for the last visit.
The [velocity bound](../../queue_veto/fuse_velocity/README.md) already supplies
a stronger stationary ceiling for periodic eastern tails. The argument
here uses the two periods directly and also bounds chains of varying
predecessor choices.

## Why the two backgrounds are incompatible

Use coordinates moving one site east per tick. An alternating
eastern tail stays in place in these coordinates and returns
after two ticks. Extending the returning interval by one site
to the west at most doubles the return period, by XOR at that
site. If the whole row had period `p>0`, then it would return
after `2^(p+1)` ticks. For each site separately, arbitrarily
large powers of two agree with `2^p` modulo `p`.
[Dyadic](../../../Rule30/CouplerStripeDyadic.lean) applies this to every
site using the same residue. [Flare's clock](../../../Rule30/CompassQueueFlareClock.lean)
always changes somewhere in the deep western half at such times.

At every successful test, 143 western cells, the intervening
region and one bit of the alternating tail determine the entire
moving row. A repeated record would force the impossible period.
The [record proof](../../../Rule30/CouplerStripeFlank.lean) also rules out
returns moving slower than the queue. In reverse, the alternating
tail then gains ground toward the west.

## Consequences for a waiting gate

Suppose every row in a family has some Flare phase throughout
the region west of a common site. Just one member with an
eventually alternating east suffices to exclude the following
method. For every member, find a predecessor in the family,
allowing arbitrary positive elapsed times and moving the gate
east by at most the elapsed time. The [budget](../../../Rule30/CouplerStripeBudget.lean)
bounds the number of such consecutive predecessor steps from
that member by one less than the count above.

A separate [speed bound](../../../Rule30/CouplerStripeSpeed.lean) works
without Flare. Suppose a nonempty family excludes one finite
word at a fixed location and allows arbitrary edits east of a
common cutoff. It cannot cover all its members by predecessors
with a common positive time and a common displacement at or
below queue speed. For smaller displacements this follows from
[alternating synchronization](../stripe/README.md). At exact
queue speed, [the last bit on which a finite test depends](../../../Rule30/CouplerStripeRank.lean)
moves two positions east per tick when evaluated on the
starting row. [Finite tests](../../../Rule30/CouplerStripeFinite.lean)
and [projection](../../../Rule30/CouplerStripeEdge.lean) exclude both
forward and backward closure in this case.

The bounds leave open receivers on more restricted eastern
tapes and those whose lag grows without bound. In particular
they do not show that a stationary [Wicket](../wicket/README.md)
must release.

```sh
lake build Rule30.CouplerStripeVisits
```
