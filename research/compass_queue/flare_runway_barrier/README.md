# Command three is the last Runway head that can reach the sensor

Count commands from zero. In [Runway](../flare_runway/README.md)
the head of command three on input 10 is a generated grandchild.
At tick 7090, changing just that cell at site 7140 suppresses the
detector report at tick 27326. In particular a change reaches
some site no farther east than 2593 after 20236 ticks.

**Every nonempty head from command four onward is permanently
out of reach** on all fourteen [two-program installations](../flare_runway_live/README.md).
At each such launch, allow an arbitrary replacement of the entire
suffix starting with the head. Even if this happens at infinitely
many launches, every cell at or west of site 2593 stays identical
to the ordinary orbit on every tick. The test uses launch positions
and dates of the unmodified clock. It places no upper bound on
transmission delay. The conclusion covers late contacts even on
the forever productive input.

This concerns changes at or east of the specified moving heads.
The initial row can still encode information about later commands.
The theorem does not exclude changes arriving from the west, or
a medium with a different front. On [zero-prefixed](../flare_runway_zero/README.md)
inputs the bound applies from the physical renewal row onward,
using its newly calibrated reader.

## Why the front is decisive

Start the [eastbound steering marker](../../quick_library/steer/README.md) at
any site a with its required western background and 32-cell word.
Allow any eastern continuation. At transition t to t+1 keep the
ordinary outputs strictly below

~~~text
B(t) = a + floor(t/11) + 43 − (t mod 11).
~~~

Even arbitrary replacements of all higher sites every tick then
preserve the advancing marker. Every 11 ticks its register moves
one site east. Within a block of eleven, the rule preserves enough
cells to recover the next register and all lower cells.

Fix the eastern end r of any stationary detector and put
D = 11 max(0, r−a+11). For every t ≥ D the entire half-line
through r agrees with the bare period-137 plate. Every stationary
alarm is therefore decided by the first D+137 ticks. In fact two
initial rows with that marker and agreeing strictly between
the detector's western end minus D and r+D give identical detector
histories. For protection of all times and all sites through r,
it suffices that replacements at t+1 begin at or above

~~~text
max(B(t), r + D − t − 1).
~~~

The second term is ordinary speed-one propagation before D.

## Where the moving Queue can still intervene

Let P be the physical strobe period and E the initial age. Write
n = t+1 for a physical launch tick, and p for its actual moving
data site. The [eastward escape bound](../../watch_head_canal/east/README.md)
on this left period gives 5p ≥ 5(a−137)+n−4PE for nonempty
heads. A one head improves this to 7p ≥ 7(a−137)+3n−4PE.
Combining these inequalities with the two terms of the guard
gives explicit sufficient cutoffs.

For Runway, a = 0, r = 2593, D = 28644, P = 2 and E ≤ 55.
Nonempty heads starting at tick 26219 are blocked. A one head
is already blocked from 22006. At command index i every nonempty
head satisfies n ≥ 2(5·8^i−55), so i ≥ 4 suffices uniformly.
The demonstrated third-command response makes this index sharp.

## Proofs

* Import `Rule30.QuickLibrarySteerBarrierGuard` for
  `Rule30.Quick.Seven.Library.Steer.Barrier`. Theorems
  `Follows.renew`, `Follows.passed`, `Follows.periodic`,
  `decision`, `support` and `protectedSide` hold for arbitrary
  stationary detectors or half-lines as indicated.
* Import `Rule30.CompassQueueFlareRunwayBarrierResult` for
  `Rule30.Rotor.Front.Pair.Compass.Queue.Flare`. See
  `Barrier.allContacts` and `Barrier.forever` for a general Fast
  clock on the steering background, and
  `Retry.Anchor.Runway.simultaneous` and `Retry.Anchor.Runway.sharp`
  for the two-program installations.
