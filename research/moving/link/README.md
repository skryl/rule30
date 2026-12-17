# Extending Canal past a silent sender

A [repetition sender](../../watch_head_canal/repetition/README.md) can hold
a detector quiet forever. Its quiet branch cannot serve as the
interior of an intact Canal link for a later message. This matters
if the queue moves east while a stationary receiver waits in the west.

## A permanent obstruction

Let the old station be at site `d`. Assume the standard
[Canal lock](../../../Rule30/WatchHeadCanalSafe.lean), consisting of the
undisturbed medium through `d` and one of the 236 allowed pairs
of phase and eleven eastern bits.

* With the phase fixed, the next eight sites never match the
  extension toward the next station at `d+41`. Seven can match.
* Even with a fresh choice of phase and position, the word from
  `d-3` through `d+9` never occurs anywhere in the medium.
  Every contiguous 12-site window containing `d` admits a
  counterexample to this test.
* Consequently a new station at any `e ≥ d+9` can never have
  intact medium back through `d-3`. These facts still hold if
  everything east of `d+11` is replaced arbitrarily on every tick.

The [first result](../../../Rule30/MovingLinkLock.lean) follows by
induction using closure of the lock. For the [second](../../../Rule30/MovingLinkWord.lean)
each new bit filters a mask of the 533 possible starting offsets.
Lean checks every mask is empty after 13 bits and verifies
[all twelve shorter witnesses](../../../Rule30/MovingLinkSharp.lean).

## A clock test without inspecting the interior

For ordinary Rule 30 evolution, suppose stations at `e` and
`e-41` show synchronized Canal clocks on ticks 0 through `T`,
starting at any time after locking. For `T ≥ 77`, the
[western triangle](../../../Rule30/WatchHeadCanalBetweenWest.lean) forces
the medium at relative tick 24 back through `e-17-T`. This
contradicts the 13-site test whenever `d+9 ≤ e ≤ d+14+T`.
At `e=d+41` the old station already supplies one clock, so
the expected new clock must fail within 77 ticks of any start.

[MovingLinkRoad](../../../Rule30/MovingLinkRoad.lean) also applies the
obstruction to every quiet repetition sender from tick 217 on,
even with one damaged data bit and arbitrary changes beyond its
protected interval. A viable moving sender needs a live branch
that avoids this lock or uses a different return channel.
The result leaves other quiet states open.

## Checks

```sh
lake build Rule30.MovingLinkRoad
make orbit_fast
python3 -m research moving_link
python3 -m unittest discover -s tests -p test_moving_link.py
```

The native replay follows all 236 starts through tick 77 with a
zero eastern tail. The statements about arbitrary tails and
unbounded time come from the Lean proofs.
