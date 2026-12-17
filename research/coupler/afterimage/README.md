# A nonhalting input reproduces both stationary listeners

[Chorus](../chorus/README.md) works at the positions selected from the
real queue. Searching all possible positions would give false reports.
For the same fixed compiler and one four-label counter program, **one
nonhalting input reproduces both listeners' acceptances with arbitrarily
many confirmations**. The listeners run from tick zero. Every copied
pair falls outside the genuine selection on that input.

## The extra readings are all zero

Use the [comparison program](../../../Rule30/TrackBeaconCompare.lean) that halts
exactly when its first counter exceeds its second. For any positive
modulus M and lower bound N, [Source](../../../Rule30/CouplerAfterimageSource.lean)
supplies x, y and D with N < x < y, D > N and M dividing D.

* The input (x,x) runs forever.
* The input (y,x) halts.
* The [Current](../current/README.md) master clock boots D ticks later
  for (y,x) than for (x,x).

Translate any column s at or east of the initial rightmost high
on the halting installation to s − 39D on the nonhalting one.
[Afterimage](../../../Rule30/CouplerAfterimage.lean) proves that, starting
at tick zero, the second column reads D zeros followed by the
**entire** first column's history. This applies simultaneously to
every such s. The shift comes from the unit speed of the moving frame
and the forty-site translation per tick of boot age in the installer.

The physical rightmost high arrives D ticks later. From there all
relative observations agree. In particular the first anomaly and
every subsequent receipt copy exactly, including all the gaps.
[Replay](../../../Rule30/CouplerAfterimageReplay.lean) preserves the spacing
of the two columns, the one-column countdown and any requested
finite number of 010 confirmations. [Reject](../../../Rule30/CouplerAfterimageReject.lean)
proves these cannot be authentic test positions on the nonhalting
orbit. The real selector still rejects every genuine trial.

## Can the initial zeros disambiguate the runs?

[Search](../../../Rule30/CouplerAfterimageSearch.lean) allows a test to see
the column and the time of its first high modulo M. After this wake
the test may use an arbitrary predicate on the entire row centered
on that column. This even determines its infinite future. Accept
if any eastern station passes, optionally requiring that it wakes
after a fixed minimum delay. Such a test cannot decide this
comparison program on all compiled inputs. Requiring arbitrarily
late passing stations also fails.

[Idle](../../../Rule30/CouplerAfterimageIdle.lean) allows any finite startup
timer on the initial zeros for the arbitrarily late test. The timer
eventually cycles. Choose D divisible by that cycle length as well
as M and consider wakes beyond the transient.

These results concern a search over eastern stations on Current.
They leave open a fixed laboratory position, an unbounded memory
of the start time and installations on distinct master orbits.

## Checks

```sh
lake build Rule30.CouplerAfterimageReject
python3 -m unittest discover -s tests -p test_coupler_afterimage.py
```

The [small replays](coupler_afterimage.py) build two finite
installations and evolve each from tick zero. The actual compiled
words, all subsequent ticks and arbitrary packet counts are covered
by Lean.
