# Same length, one literal bit, arbitrarily many later writes

Fix the cyclic tag rules `(10, 0)`. Choose any r ≥ 149 and put
`A = 10`. Both words have length `K = 2r + 3` and the form
`0 b A^r 0`. Only the second bit b changes.

[EqualResult](../../../Rule30/CopperEqualResult.lean) gives one encoding,
one fixed Rule 30 detector and an exact equivalence between a report
and eventual queue exhaustion on this family. The two initial rows
are identical everywhere except one site that literally holds b.
The contact time is `T = 2^(2K) − 1`. The receiver checks a
[187-cell word](../../../Rule30/QueueVetoGeneratedDetector.lean) at sites
−170 through 16 on every physical tick, starting at zero.

| Second bit | At tick 9 | Following writes | Generated tape at command K | First report |
| --- | --- | --- | --- | --- |
| 0 | skip | r copies of A | `A^r` | T + 73 |
| 1 | append 0 | r copies of A | `0 A^r` | never |

## The two continuations

At tick nine both runs read b in phase one. The next launch occurs
at tick 27 on the short-delay branch and at tick `15 + 3 · 2^(K+1)`
on the other. [EqualWrites](../../../Rule30/CopperEqualWrites.lean) verifies
the raw reads, the different Binary costs and each of the r later
writes on both trajectories. Every strobe comprises three ordinary
Rule 30 ticks.

Command K is the first reading of the generated queue. The guard is
phase one with prefix `101`. Neither initial second read can satisfy
it. In particular, b = 1 gives `110` at that read.

* With b = 0 the guard first succeeds at K. The generated ones
  now arrive at phase one. Each emits only a zero. The source
  empties at command K + 3r.
* With b = 1 the extra zero shifts every generated one into phase
  zero. Each replaces its own pair. The resulting two-command cycle
  is productive forever.

[EqualLive](../../../Rule30/CopperEqualLive.lean) proves the source outcomes.
The [simulation](../../../Rule30/CopperEqualSimulation.lean) stops at the
first guarded read. The guard predicts exhaustion before the last
zero is removed.

## The signal

The [encoder](../../../Rule30/CopperEqualEncode.lean) uses length for the
common preparation and copies b to site `30 − T`. The exteriors
are the same period-533 clock and blank background for all r.
The Binary reader uses the physical header `100`, the length list
`[2,1]` and the usual initial word and row calibration.

At T the rank-(K+1) tap is at site 30. The active run reads its
first generated one and guard. The quiet run reaches its command K
later. Its raw age at T is four modulo eight, excluding *every*
odd command parse. See [EqualRead](../../../Rule30/CopperEqualRead.lean).

The tap holds b XOR a reference bit fixed by K. One Rule 30 step
gives b at site 31. This step uses the ordinary neighbors of the
tap. A low launches a packet with the [Loop](../loop/README.md)
sender. A high puts the station in a permanent lock.
[EqualPast](../../../Rule30/CopperEqualPast.lean) excludes every early report.

In a separate diagnostic copy, flipping only site 30 at T excludes
every high-headed parse at every address. It also suppresses the
receiver word through T + 269. Neither normal run has any edits.

## Remaining gap

This removes input length as a predictor of which branch terminates.
The input bit itself predicts the answer on this family. Length
still fixes the date and address of the one reserved contact. The
construction has no way yet to recognize the first guarded read at
an unknown command in a general cyclic tag computation.

```sh
lake build Rule30.CopperEqualResult
make orbit_fast
python3 -m research copper_equal
python3 -m unittest tests.python.copper.test_copper_equal
```

The source checks replay both full outcomes through exhaustion or
a repeated state. Python and native Rule 30 replays check the
terminal cones for small representative reference ranks and the
fallback sender. The first actual family member has K = 301.
The bridge through the long run and the infinite quiet case are
Lean results.
