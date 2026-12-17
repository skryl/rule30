# Locating the eight-rule Queue from fixed sites

The compiled [eight-rule latch](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean)
admits two external listeners. Neither receives a command pulse, an
ordinal, the initial tape, a program-dependent schedule of contacts or
an observation of the moving reader.

| Recording | Guarantee |
| --- | --- |
| Site 0 from the prepared board | Exactly every ordinary tick at which the moving nine-sample test reports, including the first |
| Site 0 from any point during preparation on the shifted installation | The first high arms the same test. No early or false reports |
| Sites 0 and 1 from any late start on the original board | After a finite settling interval, exactly the current ordinary reporting ticks. Infinitely many reports iff the source halts |

These are algorithms on stationary records. They use growing integers,
offline calibration, memory and external computation of a cyclic tag
state. The two-site version also tests hypotheses by evolving the known
master seed. No fixed finite-state local Rule 30 alarm follows.

## An anchored listener using one site

Write P for the fixed panel period, w for the initial binary Queue
tape, T = P(1 + body(w)) + 1 and t for the ordinary tick since release.
At a genuine command n seeing tape v, the physical placement satisfies

```
T + t = P·8^n·(body(v)+1) + 1.
```

Put h = floor(t/P). Read its base-eight digits from the low end.
The number of odd digits before the first even one is n. At a genuine
command, the odd digits 1 and 3 name initial highs and lows, and 7
means the initial tape has run out. On every genuine compiled singleton
report, n is at least the original tape length. The first generation
alone consumes the entire initial tape, and the compiled word has
length greater than one before Weave encoding. Thus t itself proposes
the whole initial tape, before any inspection of the column.

At **every ordinary tick** try this candidate. Check it against the
actual column, then use the candidate source state at n, the exact
date equation and n mod 8 to check the moving test. The external
source computation is essential. Matching the date equation alone
would accept spurious [moving snapshots](../mirror/README.md).

For a proposed word u the [diagonal](../../compass_queue/diagonal/README.md)
comparison uses at most two site-0 samples per bit, plus two for the
end. Every requested time is known from the proposed length and the
program. Compare at levels 3i+1 and 3i+2 against the calibration for
the prefix of length i. The first difference gives a high. A difference
only at the second level gives a low. No difference gives the end.
A shifted installation puts the easternmost high at site 0 on release.
In this case the same site sees only zeros beforehand and all comparison
times shift by the fixed header offset g. The final query is at

```
r = g + Diagonal.date p (3·|u|+2).
```

Every accepted tick has **1,000,000 r < t**. Indeed, put
M = P·8^|w|. The initial T−1 is at most M, and the last query lies
before 9M, including g. The singleton launch factor is 9,586,983.
Thus t is at least 9,586,982 M. The check only consults history already
available at the proposed tick.

The last query is sharp for distinguishing all raw Queue inputs.
Append a low to w. The resulting column first disagrees exactly at r,
and the two inputs cannot both have the physical singleton report at
the same tick. The alternative tape may lie outside the compiled family.

## A listener arriving at an unknown ordinary tick

On the usual unshifted board, record a pair at each tick from unknown
s through s+B, inclusive. The pair is `(x[0], x[0] OR x[1])`.
The [western inverse](../origin/README.md) reconstructs
sites 0 through −B at the start of the recording. The western extent
of the actual support is Y = 2T+s. After B reaches Y the farthest
reconstructed high determines Y. Until then the estimate can be wrong.

For each split of the measured extent as 2a+b, generate the two-column
record of the known master advanced a ticks in the right-moving frame,
then b ordinary ticks. Keep exact matches and suppress the answer
unless unique. Once B ≥ Y any answer is correct, as the real split is
among the candidates. There is a finite bound for complete resolution.

* For matching candidates at equal Y, their ages since the master
  differ by d = |a−a′|. Both western edges are at −Y.
* At relative tick j the pair records determine their entire western
  prefixes out to position Y+j from that edge whenever Y+2j ≤ B.
* [Clock.Root.no_return](../../../Rule30/Clock.lean) rules out identical
  prefixes through position 2^(2d) if d is positive, at every age.
  Since 2d ≤ Y, it suffices to take j = max(0, 2^Y−Y).

Thus at B ≥ Y+2 max(0, 2^Y−Y) the record uniquely determines both the
input and the initial tick of the recording. The bound is intentionally
conservative. Each later prefix answers the singleton question for
the **present** time s+B. No start time or input width is supplied.
A short unlabelled record can produce a provisional error. For example,
on the master 101 with advance 13 and elapsed time 6, the first five
readings return (0,1). Through tick 32 they return (13,6). This is an
arbitrary-shot example, not a false alarm on the compiled source.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackLocator
python3 -m research double_relay_bobbin_track_locator
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_locator.py -v
```

The raw replay uses the one-rule empty appendant so that the actual
histories fit on a laptop. From 3,443 pairs it recovers tape 01 and
offset 48. On the shifted installation the first high arrives at 1,132
after partial preparation. Six later query dates are 17, 18, 27, 29,
36 and 38 relative to that high. A separate arithmetic test checks
the literal eight-rule payload 010 at ordinals 200, 240 and 280 on
contrasting inputs. It does not evolve the enormous eight-rule cone.

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Locator`.

* [Geometry](../../../Rule30/DoubleRelayBobbinTrackLocatorGeometry.lean),
  [Distinct](../../../Rule30/DoubleRelayBobbinTrackLocatorDistinct.lean),
  [Survey](../../../Rule30/DoubleRelayBobbinTrackLocatorSurvey.lean) and
  [Queue](../../../Rule30/DoubleRelayBobbinTrackLocatorQueue.lean) prove
  `distinct`, `sound`, `settled`, `complete` and `unique`.
* [Event](../../../Rule30/DoubleRelayBobbinTrackLocatorEvent.lean) and
  [Late](../../../Rule30/DoubleRelayBobbinTrackLocatorLate.lean) prove
  `checked`, `actual`, `Fixed.machine` and `Fixed.no_more`.
* [Probe](../../../Rule30/DoubleRelayBobbinTrackLocatorProbe.lean),
  [Authenticate](../../../Rule30/DoubleRelayBobbinTrackLocatorAuthenticate.lean),
  [Deadline](../../../Rule30/DoubleRelayBobbinTrackLocatorDeadline.lean),
  [Sparse](../../../Rule30/DoubleRelayBobbinTrackLocatorSparse.lean) and
  [Arm](../../../Rule30/DoubleRelayBobbinTrackLocatorArm.lean) prove
  `Probe.authenticated`, `Probe.sparse`, `Probe.early`, `Probe.precise`,
  `Probe.tight` and `Probe.release`.
* [Locator](../../../Rule30/DoubleRelayBobbinTrackLocator.lean) proves
  `Fixed.every`, `Fixed.intrinsic`, `Fixed.accepted` and `Fixed.unbounded`.
