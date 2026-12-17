# Synchronized retries inside every live Penta command

[Quadrant](../../../Rule30/QueueDialQuadrantResult.lean) uses the same literal
Rule 30 row as [Bearing](../bearing/README.md). One change to the
mathematical schedule of launches gives three properties together.

* Every launch occurs on tick 1 modulo 143.
* At binary command n there are at least 8ⁿ physical head readings at
  Flare angle 92, strictly after that launch and before the next.
* Their delays from launch can be calibrated from the initial clock and
  command number alone. The calibration never asks for the current
  tape or the answer.

The result applies to every live command of the fixed
[Penta source](../../penta/tempo/README.md), including every report, on one row.
A nonterminating source has low readings at every designated report.
A terminating source eventually gives only highs there. One reading
from each of an unbounded subsequence of report numbers suffices.

**Identifying the launch is still external.** The command number and
calibration determine relative delays. The absolute launch time depends
on the running tape. A passive circuit that recognizes the intended
contacts at a fixed receiver is still missing.

## Why the same row supports this schedule

Let v be the current tape, P the physical period and j = 3n. The
usual launch age is `a = 2^j · (body(v) + 1)`. The new age is G(a).

```
G(a) = 1001 a + 8008 a²
G(a+d) − G(a) = d · (1001 + 8008 (2a+d))
```

The factor multiplying d is odd. Thus G [preserves agreement](../../../Rule30/QueueDialQuadrantStretch.lean)
modulo every power of two. The [parser](../../../Rule30/QueueDialQuadrantParse.lean)
tests G of a proposed age in the original comparison band. It recovers
the current tape and command rank exactly. The same program entry
supplies d, so the [moving path](../../../Rule30/QueueDialQuadrantPath.lean)
has a unique positive wait to the next launch. No edits occur.

The physical launch tick is `1 + P · G(a)`. Both coefficients of G
are divisible by 143. Also G(a) differs from a by a multiple of
2^(j+3). This leaves the entire head retry sequence aligned.

## What can be prepared in advance

Let i be the command ray and b its calibration bit from the initial
clock. Set U = P · 2^j. Retry k occurs at the following [delay](../../../Rule30/QueueDialQuadrantHead.lean)
from launch.

```
D(k) = U (3 + 2b + 8k)
```

[Select](../../../Rule30/QueueDialQuadrantSelect.lean) chooses the unique
k in 200 through 342 satisfying

```
i + 40 (1 + D(k)) ≡ 54 mod 143
```

Further readings have constant spacing 1144 U. The
[window bound](../../../Rule30/QueueDialQuadrantWindow.lean) puts the first
8ⁿ of these readings in the current command. At each reading the
position A and tick T satisfy `T/2 < A < T` and
`38 + A + 39T ≡ 92 mod 143`.

[Wire](../../../Rule30/QueueDialQuadrantWire.lean) verifies that the earliest
head echo, at retry zero, drives all of them. Keep every cell strictly
east of that echo and change anything else. Each later contact on
the ray takes the value supplied at the first cell. In particular,
flipping only that cell reverses all the contacts.

## Checks

```sh
lake build Rule30.QueueDialQuadrantResult
python3 -m research queue_dial_quadrant --full
python3 -m unittest discover -s tests -p test_queue_dial_quadrant.py
```

The small native examples use one-rule tables. On command zero,
AVX-512 replays the complete light cones through ticks 1,657,089
and 3,208,657 for an initial zero and one respectively. A separate
generated command has eight high contacts between ticks 402,974,209
and 403,999,233. For that larger run the replay removes complete
periods of the moving suffix before the early echo, retaining the
actual delays to all eight readings. Each replay also checks the
one-cell diagnostic reversal.
