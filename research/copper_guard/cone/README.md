# How far must a Track signal travel?

A stationary receiver on an ordinary Fast clock has a finite window
for catching a raw launch directly on a rightgoing ray. This limits
the geometry in [Guard Boundary](../boundary/README.md) even if
the station is placed at a computable input-dependent offset.

A universal alarm that relies on the final high reaching a stationary
receiver has to allow a substantial **westward return**. In particular,
an alarm sensitive to that launch by the start of the last raw command
on every halting input is impossible for the first eight tap ranks.
This statement concerns a specific causal requirement. It leaves open
a slower return, advance notice and other physical signals.

## A geometric inequality for every Fast clock

This uses the [Binary drift argument](../../../Rule30/CompassQueueBinaryDrift.lean),
which already proves escape of every raw data tap. The extra steps
quantify the latency relative to launch age and the true time left
until exhaustion, and give finite decision algorithms.

Let the seed have period `d > 0` strictly west of site `a`. Every
finite patch between periodic backgrounds has this property. The
strobe period is `P`, the initial age is `E`, and command time `n`
is measured in strobes after the initial row. At station `i` define

```text
B = max(0, i − a + d + P E)
T = P (E + n)
s = tap(r) + P n
```

Here `s` is the raw tap site in laboratory coordinates. At the strobe
`2^r`, the rightmost difference between the moving frame and its
initial row is exactly `tap(r)`. Both rows have western period `d`
strictly below `a − 2 P 2^r`. A difference more than one period
inside this region would repeat farther right, a contradiction. So

```text
tap(r) ≥ a − d − 2 P 2^r
s − i ≥ T − 2 P 2^r − B
```

Every Binary launch, including empty, has `r = j + 1` at command
`j` and `E + n = 2^j (2 body + 5)`. It follows that `s − i ≥ T/5 − B`.
For a high head this strengthens to `s − i ≥ 5 T/9 − B`.

* If a rightgoing ray from a Binary head reaches the aperture ending
  at `i`, its rank satisfies `r ≤ floor(log₂(2 B))` and the arrival
  occurs by laboratory tick `5 B`. The same estimate applies to
  nonempty original radix-eight heads and all radix-four heads except
  a single trailing low or the empty case.
* A bounded processing lag after the ray arrives therefore gives a
  finite physical search. Even with unlimited processing time, a
  guarantee that some such launch occurs within an effectively bounded
  number of commands of exhaustion gives a finite source test.

See [Cone](../../../Rule30/CopperGuardCone.lean),
[Speed](../../../Rule30/CopperGuardConeSpeed.lean),
[Age](../../../Rule30/CopperGuardConeAge.lean) and
[Horizon](../../../Rule30/CopperGuardConeHorizon.lean).

## Even the fastest westward response takes time

For both ten-bit preterminal tapes `1000000000`, at 30 and 10 raw
commands before exhaustion, `T = 2053 P 2^j`. Any change confined to
the right of the head tap, inclusive, must wait at least
`2049 P 2^j − B` ticks to affect a cell through site `i`. This is a
light-cone bound for arbitrary Rule 30 transmission, independent of
the details of the receiver.

At the final high (ten commands remaining), the last command starts
at age `3584 × 2^j`, just `1531 P 2^j` ticks later. Even the tap at
rank `j + 8` must wait at least `1541 P 2^j − B` ticks. A response
to a change beginning at any rank up to `j + 8` by the last command's
start plus `L` ticks forces `10 P 2^j ≤ B + L`. For the head itself
the geometric margin is `518 P 2^j` before subtracting `B`.

[Warning](../../../Rule30/CopperGuardConeWarning.lean) and
[Pulse](../../../Rule30/CopperGuardConePulse.lean) prove the delay bounds.
The alternate rows here are **diagnostic interventions**. They need
not be valid source encodings.

## Consequences for the fixed universal compiler

[Track](../../../Rule30/CopperGuardConeTrack.lean) and
[Data](../../../Rule30/CopperGuardConeData.lean) prove four reductions.
Each row gives a bound on how many source commands suffice to test
two-counter halting if the indicated condition holds on every
halting input.

| Sufficient condition for a finite test | Track command bound |
|---|---|
| A head within `K` commands of exhaustion at or west of `i` | `floor(log₂(2 B)) + K` |
| An influence from the final high as above by last command start plus `L` | `floor(log₂(B + L)) + 10` |
| Either ten-bit head influences the aperture within `2048/2053` of the elapsed launch time | `floor(log₂(2053 B)) + 30` |
| Any current data tap at command `j` within `K` commands of exhaustion influences the station within `2 P 2^j + L` ticks | `floor(log₂(B + L)) + K` |

Lean uses `Nat.log2 0 = 0`. These are terminating source tests even
if the receiver itself is difficult to simulate. It suffices to
supply the numeric bounds effectively from each input. The argument
allows different physical clocks, placements and lags for different
inputs, and requires no response condition on nonhalting inputs.

The contradiction with two-counter undecidability uses
[Dudenhefner, FSCD 2022, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16),
as in [Guard Suffix](../suffix/README.md). This final computability
argument is external. Lean proves the reductions and geometric bounds.

```sh
lake build Rule30.CopperGuardConeData
```
