# Two live bits at an exact moving date

A [Duo pair](../../moving_reel/march_duo/README.md) can make any prescribed delay of
**36 or more blocks**, each block lasting 39 ticks and moving 18 sites
west. This matches the geometry used by [Penta Tern](../../penta/tern/README.md).
All four input combinations use one western program and allow arbitrary
eastern data beyond the pair.

Suppose a live Duo pair begins at the reference site of block `k`. For
any target block `r ≥ k+36`, one installation restores both bits to
another live Duo word at block `r`, together with the entire following
western program. The delay can in particular be `2k+c`, delivering
at block `3k+c`. A following gate uses both bits.

| Reading | Tick | Site |
| --- | --- | --- |
| Input pair | 39k | −18k through −18k+23 |
| Returned pair | 39r | −18r through −18r+23 |
| First literal bit | 39r+26 | −18r−1 |
| Second literal bit | 39r+52 | −18r−14 |
| Second bit and arbitrary gate answer | 39r+130 | −18r−65 through −18r−42 |

The coordinates assume an origin of zero. A different start translates
the entire table. This proves an individual transfer of two live bits.
The full Penta Tern construction still needs all transfers at once,
including duplication, exact input offsets and one shared program
for an unbounded execution.

## An unknown input arbitrarily far east

The first operand can be taken from **a literal site of the initial
row**, with no assumption on the data beyond it. For any lower bound
`w` and any requested number `k` of [Triple](../../moving_reel/march_triple/README.md)
holds, there is a site `J ≥ 50+26k+w` and a common preparation for
both possible bit values. All `k` holds preserve the Triple. After a
further delay `t`, the raw reading at site `−26k−1` is the addressed bit
XOR one fixed polarity. Every earlier reading there since the cut is
identical for all choices of the bit **and every eastern suffix**.

The [raw loader](../fresh/README.md) cancels that polarity and restores
the addressed bit as the first of two live operands. The subsequent
39-tick delay can be chosen independently. The first Duo word begins
at tick `52k+t+78`, site `−26k−60`. The raw arrival time and address
are obtained together. The construction gives no formula for a chosen
address or a bound linear in that address.

### Why a single site suffices

1. Two [archive ages](../archive/README.md) can agree through the
   requested depth yet later give different raw readings. Advancing
   both by the same number of holds preserves their different ages.
2. Among all extensions of their common prefix, choose two that still
   give differing readings by that deadline and agree as far east as
   possible. A finite light cone bounds how far this can be.
3. They differ on the very next site. For either value of that site,
   no data farther east can affect any reading through the deadline.
   Otherwise a longer agreement would also permit differing readings.
   At the first difference the reading is therefore that one input
   bit or its complement.
4. The common prefix reaches beyond the entire region influencing the
   western half at the cut. The precomputed western field reaches
   the same reader for every suffix. No edit is made during the run.

## Exact delays

[Seven transfers](../../../Rule30/CouplerFreshSpeed.lean) use KEEP passes and
short diagonal scans. The last column gives the output state indices
for inputs `00,01,10,11`, with index `2a+b` for a pair `(a,b)`.

| Code | Ticks | Westward shift | Output indices |
| --- | ---: | ---: | --- |
| 0 | 26 | 13 | 1032 |
| 1 | 112 | 52 | 2130 |
| 2 | 164 | 76 | 1023 |
| 3 | 139 | 60 | 0213 |
| 4 | 139 | 63 | 1320 |
| 5 | 139 | 64 | 0312 |
| 6 | 139 | 67 | 3120 |

The six transfers `155155` restore both inputs after 780 ticks and
360 sites, exactly 20 blocks. Twenty more checked schedules cover
36 through 55 blocks. Adding copies of the six-transfer schedule
therefore covers every larger integer.

## Verification

* [Pin](../../../Rule30/CouplerFreshPin.lean) and [Address](../../../Rule30/CouplerFreshAddress.lean)
  prove the literal input theorem and the common preparation.
* [SpeedRun](../../../Rule30/CouplerFreshSpeedRun.lean) and
  [SpeedClock](../../../Rule30/CouplerFreshSpeedClock.lean) prove composition
  and all delays. [SpeedResult](../../../Rule30/CouplerFreshSpeedResult.lean)
  proves the two emitted cells, the affine case and the deep input.
* [Independent replay](coupler_fresh_speed.py) checks every transfer
  and the gate from one initial row. Native AVX-512 checked all 80
  combinations of the twenty starting lengths and four pairs, with
  several different eastern periods. These replays cover the timing
  construction. The unbounded distance result is proved separately
  in Lean.

```sh
lake build Rule30.CouplerFreshSpeedResult
python3 -m unittest discover -s tests -p test_coupler_fresh_speed.py
```
