# A generated bit changes the relay timing

The [first control switch](RETURN.md) sets the timing of a relay.
A second segment now lets **a computed bit change that timing**.
In the pivot layout, site 13 holds A and site −133 holds B initially.
At tick 155, physical site zero contains A OR B. This cell controls
when the pulse reaches the next relay. From there it affects every
later read of an arbitrary tape. There are no interventions during
the computation.

[Next experiment · Compute a second result at site zero and change the timing again](STATION.md)

## What to watch

Ray j means physical site j + t at tick t. A pulse on a ray has
two independently checkable features. Its local word belongs to
the standard [relay](../relay/README.md) at the indicated tick.
The two adjacent cells starting on the ray follow their period-17
idle sequence up to nine ticks later. Then the pair is 00 where
idle would give 11. The earlier ticks use the actual alternating
clock sequence, so a 00 in isolation carries no such meaning.

| Initial A B | Passage on ray −78 | Site 0 at tick 155 | Passage on ray −246 | First break on ray −246 |
| :---: | ---: | :---: | ---: | ---: |
| 00 | 69 | 0 | 222 | 231 |
| 01 | 69 | 1 | 239 | 248 |
| 10 | 86 | 1 | 239 | 248 |
| 11 | 86 | 1 | 239 | 248 |

The first pulse is 17 ticks later when A = 1. B changes the
second arrival only when A = 0. Adding a fixed travel time for
each B would give the same difference on both values of A.
The two incoming waves have different cells behind them, even
after accounting for their time shift. The search used these
actual reachable states. Replacing them by an arbitrary wave
with the same low relay marker is unproved.

The [causal check](../../../Rule30/HiddenFollowRefirePivot.lean)
uses separate diagnostic runs. Set only site zero at tick 155
to D and continue Rule 30. For **each** choice of the two original
inputs, D = 0 selects arrival at total tick 222 and D = 1 selects
239. Both cases recover the standard relay with the original
remaining tape. In the unmodified run D is the OR computed at
site zero. This check distinguishes an effective control cell
from a cell correlated with an answer observed elsewhere.

## Reading more data on the same run

The remaining tape holds bits C₀, C₁, … in successive 78-cell
blocks to the west of ray −246. The block for Cₙ reaches the
next gate at tick 222 + 17D + 68n. Even without knowing D,
one can inspect two adjacent sites at tick 233 + 68n.

| Physical site | Raw output |
| ---: | --- |
| −16 − 10n | D AND Cₙ |
| −15 − 10n | D XOR Cₙ |

The [full panel theorem](../../../Rule30/HiddenFollowRefireLogic.lean)
provides all 16 functions of D and Cₙ at the [same relative
offsets](RETURN.md#reading-the-logic) on every passage. Which
cell to inspect is a choice made by the observer.

Two longer [layouts](../../../Rule30/HiddenFollowRefireCheck.lean)
retain site 13 for A. They give different timing updates using
a single independent B site in each case.

| Layout | Site of B | Second ray | Second tick | D |
| --- | ---: | ---: | --- | --- |
| `pivot` | −133 | −246 | 222 + 17D | A OR B |
| `and` | −171 | −272 | 256 + 17D | A AND B |
| `or` | −145 | −272 | 239 + 17D | A OR B |

The site-zero intervention theorem applies to the pivot.
[Lean proves](../../../Rule30/HiddenFollowRefireGate.lean)
that in each layout all other initial cells are independent
of A and B, both pulses occur as stated, and the relay keeps
reading the remaining tape. Finite input words have a period-26
left background and a zero right background. The
[packed calculation](../../../Rule30/HiddenFollowRefire.lean)
uses the one-way dependence of the moving frame. The western
tape cannot enter the pulse calculation from below its ray.

## Replay

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_refire 0 1 00101
python -m research.hidden_tile.follow.hidden_tile_follow_refire 0 1 00101 --flip
python -m research.hidden_tile.follow.hidden_tile_follow_refire 1 1 00101 --gate and
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_refire*.py'
```

The first command runs the unaltered installation. The second
inverts just site zero after observing tick 155. The tests check
the controls, first breaks, and all panel outputs over 256
passages using the fast runner, plus a smaller reference run.

## Limit

This is one generated timing update followed by an unbounded
sequence of reads. Each remaining block is preloaded. Reusing
a timing update indefinitely requires an invariant for the
reachable waves that enter each new segment. The moving clock
breaks here occur on every input. They provide no permanent
stationary halt detector or universality proof.
