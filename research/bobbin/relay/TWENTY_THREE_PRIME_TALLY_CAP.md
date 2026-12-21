# A stationary alarm for weighted Boolean formulas

For any list of formulas `f_i` with nonnegative integer weights `w_i`, let
`S=Σ w_i·[f_i]`. Choose a nonnegative threshold `m` before launch.

**The word `010100011111001` appears at sites 0 through 14 at some tick if
and only if `S ≥ m`.** The same word and sites work for every list, bound,
threshold and assignment. Below threshold it is absent for the whole
infinite run. The guard eventually fixes site 0 high in that case.

The [uncapped tally](TWENTY_THREE_PRIME_TALLY.md) uses an external window to
measure the score. This variant closes the window with a physical patch.
The detector checks a fixed spatial word at any time. It does not evaluate
the formulas, time their completion, or count arrivals.

## How the cutoff works

Write `B=Σ w_i`. The compiler evaluates the complemented formulas, with five
credits per unit of weight. One extra true formula of unit weight makes
the value `V=B+1−S` positive, including for empty lists. With
`L=max(0,B+1−m)` the desired condition is exactly `V ≤ L`.

The five-label program and its inverse restore the register around every
weighted term. A final adapter changes label 2 to marker M₀. If the
program's baseline fee is `F`, this puts `16+F+5V` pulses ahead of M₀,
including one supplied at launch. A bounded number of passive plates
adds three pulses each to align the threshold. Set

```
C = 16 + F + 5L
p = 20 + (13C mod 20)
e = (C + 3p − 40) / 20
```

The receiver gets `5q` pulses, with `q+L=4e+8+V`. Its ordinary arrival
is at tick `64078+168q`. The fixed launch patch covers the western side
of the receiver and reaches site zero at tick `D=65470+672e`. Earlier
reports remain unaffected by the light cone. For every later report,
the patch has the same two driving bits throughout its evolution.
These force a permanent high at site zero after D. The detector's first
bit is low, so no late report can produce a false alarm.

For a successful comparison the first hit is exactly
`D−48−168·(S−m)`. At that same tick, 16 cells in the interval 2012
through 2036 simultaneously expose all two-input Boolean functions of
`(m−S) mod 4`. The first hit alone suffices to recognize the threshold.

## Resources and scope

All time-zero cells are either constants or uncomplemented literal
copies. The exteriors are a fixed checkerboard to the west and zeros
to the east. For `H=34+29Σ4^depth+5B`, the deadline is bounded by
`69000+25772H`. The checkerboard reaches to within `4D` cells of zero
and the eastern zero exterior starts by `38763+12940H`. The bound is
polynomial for a polynomial number of logarithmic-depth formulas and
polynomial total weight. Weights cost unary space.

This is a terminal threshold operation on finite computations.
There is no proof here that the alarm restarts an unbounded program or
that a general threshold is available at a single prescribed tick.

## Replay

```sh
make orbit_fast hidden_tile_pin
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_tally_cap --payload
python -m unittest tests/python/bobbin/test_bobbin_relay_rail_twenty_three_prime_tally_cap.py
```

The example `x+2y ≥ 2` uses 16 literal copies, a 5,182,153-cell
stored interval and a deadline of 1,149,406. Preparing the patch by
inverse simulation takes most of the replay time. One prepared patch
was reused for all four assignments on the AVX512 runner.

| x | y | Score | First hit through D + 800 |
| --- | --- | --- | --- |
| 0 | 0 | 0 | none |
| 0 | 1 | 2 | 1,149,358 |
| 1 | 0 | 1 | none |
| 1 | 1 | 3 | 1,149,190 |

The absence beyond the finite replay follows from the Lean theorem.
The Python `compile_terms` function accepts a list of pairs
`(expression, weight)` and a threshold. Its result can load multiple
assignments without rebuilding the patch.

## Lean

All module names start with `Rule30/BobbinRelayRailTwentyThreeParallelFieldPrime`.

- `CappedSignal`, `CappedWord`, `CappedLayout` and `CappedTable` prove
  the generic receiver for any count of five-pulse packets, the initial
  stencil and the simultaneous outputs.
- `TallyCap` and `TallyCapBoard` provide the weighted compiler's count,
  threshold alignment and release into the physical receiver.
- `TallyCapWord` proves `Tally.Quota.alarm`, `silent`, `frozen` and
  `fires` for the unedited orbit.
- `TallyCapLayout` and `TallyCapTime` prove the input projection, budgets,
  first-hit time and sixteen output laws.
