# A raw digit register on the growing two-counter trajectory

The [joint machine](../counter_joint/README.md) has a fixed
stationary detector and a growing continuation. On that same
continuation, moving bits enumerate every finite binary word.
Every sufficiently deep digit crosses a five-cell region with a
single-site trigger. At its crossing, complementing that digit

* sends a wave giving a predictable first hit of the original
  stationary detector,
* leaves that digit complemented at every future time,
* preserves all less significant digits at every future time.

The edit is an intervention. The unedited continuation never reports
a halt. These gates give access to a separate register on the same
orbit. The joint program has yet to use the register to decide when
to halt.

## Finding the digits

Let L be the number of preliminary instructions. At time L + 10
take the actual Rule 30 row z. Its recurring marker is at
E = 8 + 104 L. Its right exterior is blank above H = 23 + 106 L.
Write F(t,j) for site j + t after t more ordinary ticks. Digit k
is the largest j at which F(143 · 2^k,j) differs from z(j).

This search terminates between E − 143 · 2^k and H. The lower
endpoint is a discrepancy because the marker replaces a known
periodic bit there after translation. Each doubling strictly
decreases j, giving the improved upper bound H − k. In particular
the digit set is unbounded to the left. There is no precision
parameter in the seed.

The same j results at delay 2^k. A rightmost discrepancy stays
rightmost under common evolution and toggles on each repeat of the
delay. Every odd multiple therefore gives the same index. The
replay uses this fact to cut the search time by a factor of 143.
The clipped suffix is exact since its moving coordinates depend
only on themselves and higher coordinates.

Starting at any time, read digits i through i + p − 1 at intervals
2^i or 143 · 2^i. Each block of 2^p samples contains every p-bit
word exactly once. This raw coding need not give the conventional
binary order.

## Releasing the signal

For any ray j with G = E − j at least 13, select a stage u and
an offset d by G modulo 11.

| Remainder | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| u | 0 | 0 | 0 | 1 | 2 | 3 | 3 | 4 | 5 | 6 | 6 |
| d | 9 | 10 | 11 | 11 | 11 | 11 | 12 | 12 | 12 | 12 | 13 |

At tick L + 10 + G − d the ray reaches E − d. Changing just
that bit produces a valid member of the traveling-wave family,
regardless of the right extension. The first 0011 at sites −2
through 1 occurs exactly 26 (8 L − 1) + 18 − u ticks later.
The rightmost-difference property also proves permanent inversion
and preservation of every larger ray coordinate.

Every digit k ≥ m + 28 + 2 L meets this condition at least m ticks
after the register origin. The bound is sufficient. Individual
digits can cross earlier.

## Replay

```sh
lake build Rule30.CompassGrowthCounterDigitsJoint
python3 -m research compass_growth_counter_digits 0 0 --digit 17 --backend python
python3 -m research compass_growth_counter_digits 0 0 --gap 2222 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_digits.py'
```

With X = Y = 0 and the initial high bit, L = 5. Digit 17 is ray
515, gap 13. The trigger occurs at site 517 on tick 17 and gives
the first detector hit at 1049. For a later example, ray −1694
crosses at tick 2228 and gives its first hit at 3260. The second
command uses a raw ray directly and makes no digit-index claim.
The replay checks every detector tick on both trajectories, the
five-bit entry window before the edit and several later moving
suffixes through the detector hit.

## Lean results

Relative to `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits`

| Results | Guarantees |
|---|---|
| [Source.rays, unit and range](../../../Rule30/CompassGrowthCounterDigits.lean) | Constructive bounded digit search and the equal one-tick register |
| [alignment and inject](../../../Rule30/CompassGrowthCounterDigitsWave.lean) | All eleven phases, entry into a certified wave |
| [Source.trigger, quiet and preserved](../../../Rule30/CompassGrowthCounterDigitsCrossing.lean) | First hit, silence without edits, exact future suffix |
| [installed, capacity and release](../../../Rule30/CompassGrowthCounterDigitsJoint.lean) | Register and arbitrarily late digit interventions on the actual joint trajectory |

The [general register theorem](../../../Rule30/TransitFrontRegister.lean)
applies to both `Source.rays` and `Source.unit`.
