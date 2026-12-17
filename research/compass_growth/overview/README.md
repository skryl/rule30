# A transfer loop whose total keeps growing

Choose **any two natural numbers X and Y**. A single Rule 30 orbit
transfers units from X to Y until X is empty, reverses the flow,
then adds units to X while Y stays empty. This repeats indefinitely.
Every unit move and every unit of growth takes one tick. Reversals
can take longer and preserve both balances.

The [earlier transfer loop](../../watch_head/split/README.md) conserves the total.
Here the total never decreases and eventually exceeds any bound.
Both balances return to zero infinitely often, and the difference
takes arbitrarily large values in each direction. A bit written at
one turn determines whether a physical scan stops or continues at
the next entry. The return also writes the direction at a new tap,
which becomes the starting tap for the next round.

**The order of operations is fixed.** The two balances share a
countdown and a clock. The observer identifies the command rows,
including gaps between legs. Independent instructions, a controller
that can choose another program and an autonomous halt detector
remain open.

## Example

```sh
python3 -m research compass_growth 2 1 --rounds 3
python3 -m research compass_growth 2 1 --flip 0
python3 -m research compass_growth 2 1 --suppress 0
```

A ray r at tick t is physical site r+t. These are selected
observations from the first command. The closing ray is the one
that will supply the direction of the following leg.

| Tick | Level | X | Y | Operation | Closing ray | Direction | Close flag |
| ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 0 | 0 | 2 | 1 | Transfer X to Y | −6 | 1 | 0 |
| 2 | 0 | 0 | 3 | Turn | −6 | 1 | 1 |
| 31 | 0 | 0 | 3 | Transfer Y to X | −12 | 0 | 0 |
| 34 | 0 | 3 | 0 | Add one to X | −12 | 0 | 0 |
| 37 | 0 | 6 | 0 | Advance one level | −12 | 0 | 1 |
| 95 | 1 | 6 | 0 | Transfer X to Y | −12 | 1 | 0 |
| 101 | 1 | 0 | 6 | Turn | −12 | 1 | 1 |
| 165 | 1 | 6 | 0 | Advance with no growth | −13 | 0 | 1 |
| 287 | 2 | 6 | 0 | Transfer X to Y | −13 | 1 | 0 |
| 671 | 3 | 10 | 0 | Transfer X to Y | −21 | 1 | 0 |

At tick 31, ray −6 contains the zero written at tick 3. At tick 34
the zero test at ray −4 is high, ending transfers from Y. The test
at ray −10 is still low, so three more unit additions fit before
the next turn. At tick 165 both return tests are high together.
The following tick writes both directions on neighboring rays.

## Clock and geometry

Use the [nearest-one train](../../watch_head/contact/README.md) from one high
cell on blank backgrounds. In the moving frame its update is

```text
H(x)[r] = x[r] XOR (x[r+1] OR x[r+2]).
```

At reference time 2^k, let D(k) be the distance from the source
ray to the nearest one strictly below it. The distances increase
strictly and satisfy k < D(k) < 2·2^k. Use the [Tally](../../compass/tally/README.md)
unary marker, with a new choice of launch times.

Let N be the initial total. Find the first i ≥ 5 with
⌊(D(i)−3)/2⌋ ≥ N. Index 2N+5 always suffices. At level j set

```text
P_j = 2^(i+j)                   r_j = N − D(i+j)
C_j = floor((D(i+j)−3)/2)       d   = C_0 − N
S_j = C_j − d                    a   = d + 1
```

The instantaneous age s counts ticks since the selected launch.
An outgoing leg has reference time 3P_j+s. A returning leg has
reference time 4P_j+s. The following outgoing leg starts at
6P_j+a because P_(j+1) = 2P_j. Each full leg begins at age a.
The first leg begins partway through, at age a+Y.

| Leg | Ages | X | Y |
| --- | --- | --- | --- |
| Outgoing | a through C_j+1 | C_j+1−s | s−a |
| Returning | a through C_j+1 | s−a | C_j+1−s |
| Growing | C_j+1 through C_(j+1)+1 | s−a | 0 |

The last returning age and the first growing age describe one
decision. The number of growth ticks is C_(j+1)−C_j. It can be
zero. Since C_j+1 < P_j, the two selected writes finish in time.
The return period doubles across levels and every valid age of
every later level occurs on this orbit.

At a level boundary all S_j units can be in X, then all can be
in Y on the same level. The bound j ≤ 2S_j + 2d + 4 forces S_j
to grow without bound. Thus infinitely many levels have a positive
growth interval.

## What the cells do

During the countdown to a tap r, the two leading ones of the
marker are at N−2s and N−2s+1. The gap down to r is blank. The
direction is a literal bit Q at r. Until the test finishes,
r+2 equals the OR of the bits at r+1 and r+2. It is high exactly
on the final test. The next tick writes Q XOR that flag to r.
During a positive countdown Q also selects whether to complement
the adjacent cell r−1.

* On the outgoing leg, r_j is 1. Its flag tests X for zero. The
  final write is 0. This same ray supplies the 0 on the return.
* On the return, r_j tests Y for zero. The scan passes that tap
  and r_(j+1), then stops at r_(j+2). Ray r_(j+1) holds 0 and
  its flag tests X against S_(j+1). Each remaining return tick
  after Y empties adds exactly one to X. The closing write of
  1 at r_(j+1) starts the next outgoing leg.

These are consecutive visits to the respective direction taps.
The first two launches are multiples 3 and 4 of P_j. The second
and third are multiples 2 and 3 of P_(j+1). The unitriangular
return law transmits either bit through the intervening evolution,
even with arbitrary data below the written site.

## Two separate interventions

The ordinary trajectory uses neither edit.

* `--flip 0` changes the completed direction at tick 3, site −3.
  At tick 31 the ordinary scan goes 14 rays down before it stops.
  The changed one stops after 7. The adjacent XOR at the earlier
  tap also changes. An odd turn number tests the handoff in the
  other direction. An edited row need not remain an encoded state.
* `--suppress 0` raises the flag ray at tick 0, site −4.
  At tick 2, rays −6 through −4 are `111` ordinarily and `100`
  in the edited run. Both targets hold 1 just before the write.
  The ordinary target becomes 0 and the edited one stays 1.
  The seven-site calculation works for either distance parity
  whenever the leg includes two tests before closure.

## Encoding and reading

Write X and Y low bit first, with a leading 1 on every bit of X
and a single 0 separator. Prepare the reference orbit to time
T = 3P_0+a+Y, taking the occupied interval in ray coordinates
and translating its rightmost cell to N. The finite patch covers
[N−2T, N] with blank tails. No later level or requested execution
length enters the preparation.

The reader takes a single row in the moving frame and a sufficient
precision w ≥ i+j+3. It uses only rays between −D(w−1) and D(w−1).
The rightmost one gives N. Starting there, w calibrated taps recover
the current reference time modulo 2^w. This is the complete time
since 3P_j ≤ T < 6P_j < 2^w. Find the first level with T < 6P_j.
The outgoing part satisfies T < 4P_j. Subtract its launch time or
the returning launch time to recover s, then read the balances from
the table. The observation radius can grow and the theorem concerns
the indicated command rows. It gives no all-ticks local alarm.

## Verification

```sh
lake build Rule30.CompassGrowthLoop
python3 -m unittest discover -s tests -p test_compass_growth.py
```

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Growth`.

| Modules | Main results |
| --- | --- |
| [Layout](../../../Rule30/CompassGrowth.lean) and [steps](../../../Rule30/CompassGrowthStep.lean) | `Deck.step`, `command_step`, `trajectory`, `unbounded` |
| [Gates](../../../Rule30/CompassGrowthGate.lean) and [growth](../../../Rule30/CompassGrowthBridge.lean) | `Deck.zero`, `grow`, `increment`, `joined` |
| [Handoffs](../../../Rule30/CompassGrowthHandoff.lean) and [flag edit](../../../Rule30/CompassGrowthWire.lean) | `Deck.returned`, `transmit`, `edited`, `deeper_stop`, `suppress` |
| [Input](../../../Rule30/CompassGrowthSeed.lean), [reader](../../../Rule30/CompassGrowthRead.lean) and [loop](../../../Rule30/CompassGrowthLoop.lean) | `installed`, `prepare`, `decoded`, `loop`, `signal`, `visited`, `more` |

The [replay](compass_growth.py) checks physical windows on a single
light cone. The [tests](../../../tests/python/compass_growth/test_compass_growth.py) also compare
whole rows and both intervention types. An AVX-512 replay of ten
rounds from (2,1) checked 253 decisions through tick 98,207, with
20 separate write edits and 20 early flag edits. These finite checks
supplement the general proofs.
