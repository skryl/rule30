# A depletion event selects an instruction

A finite string starts a counter between two fixed periodic tails.
When the counter reaches zero, the word `010111000011` first appears
at sites −480 through −469. Its last bit enters a physical gate. The
result is available as a raw cell and as the next live count. In the
four-instruction version, a fresh zero test computes NOR of two selected
bits. Each true result gives a **first hit** at its own stationary
twelve-site receiver. The proofs cover all earlier ticks there.

The initial row contains the input and a periodic program. No gate
date, branch transcript or later edit is needed. A separate one-site
intervention tests causality. The ordinary run always uses the original
Rule 30 orbit.

## A full count survives an instruction

[Charged rewrites](CARRIER29_RIM_DUET_RUNNER.md) transport a marker
beside a count measured in units of 29 ticks. The
[new instruction](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerProbe.lean)
uses a live zero sensor, six writes with literals `1,p,1,q,1,1`,
one conditional charge, and a 199-ray release. Each write maps the incoming
bit `a` to `!a AND literal`. At query lag `i` with `0 ≤ i ≤ k` the three
raw outputs in order are

| Wire | Value |
| --- | --- |
| Zero sensor | `i = k` |
| After write four | `(i = k) AND NAND(p,q)` |
| After write five | `(i = k) AND (p AND q)` |

All three wires are low at every earlier query. The physical charge
uses the gate at the actual arrival, even for arbitrarily large `k`.
The returning machine is 7,333 rays farther west and 5,390 ticks later,
with count `k + (p AND q)`. In these coordinates, advancing the clock
another 1,943 ticks subtracts 67 units when the result is nonnegative.
At this later clock the instruction width matches its duration.

[Quiet recurrence](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerPerpetual.lean)
proves that the western supply is unchanged by any number of complete
quiet periods. In particular, the debit parameter changes the accounting
clock. It does not insert a physical subtraction device. If the later
clock would underflow, the earlier machine description still works.
For a repeated instruction list `u`, after `j` visits the full count
is `k + j * cost(u,true)` on that earlier clock. This continues for
every natural `j`, including after depletion.

## Selecting a bit by depletion

Let `w` have length `L` and let `K = 26 L + popcount(w)`.
For each address `i` store two successive charge bits `v(i), !v(i)`
using `p` for the stored bit and `q=1`. Each pair consumes 133 units
on the later clock. The eastern launch consists of `42 L` ones,
133 copies of `w` and `28 L` zeros. These 203 L slots supply
`3416 L + 42 L + 133 popcount(w) = 133 K` units.

The [countdown](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceFirst.lean)
retains `133 (K-j)` units after every complete pair through `j=K`.
The [onset theorem](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceBoard.lean)
places the very first alarm at `T = 1025 + 14666 K`. Changing just
the initial trigger site to its disabled value suppresses the alarm
forever. The [selection theorem](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceSelect.lean)
takes the occurrence of the first alarm as its only timing hypothesis.

| Tick | Site or state | Value |
| --- | --- | --- |
| T | −469 | 1 |
| T + 2,737 | −1,366 | complement of A |
| T + 3,310 | −1,556 | A = v(K) |
| T + 4,371 | returned count | A |
| T + 5,390 | −2,412 | complement of A |
| T + 8,700 | −3,499 | complement of A |
| T + 9,761 | returned count | 1 |

An alternating stream selects parity of the input popcount. For this
program the two charges can arrive in either order. After the second,
the lags agree again. Every subsequent pair runs on the same orbit.

## Two selected operands and a fresh NOR event

At address `i`, the four-instruction version stores
`A, B, !A, !B` where `(A,B) = v(i)`. It consumes 266 units per
quartet on the later clock and uses twice as many input slots.
The first event now occurs at `T = 1025 + 29332 K`.
The [gate proof](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadGate.lean)
shows that the first two charges leave the live count `A+B`.
The next zero sensor uses this count. In particular, the two
operands need no precomputed NOR literal.

| Tick | Site | Value |
| --- | --- | --- |
| T + 3,310 | −1,556 | A |
| T + 8,127 | −3,309 | NOR(A,B) |
| T + 8,700 + 29 A | −3,499 + 29 A | B |
| T + 10,780 | −4,355 | NOR(A,B), last bit of the new receiver |
| T + 14,090 | −5,442 | NOR(A,B), after another five writes |

The second and third rows are different taps. The second row uses
an early query of the second marker. Its input count is A, so its
enabled value is `!A AND !B`. The third row follows the marker all the
way to its own arrival.

The [continuation](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadNext.lean)
works at every subsequent address `K+j`. For the three NOR outputs,
add `21618 j` to the tick and subtract `7714 j` from the site in the
table. In the separate diagnostic, reversing the single high bit at
−4,355 and tick T + 10,780 changes the recovered count from
`2 + 2j` to `1 + 2j` at every subsequent quartet boundary.

[Fresh receivers](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadReceivers.lean)
strengthens the middle NOR observation. For every `j`, the twelve
sites ending at `−4355 − 7714 j` see their first alarm at
`T + 21618 j + 10780` exactly when the selected operands are both
zero. On the disabled trajectory no such receiver ever fires. On
a false NOR with an active launch the proof rules out the specified
hit. Arbitrarily late noise at that site remains possible.

The [three arrival choices](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadChoice.lean)
also cover positive sums. Write `k = A + B`. Add `29 k` to both the
receiver position and the observation tick above. This displaced
receiver sees its own first occurrence at that tick. At every smaller
scheduled offset the raw gate is low. For instance, the repeating
records `00, 11, 10, 01` with empty input give the following first hits.

| Address | Sum | Sites | First tick |
| --- | --- | --- | --- |
| 0 | 0 | −4,366 through −4,355 | 11,805 |
| 1 | 2 | −12,022 through −12,011 | 33,481 |
| 2 | 1 | −19,765 through −19,754 | 55,070 |
| 3 | 1 | −27,479 through −27,468 | 76,688 |

[Execution after the selected pulse](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadDrive.lean)
starts from the actual time of this receiver. The last two charges
are `!A, !B`. If `A = 0`, flipping only the rightmost bit of the pulse
in a separate diagnostic suppresses the first of those charges and
changes the recovered count at every later quartet boundary. This
includes the positive branch `A = 0, B = 1`.

## Fixed backgrounds and scope

For a program period `d`, the raw western tail has a period of
`425314 d` for pairs and `850628 d` for quartets, starting at −2.
The eastern period is 35. The period bounds follow from returning
the full western stock across 29 silent traversals of a program cycle.
For [pairs](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceBit.lean)
and [quartets](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadPeriod.lean),
one raw western bit depends only on the program entry at its own
address and a bounded residue. Arbitrary streams are allowed in the
transport lemmas. Only a fixed periodic choice, or a separately
justified finite variation of it, provides the intended background.

Each receiver sees a local word. Observing a list of different receivers
at computed dates still requires an external reader. There is no proved
halt detector for an arbitrary machine here. The program addresses
advance in order, and after each group the total charge is fixed.
The intervening count controls the next gate, but there is no general
data-dependent rewrite of the unbounded instruction stream. Universality
and stronger prediction lower bounds remain open.

## Reproduction

The [physical replay](carrier29_rim_duet_balance.py) constructs the
periodic tails from literal Q strips and runs the native orbit sampler.
The [tests](../../../tests/python/general/test_lamp_stop_carrier29_rim_duet_balance.py)
compare the literal loads with inverse preloads, check the stationary
first alarm, and verify the moving gates and causal diagnostics.

```sh
lake build Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadDrive
python -m unittest discover -s tests/python/general -p 'test_lamp_stop_carrier29_rim_duet_balance.py'
```
