# One rear test drives two counts and a repeating selector

A [conditional debit](TWIN_GATED_BUNDLE_REREAD.md) now leaves a bit
that changes the rate of another physical register on **every** later
return. The western program is fixed. The eastern input supplies the
two arbitrary counts and already encodes the first zero decision.
All later uses of it occur on the same unmodified Rule 30 orbit.

For input `i,j`, write `b = [j ≠ 0]` and `z = 1 − b`. Assume `i ≥ b`.
The front becomes `i − b`. The rear keeps `j`. A marker next to the rear
stores `z`. Each subsequent 1,687-ray selector retains this marker,
preserves the front and advances the rear by `z` relative to a common
reference. Thus the same stock produces different rates indefinitely.

## How the count is stored

Set `B = 15498N + 634` on a square of inputs up to N. At tick 28, read
the forward and backward pulse trains at the following successive cuts.
The backward train is a property of that row. It can also be read much
later in ordinary forward time.

| Cut | Front pulses | Rear pulses |
| --- | --- | --- |
| After guard 0 | B + 62 + i − b | 16 + j + 4b |
| After the 635-ray adapter | B + 92 + i − b | 22 + j + 3b |
| After three selectors | B + 320 + i − b | 58 + j |
| After m further selectors | B + 320 + 76m + i − b | 58 + 11m + j + zm |

The adapter turns the two possible rear patterns into the same
14-trit marker with one extra trit. That trit is cold on an empty
input and hot otherwise. The common selector adds 12 rear pulses
for cold and 11 for hot, canceling the three-pulse difference after
three selectors. The 635-bit word and its two universal continuation
checks are in [Choice](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoice.lean).

With rear reference `58 + 11m`, the new rear value is `j + zm`.
With rear reference `58 + 12m`, the same raw count gives `j − bm`
until that difference goes negative. In particular, at `m = 1` the
two results relative to the second reference are `i − b, j − b`.
This is one physical operation read against two specified references.
The second reading provides a countdown, with **no saturation**. A
positive rear reaches zero after j records. The next record still
uses its original positive flag and falls below the reference.

## Where to read

The initial western background repeats every 1,687 cells from site
−1,543 leftward. The east is zero. At tick `808 + 15B`, site
`96 + 15B`, a low means underflow. At tick `824 + 15B`, site
`111 + 15B`, a high means the changed front is zero.

At return m, observe site `t − 6603 − 1687m` at tick t. Start at r = 0.

* The front ends at the first low using `t = 4828 + 15B + 1140m + 15r`.
* The rear ends at the first high using
  `t = 2^(D + 1687m) − 843 − 165m − 15r`, with `D = 18790 + 293200N`.
  Here the reference is `58 + 11m`. At the terminating index,
  the same ray 14 ticks earlier carries the original nonzero bit b.

The [replay](bobbin_relay_rail_twin_gated_bundle_choice.py) observes the front and the early
contacts directly. The exponential rear and marker dates are replaced
by inverse sweeps on the sampled tick-28 row. These sweeps do not
modify the run. A small pair with B = 787 and i = 1 gives the following
values in the [tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_choice.py).

| j | Front | Rear at m = 0, 1, 2, 3 | Stored zero |
| --- | --- | --- | --- |
| 0 | 1 | 0, 1, 2, 3 | 1 |
| 1 | 0 | 1, 1, 1, 1 | 0 |

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceShared
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_choice
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice 0 3
```

[Repetition](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRun.lean) ·
[Read schedules](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRead.lean) ·
[Common background](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceShared.lean)

The guard computes a live test of the modified front. The repeated
rear selector uses the **earlier rear flag**. Feeding a fresh test of
a changed count into another operation while keeping both values is
still open. The observations here are scheduled and do not furnish a
general halting detector.
