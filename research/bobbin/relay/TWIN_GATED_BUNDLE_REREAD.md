# Testing the changed count while keeping both registers

This extends the [two-count debit](TWIN_GATED_BUNDLE.md) with a live
[guard](TWIN_GUARD.md). A third 3,493-ray turn record produces a
180-trit guaranteed rear marker. This is enough for the transfer,
the speed record and a subsequent 195-ray guard.

Let `b = [j ≠ 0]`. On any legal input let `k = i − b`, and let
`z = [k = 0]`. For every square `0 ≤ i,j ≤ N`, the displacement
`B = 15498N + 634` works for every input. Each guard command has a
literal operand `c`. Use `t = 823 + 15B` for the modified cut.

| Tick | Site | Ordinary Rule 30 signal |
| --- | --- | --- |
| t − 15 | t − 727 | Low exactly on underflow |
| t | t − 712 | High exactly when k is positive |
| t + 1 | t − 712 | z |
| t + 2 | t − 713 and t − 712 | Two copies of z |
| t + 2 | t − 714 | c |
| t + 3 | t − 713 | z XOR c |

The active guard computes with the updated count. At `t + 135` the
same orientation carries both unbounded counts again. The front
marker has been set to `c`. The rear has its original `j` pulses,
a known padding of `B + 65 + (13 if j = 0 else 17)` pulses, then
one of four certified terminal patterns. The front accepts every
legal continuation on the usual 1,958-ray command stock.

## Reading the return

Observe site `s − 907` at tick `s`. The front is high until its
first low at index `k` when `s = t + 135 + 15r`. To read the rear,
use the following shared schedule.

```text
D = 13094 + 293200 N
w = 251 if r = 0, otherwise 304 + 7c
s = 2^(D + 15r) − (w − 27 + 15r)
```

The first high is at index `j`. These dates are exponential. The
[replay](bobbin_relay_rail_twin_gated_bundle_reread.py) evaluates the
corresponding inverse trace on the actual row at `t + 135`. It
uses direct forward samples for the debit, the two front readings,
the physical zero test, its copies and the XOR.

A smaller pair has `i = 1, j ∈ {0,1}, B = 787`. In the original
shifted coordinates, tick 12,629 at site 11,916 equals `j` and
tick 12,631 at site 11,915 equals `j XOR c`. Tick 12,763 starts
the return read. Both full values are still recoverable.

## Scope

The [joint return](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleWideAction.lean)
and [shared schedule](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleWideRead.lean)
hold for any western continuation. The [program case](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleWideCommon.lean)
gives an input-independent periodic exterior for a periodic program.
All operations are autonomous. The XOR is a visible result. The
program bit `c` supplies the next front marker. Routing the computed
bit into a choice of subsequent two-register operations remains open.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideCommon
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_reread
```
