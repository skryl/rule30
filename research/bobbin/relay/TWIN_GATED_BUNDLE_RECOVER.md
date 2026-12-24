# Both pulse trains regenerate after the retest

The [fresh rear test](TWIN_GATED_BUNDLE_RETEST.md) resets the tested
register and places its flag z at the next selector. The same alignment
also provides a fresh **front** with count zero. The first 12 rays of the
selector recover a known seven-tick pulse prefix from the new marker.
The remaining 1,675 rays complete the ordinary front trajectory. The
same stock can then be used indefinitely.

Let m denote the retest index, k the number of selectors after the retest,
and `w = 57 + 12m`. At **tick 9** of the original shifted Rule 30 row,
every return with `76k ≥ w` has these raw counts.

| Quantity | Value |
| --- | --- |
| Front | 76k − w |
| Rear | 11k + zk + w |
| Rear marker | z |
| Unused tape | Same repeating 1,687-ray selector |

For the compact pair with m = 1, the [replay](bobbin_relay_rail_twin_gated_bundle_retest_recover.py)
gives these values on the two unmodified initial rows.

| k | Front | Rear for initial j = 1 | Rear for initial j = 2 |
| --- | --- | --- | --- |
| 1 | 7 | 81 | 80 |
| 2 | 83 | 93 | 91 |
| 3 | 159 | 105 | 102 |
| 4 | 235 | 117 | 113 |

On the ray at site `t − 6707 − 1687(m + k)`, sample at `t = 9 + 15r`
until the first low. This gives the front value. The tests check the
first low, observe one full unused selector and use inverse sweeps
of the tick-nine frame to check the rear value and stored flag.

The tick-nine frame and the later retest observation are two descriptions
of one orbit. The forward samples of the regenerated front are independent
of z. The causal test for the new rear still needs the exponential dates
of the retest. There is no signal traveling backward in physical time.

Both old values are cleared at this interface. The new values are generated
according to k and the single flag z. A closed loop that keeps arbitrary
old logical data through the next choice remains open.

[Selector re-entry](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestRecover.lean) ·
[Tick-nine invariant](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestTogether.lean) ·
[Replay tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_retest_recover.py)

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestTogether
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_retest_recover
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest_recover 0
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest_recover 1
```
