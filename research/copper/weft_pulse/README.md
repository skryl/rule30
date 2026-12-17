# One site and a twelve-tick delay

Watch **site 2 from tick zero**. Report whenever its current value and
its value twelve ticks earlier are both zero. There is no startup phase,
comparison with a reference clock, or programmed duration in this test.

[Weft.fixed](../../../Rule30/CopperWeftPulse.lean) covers every
[Switch](../../forward_loom/switch/README.md) tape of L raw letters, every permitted
starting packet and any continuation above the packet. The first report
is at tick 5434L+15 if the final state is A. Otherwise the test stays
quiet forever. This is one tick before the conventional four-site report.

## Why the protection works

The undisturbed clock has period 11 and avoids consecutive zeros, so
zeros twelve ticks apart are impossible on it. A complication is the
western preparation. It already creates a pair of consecutive zeros
on some silent inputs. The [reference proof](../../../Rule30/CopperWeftReference.lean)
checks all seventeen windows crossing the possible disturbance at
relative ticks −5 through −1. None has zeros at both ends.

The [gate proof](../../../Rule30/CopperWeftGate.lean) shows every negative return
stays on the reference trace forever. Every positive return agrees with
it through relative tick 14. Relative tick 3 is low, and the returning
wave changes tick 15 from high to low. The observer just sees the pair.

[Weft.monitor](../../../Rule30/CopperWeftVertical.lean) applies this to the
[disjoint comparison masks](../weft/README.md). Both equal one-pair
inputs first report at 521,679. Both mismatches remain silent. The
source family and the exponential spacing are unchanged.

```sh
lake build Rule30.CopperWeftVertical
python3 -m unittest discover -s tests -p 'test_copper_weft_pulse.py'
python3 -m research copper_weft_pulse 0 1
```

All four one-pair installations were checked by native AVX-512 replay
through tick 521,683. The shorter tests include all nine combinations
of a single raw operation with an initial state.
