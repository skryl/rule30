# A fresh rear test after simultaneous subtraction

The [repeated selector](TWIN_GATED_BUNDLE_CHOICE.md) retains its
first decision. It now feeds a **second** zero test that examines
the changed rear and drives another unbounded physical count.

## Two runs that separate the tests

Use the same front input `i = 1`, reference `B = 786`, one return
and the same commands. Only the finite initial patch differs. The
first rear test gives the same answer on the two rows.

| Initial rear | First zero | Front after subtraction | Rear after subtraction | Fresh zero | New rear on later returns |
| --- | --- | --- | --- | --- | --- |
| 1 | 0 | 0 | 0 | 1 | 0, 1, 2, 3, … |
| 2 | 0 | 0 | 1 | 0 | 0, 0, 0, 0, … |

This separates three facts. The initial flag is identical, the
modified front is identical and the new flag follows the modified
rear. No intermediate reading is required to select the branch.

The [replay](bobbin_relay_rail_twin_gated_bundle_retest.py) observes the early front and guard
directly. It computes the late contact, reset and repeated additions
by inverse sweeps of the ordinary row at tick 28. Those samples have
exact forward dates, given below. The optional `force` argument
changes one bit on a diagnostic copy. Neither input row is edited
during ordinary execution.

## Operation and limits

Write `b = [j ≠ 0]`. Assume `b ≤ i` and `bm ≤ j`. The program sets
the return index m independently of both inputs. At that return,
the two physical counts, after subtracting fixed references, are
`i − b` and `j − bm`. The input to the new gate still contains
both counts, as well as the original rear flag. A six-ray adapter
feeds a 16-ray test and an 82-ray bridge. The resulting bit
`z = [j − bm = 0]` initializes a new register. After k repetitions
of the selector it has `11k + zk` pulses and the flag z. The reference
`11k` is independent of both inputs.

This gate **clears the tested register**. The proof retains the front
up to the retest input. It gives no two-register invariant after that
reset. The later repetitions continue to use z. A further automatic
test of both live operands in a closed loop remains open.

## Physical coordinates

For all inputs up to N, let `D = 18790 + 293200N`,
`U = D + 1791 + 1687m`. The initial row has blank eastern background
and a common 1,687-cell periodic western background. On ordinary
Rule 30 the second test occurs at

```
tick T = 2^U − (845 + 180m)
site     T − 6623 − 1687m
```

At the kth new return, test r = 0, 1, … until the first high, which
is at r = zk. Every one of these samples occurs later than T.

```
tick S = 2^(U + 1 + 1687k) − (847 + 180m + 165k + 15r)
site     S − 6707 − 1687(m + k)
```

A one-site causal test fixes k = 1, r = 0. Changing only the
contact at T to any bit v makes the later bit equal to its
complement. The formal proof relates this intervention on a copy
to the same inverse computation used by the tests. The long
physical intervals are exponential, and observation is scheduled.

[Gate and reset](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRetest.lean) ·
[Dates](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestRead.lean) ·
[One-cell test](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestCausal.lean) ·
[Shared exterior and pair](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestShared.lean) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_retest.py)

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestShared
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_retest
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest 0
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest 1
```
