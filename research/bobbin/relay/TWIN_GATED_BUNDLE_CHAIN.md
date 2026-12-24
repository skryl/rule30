# A second live debit, with the two counts retained

The [selector construction](TWIN_GATED_BUNDLE_CHOICE.md) can debit both
unary registers when the rear is positive. This experiment feeds both
resulting counts back into the same test. It uses one ordinary forward
Rule 30 orbit. There are no cell changes after launch.

## Direct replay

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain 0 1
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain 1 1
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain
```

Both 38,457-cell patches have the same 1,687-cell western period and a
zero eastern background. The front starts at one. The rear starts at
one or two. Backend AVX-512 produced the following direct samples.
The Python backend checks the first input independently in the tests.

| Sample | Tick | Site | Rear starts at one | Rear starts at two |
|---|---:|---:|---:|---:|
| First debit allowed | 15,313 | 36,397 | 1 | 1 |
| Front zero after debit | 15,329 | 36,412 | 1 | 1 |
| First rear sign at the moving front | 15,333 | 36,418 | 1 | 1 |
| Second debit allowed | 30,178 | 29,466 | 1 | 0 |
| Second rear sign at its early control | 0 | 279 | 0 | 1 |

The second rear sign also appears at the moving front. Its zero is
sampled at tick 30,198, site 29,487 on the first input. Its one is
sampled at tick 30,183, site 29,472 on the second input.

After the first debit the two register pairs are (0,0) and (0,1).
Only the second attempts to overdraw the front. The debit wire is low
on that attempt. With two extra stages, the first input reaches the
third debit at tick 47,758, site 47,046. It stays high. The second
input has already overdrawn on its second debit.

## Encoding and schedule

Each extension adds four selector records after the adapter, one
2,619-ray HOLD record, three 3,493-ray Turn records and the next input
interface. The initial patch grows by 21,796 cells. The encoder uses
the same 2,743 inverse scans per extension, including the 28-tick
reference phase. It never asks which branch to take. The inverse scans
are part of encoding only. Every reported bit comes from forward
evolution.

For depth K, front bias B and stage r from zero through K, the debit
sample is at

```text
t = 808 + 15 B + 2715 K + 14865 r
x = t - 712 + 21796 (K-r)
```

The local rear contact for this stage is earlier, at tick 2715(K−r),
site 279 + 24511(K−r). These contacts occur in **reverse** stage
order. The debit samples and returned signs occur in forward order.
The front can also be measured against a reference one pulse shorter
per stage. In those units its value is i + max(r−j,0) for initial
pair (i,j). This gives a nonnegative representation even after a failed
debit. The guard only has its stated meaning after an allowed debit.

The replays above are finite evidence. The depth is chosen at launch.
This is a comparison circuit with a prepared number of tests. It
does not establish a continuing loop from one fixed patch or an
unbounded halt detector for a universal program.
