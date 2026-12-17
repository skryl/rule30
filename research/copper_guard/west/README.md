# The same receiver with a westbound input

At site zero test `00111` at every tick. The [packet
carrier](../carrier/README.md) brings a stream from the west.
On a different preparation a single bit arrives from the **east**
over any distance d ≥ 2. A high gives a unique occurrence beginning
at d−2. A low stays silent forever, **for every eastern continuation**.

The input is on site d at initialization. This demonstrates a
westbound delivery mechanism. The travel distance already determines
the only possible date. A live queue must still supply a genuine
signal at runtime and avoid earlier reports. The alternating left
tail of this experiment has a [computable observation bound](../../project/proof_plan/README.md).

## Preparation and motion

| Site i | Cell |
| --- | --- |
| i < −d−2 | One at odd sites, zero at even sites |
| −d−2 | One |
| −d−1 through d−1 | Zero |
| d | Input |
| i > d | Unrestricted |

A single ordinary step replaces d by d−1 and preserves the bit
on the moving eastern boundary. This follows from the Rule 30
equation alone. After d ticks site zero holds the input. Earlier
readings were all zero. There is no clocking signal to distribute
and no dependence on what follows the input.

At arrival the sites through −3 form a stationary alternating
stripe ending in one. Sites −2 and −1 read 10. The next two samples
at zero are high if the incoming bit is high. With a low, these
samples cannot both be high. For all subsequent ticks the three
sites −2 through zero cannot enter 110, the only local state that
could begin another `00111` under this held neighbor.

A diagnostic copy may replace the bit on site d−t at **any**
tick 0 ≤ t ≤ d before that tick is observed. Its new value alone
determines the whole alarm outcome. None of these changes are
needed on the positive run.

[Gap](../../../Rule30/CopperGuardCarrierGap.lean) proves the moving invariant.
[West](../../../Rule30/CopperGuardCarrierWest.lean) checks every ordinary
tick. [Relay](../../../Rule30/CopperGuardCarrierRelay.lean) proves the
single-cell comparison including the prehistory.

```sh
lake build Rule30.CopperGuardCarrierRelay
make orbit_fast
python3 -m research copper_guard_carrier_west
python3 -m unittest discover -s tests -p 'test_copper_guard_carrier_west.py'
```
