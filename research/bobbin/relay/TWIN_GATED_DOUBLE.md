# A rear zero test that keeps both counts

A 407-ray transfer lets a rear count `j` select a conditional subtraction
from a front count `i`. Both counts can be arbitrary nonnegative integers.
The rear terminal survives the transfer, so there is a way to read the
entire rear value as well as the decision bit. The conditional arithmetic
and the next zero test run on one ordinary Rule 30 orbit.

[Launch and exact operands](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleScale.lean) ·
[Read schedules](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleRead.lean) ·
[Debit tests](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleTest.lean) ·
[Replay](bobbin_relay_rail_twin_gated_double.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_double.py)

## Two independent operands

For any `0 ≤ i,j ≤ N` set `B = 15498N+67`. The
[encoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleSource.lean)
uses an eastern finite patch. It takes `50(i+j)` initial records and
`41(2N−i−j)` return records. The number of finite inverse scans is
`15(2460N+10−80i−81j)+28`. Every input uses the same western command
stream. A repeating command gives a period-1,958 background. The eastern
background is blank.

At tick 28, the input cut has front `B+i` and rear `j`. The transfer
replaces the old front marker with `b = [j ≠ 0]`. The
[stem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDouble.lean)
forces the initial cell at site 279 to equal this bit. The initial cell
at 278 is low and becomes its complement on tick one. A
[shared 277-ray wire](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleWire.lean)
and the common stock occupy all sites west of 278. The bit is already
encoded in the input. No external test or edit occurs during the run.

| Cut | Tick | Front | Rear | Front marker |
| --- | ---: | ---: | ---: | --- |
| Input | 28 | B+i | j | Old |
| Transfer | 28 | B+i+19 | j+4 | b |
| First read | 313 | B+i | j+23 | b |
| Logical launch | 313+15B | i | j+23+B | b |

The two tick-28 cuts are 407 rays apart. The
[forward paths](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoublePath.lean)
and [rear paths](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleRear.lean)
cover both branches including empty trains. The
[delay theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleHold.lean)
moves pulses from front to rear while restoring the entire command stock.
The [joint invariant](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoublePass.lean)
therefore describes a single cut in a single run.

## What can be read

All front and rear samples in `Exact.shared` use one ordinary Rule 30 cell
at site `tick+1`. Their dates depend on N and the sample index r alone.

* For the front, sample at `313+15B+15r`. The first low has index i.
* For the rear, take `d = 1707+293200N` and sample at
  `2^(d+15r)−15r−44`. The first high has index j.

The rear schedule is exponentially slow. The replay instead takes a
finite prefix at logical launch and applies inverse scans to it. Both
possible rear terminals have a high bit at offset 11, where a pulse has a
low bit. Reading this offset after skipping the known displacement recovers
j. Lean proves the forward schedule using the inverse trace at tick 313
and the finite-prefix period bound. The replay checks the inverse
interpretation and does not run to the exponential dates.

## Subtract and test again

Choose [command 10](TWIN_GATED_RUN.md) followed by repeating 11.
At visit k the debit sample is the cell at tick `1663+15B+1365k`,
site `15B−294−593k`. At k = 0 it is low exactly when i = 0 and
j is positive. Otherwise the front becomes `i−b`, its marker becomes
one and the next debit is low exactly when that modified value is zero.
These samples take one cell per visit with no inverse computation.
With a repeating 00 continuation the modified front instead stays
available on every subsequent visit.

For a small replay, use the two-input family with front 221, rear zero
or one and B = 220. Both first debits at (4963, 3006) are high.
At (6328, 2413) only the positive rear case gives a low.

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_double 0
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_double 1
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_double
```

The rear value survives at the transfer and launch cuts. Its presence
at each later arithmetic cut remains unproved. Observing an earlier
cut, even by a later forward sample, does not provide the controller
with a reusable second register. A closed loop that preserves both
values through repeated decisions remains open.
