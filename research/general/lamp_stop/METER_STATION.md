# A stationary detector for repeated arithmetic

The [recurring NOR board](METER_ROLL.md) updates data and a pair of
counter bits. Its third output moves right at one site per tick. This
construction lets a listener at a **fixed location** detect OR or NAND
after arbitrarily many returns, using an identical test for both gates.

## What the listener sees

At every tick the listener checks these ten raw cells simultaneously.

| Sites | Required values, from west to east |
| --- | --- |
| 0 | 0 |
| 12 through 19 | 10011010 |
| 32 | 0 |

There is no clock input to the detector. On a positive result the
first match is exactly at the delivery tick. On a negative result
there is no match at any tick, including after the intended delivery.
The proof does not require matches on a positive input to be unique.

| Gate | Number of returns, k ≥ 0 | First possible tick for k = 0 | Permanently silent input |
| --- | ---: | ---: | --- |
| OR | 4k + 1 | 196,609 | 00 |
| NAND | 4k + 3 | 589,825 | 11 |

For a chosen number n of returns the delivery tick is T = 1 + 196,608n.
The two initial operands occupy sites 7 − T and 8 − T. The four rows for
a given gate and delay are identical everywhere else. The western
preparation is computed once from the public gate and delay using its
fixed silent reference, without either actual input.

## Why it works

Three initial sites immediately west of the earlier board are set high.
The incoming NOR then controls the data bit, the data steers arithmetic
on the next pair, and the high bit of that pair controls the final
output. [FieldRollOutput](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollOutput.lean)
proves that this output is high only on 00 after 4k + 1 returns and
only on 11 after 4k + 3 returns. Translation makes that bit arrive at
site 0. Its low value gives the requested Boolean result.

[FieldRollMarker](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollMarker.lean)
rules out every earlier match. Initially sites 12 and 32 agree on the
periodic stock. The final 192 ticks of the incoming header are a fixed
calculation. Only at delivery do the eastern conditions all hold.

On the silent reference, [FieldRollStation](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollStation.lean)
prepares a western alternating stripe whose final high at site 0
must be supplied by the actual computation. Once complete, that stripe
keeps site 0 high forever. Changing one or both operands leaves the
stripe preparation alone. The arrival then supplies a low and fires
the detector.

[FieldRollInput](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollInput.lean)
also gives an unbounded family with the exact same phases of both
periodic exteriors in both modes. Use 20k + 1 returns for OR or 20k + 11
for NAND. The finite interior grows with the selected delay.

## One-cell causal test

On either silent reference, flip the current high-order bit of the
arithmetic pair at physical site **−196,607**, one return before
delivery. This single edit forces the first event exactly 196,608
ticks later. The [counterfactual proof](../../../Rule30/LampStopBorrowToggleContactOctetFieldRollCause.lean)
uses the same ten observed sites and the original western preparation.

The edit is an experiment. Ordinary computation uses no intervention.
The delivery time is chosen during installation. The listener does
not need to know that time. An alarm for a computation whose completion
time is unknown at installation remains a separate goal.

## Replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_toggle_station or 1 0
python3 -m research.general.lamp_stop.borrow_toggle_station nand 1 1
python3 -m research.general.lamp_stop.borrow_toggle_station nand 1 1 --flip
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle_station
lake build Rule30.LampStopBorrowToggleContactOctetFieldRollCause
```

Use `--delay k` to choose a longer run and `--fixed` for the common-phase
family. The inverse strip and the forward replay use native SIMD when
available. Replay samples every tick through delivery and a short
suffix. Permanent silence is proved separately in Lean.
