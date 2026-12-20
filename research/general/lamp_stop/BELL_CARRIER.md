# One periodic background for an infinite Bell program

Take the [stationary Bell](BELL.md), give it any finite list of pairs,
then have it repeat a single command forever. The repeating command
can be quiet `00` or active `10`. These two options use different
phases of one western pattern. **The pattern and its phase for each
option are independent of the entire finite prefix**, even its length.
The east can be all zeros.

The three-site detector still checks every tick. Input `10` at record n
gives `001` at sites −3 through −1 exactly at tick 28n + 2. All other
ticks are quiet. This gives arbitrarily long prefixes followed by
permanent silence or a pulse train with no cutoff. The repeating
command is selected during installation.

## How the proof finds the common pattern

At a site j keep two 28-bit masks. The first records the value at j
in each phase of a 28-tick cycle. The second records the OR of sites
j and j + 1 in the same phases. Rule 30 gives the preceding column
directly. Rotate the first mask to read each next tick and XOR it
with the second mask. This gives the new first mask. Its OR with the
old first mask gives the new second mask.

[Trace](../../../Rule30/LampStopBorrowBellCarrierTrace.lean) and
[Start](../../../Rule30/LampStopBorrowBellCarrierStart.lean) prove
the column update and extract the two masks from the repeated
command. Starting at −28 and moving west, the following returns
are checked by the Lean kernel in
[Check](../../../Rule30/LampStopBorrowBellCarrierCheck.lean).

| Repeated command | Reference site | Shift after 12,994 more sites west |
| --- | ---: | ---: |
| `10` | −5,028 | Three ticks ahead |
| `00` | −5,022 | Three ticks ahead |

After 28 such shifts the pattern repeats. This proves a spatial
period of 363,832 without assuming it is minimal. The two reference
sites differ in clock phase by four ticks.
[Field](../../../Rule30/LampStopBorrowBellCarrierField.lean) proves
the shifts and the relation between the two patterns.

## Why earlier inputs cannot change the far west

Recovering a Rule 30 predecessor ordinarily needs two neighboring
bits to the east. When the output has the three consecutive bits
`010`, those two unknowns no longer matter to the predecessor farther
west. [Reset](../../../Rule30/LampStopBorrowBellCarrierReset.lean)
checks this directly. It also locates such a triple within the first
22 sites of each repeating block, at **every** phase.

That lets the proof recover one earlier row while losing at most one
block of known stock. Repeating the argument recovers the initial
exterior even if the earlier rows came from a completely different
process. [Uniform](../../../Rule30/LampStopBorrowBellCarrierUniform.lean)
proves the following for any run reaching the repeating Bell
configuration at tick 28m.

| Terminal command | Initial stock is guaranteed at and west of | Index in common stock |
| --- | ---: | ---: |
| Quiet | −5,022 − 363,832m | site − 103,958 |
| Active | −5,028 − 363,832m | site |

The bound is conservative. The replay can stop compiling the
transient once the two complete masks agree with the cycle.

## Replay

```sh
make orbit_fast hidden_tile_pin
python3 -m research.general.lamp_stop.borrow_bell_carrier 10 11 01 10 10 --visits 1900
python3 -m research.general.lamp_stop.borrow_bell_carrier 10 11 01 10 10 --active --visits 1900
python3 -m unittest tests.python.general.test_lamp_stop_borrow_bell_carrier
lake build Rule30.LampStopBorrowBellCarrierUniform
```

The [loader](borrow_bell_carrier.py) takes no run length. The
`--visits` argument only limits observation. The first example
produces hits at 2, 86 and 114. The second continues at 142 and
every 28 ticks thereafter. The result gives a reusable periodic
exterior. A computation that generates the later operands or
chooses the terminal command itself would need another construction.
