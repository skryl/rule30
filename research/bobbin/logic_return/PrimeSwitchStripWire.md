# Two computing registers and a remote write

The [eight-tick register](PrimeSwitchStripTrain.md) can operate
indefinitely on a fixed periodic background. A second register can
compute while an incoming bit crosses an arbitrarily long interval.
When the bit arrives, a local Rule 30 update combines it with the
receiver's computed data.

## A register with no endpoint

Use `0001` repeated to the west, ending in a high at site −1,
and blanks to the east. Place an eleven-bit register at site 0,
followed by any payload. The register words are

| Enable | Data 0 | Data 1 |
|---|---|---|
| 0 | `00101100101` | `00101101011` |
| 1 | `00001011101` | `00001011111` |

Every eight ticks the register moves four sites west. Ten bits
reappear in the new position. Data bit 9 flips when enabled.
At the next two positions, the register writes a pair from its
**previous** data. Write `E` for enable and `B` for that data.
The new cells are `E AND B` and `(NOT E) AND B`. One ordinary
tick later their left site holds `NOT B`. The new data bit
controls the next such write.

The word following the register grows by twelve cells on each
pass. At any given pass its contents alone distinguish all initial
payloads of the same length for a fixed initial register.

* [Train.streaming](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainWind.lean)
  proves the complete two-sided row at every pass.
  [Train.puts, space and retains](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainRoute.lean)
  prove the output routing and preservation of information.
* [Train.feed, readback and distinctStore](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainDelivery.lean)
  give the physical coordinates. The register itself uses only two
  logical bits. Its protected prefix prevents the growing word
  from changing those bits during this operation.

## Sending a bit into another register

Put the sender at site 0, one high after it and then `n` carrier
units of twelve cells each. A unit is `000100010001`. Install the
receiver at site `12(n+1)` and put any other payload after it.
The sender and receiver move west four sites per pass. At the same
time, the sender's initial data `S` moves east eight sites per pass
on the right edge of its light cone.

The receiver completes `n` independent updates. Let `E` be its
enable bit and `B` its then current data. At tick `T=8(n+1)`,
the four sites starting at `T+9` hold

```
S XOR E     0     E AND B     (NOT E) AND B
```

The input at the data site is replaced, and the previous data
remains in the two output cells. The **entire** word from the
first output cell to the east is exactly what the receiver would
have produced without the arriving signal. At tick `T+1`, sites
`T+10` and `T+11` contain

```
S XOR (E AND NOT B)     B
```

[Train.contactStore](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainSignal.lean)
and [Train.receiver and arrivalWire](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainWire.lean)
prove the approach and the unchanged storage.
[Train.cross and exchange](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainImpact.lean)
prove the collision and the next write.

## Three independent input cells

A second layout starts with the sender enabled and gives the
receiver three extra passes to load its two independent pins.
Use this patch at site 0, with `m ≥ 0`.

```
000010111 S 11   (000100010001 repeated m+3 times)   !E 111100 !D 0010   payload
```

The sender bit is at 9. The low enable and data pins are at
`12(m+4)` and seven sites farther east. At tick `8m+33` the
two sites beginning at `8m+42` give the following results.

| Update count m after loading | First site | Second site |
|---|---|---|
| Even | S XOR (E AND NOT D) | D |
| Odd | S XOR (E AND D) | D XOR E |

[Train.prepared, fired, three and nonlinear](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripTrainThree.lean)
prove both cases. The compiler needs only the spacing and the three
input bits. It supplies no computed intermediate values.

The sender continues operating after contact. This result covers
one receiving register and one collision. Another step toward
universality would be to restore the receiving format or pass the
new decision to a fresh independent destination. The selected
collision time follows from the initial separation.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_wire 63
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_wire.py)
checks each eight-tick row, the output readbacks and the collision
against ordinary Rule 30. With `m=63`, AVX-512 gave `00, 01, 01,
10, 10, 11, 11, 00` at tick 537 in increasing binary order of
`S,E,D`. It checked the sender through tick 792.
[Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_wire.py)
include both parities, short payloads and independent single-cell
variations.
