# A locally erased bit decides whether a later input survives

Free site 122 in the [two-address store](FORK.md). Call it S.
Now Q, R and S are independent literal cells. With Q low the two
choices of R agree everywhere at and west of ray 118 from tick 45.
Yet **R determines whether S can be recovered at ray 214,124**.

Here a ray j is physical site j−t at tick t. Compare the two rows
that differ only at S. For either Q and every tick from 310,000 on,

* if R is low, the entire prefix through ray 214,124 is identical
* if R is high, the first differing ray is exactly 214,124.

These statements apply to the western prefix. The first erasure
never implied that the whole infinite rows had merged.

## The computed gate

On every tick 310,016 + 32k the readings at rays 30, 118 and 214,124
are Q, (NOT Q) OR R, and R AND (Q XOR S). Sixteen ticks earlier,
the third cell has the complementary value.

| Q | R | S | Ray 118 | Ray 214,124 at 310,000 + 32k | At 310,016 + 32k |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 1 | 1 | 0 |
| 0 | 0 | 1 | 1 | 1 | 0 |
| 0 | 1 | 0 | 1 | 1 | 0 |
| 0 | 1 | 1 | 1 | 0 | 1 |
| 1 | 0 | 0 | 0 | 1 | 0 |
| 1 | 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 0 | 1 | 0 | 1 |
| 1 | 1 | 1 | 1 | 1 | 0 |

With Q low the last two columns are NAND and AND of R and S.
The same run supplies both, indefinitely. All three registers obey
the [one-tick and four-tick equations](CLOCK.md) from tick 310,000.

## Consequences for later memory

Take two runs whose third answers differ. At tick 3,510,016 both
prefixes satisfy the register loading invariant. This common late
date is a convenient proof bound. No operation is performed then.

Apply the [memory response theorem](../stripe_quartet/SIGNAL.md).
At **each** rank m ≥ 2, after settlement, every window of
8 × 2^m ticks includes a write where the old target bits agree
and the new bits disagree. Those results select opposite operations
on the adjacent memory. The higher addresses can depend on the row.
One period of target changes at a known rank and relative phase
determines the computed answer.

The proof connects an actual computed gate to arbitrarily many
subsequent memory operations. It gives neither a way to request a
particular higher address during a run nor an instruction sequence
that can compute a new address and revisit a selected record.

## Reproduction and proof

The left background has bit j mod 28 of `0xc5b27e` at j ≤ 0.
Load the following integer at sites 1 through 122, low bit first,
and use zeros to the east.

```text
0x42fd60f56377f6daf2ecc4c022a0a2 + Q × 2^29 + R × 2^117 + S × 2^121
```

```sh
lake build Rule30.CouplerStripeBankGateResult
make orbit_fast
RULE30_LONG_GATE=1 python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_gate
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_gate
```

[The input proof](../../../Rule30/CouplerStripeBankGateProgram.lean)
checks every bit. Lean checks [six new runs](../../../Rule30/CouplerStripeBankGateOrbit.lean)
and reuses the other two previously verified runs to establish
[all four S comparisons](../../../Rule30/CouplerStripeBankGateCompute.lean).
The [return](../../../Rule30/CouplerStripeBankGateStable.lean)
and [first difference](../../../Rule30/CouplerStripeBankGateSelect.lean)
arguments then cover all later ticks. [Installation](../../../Rule30/CouplerStripeBankGateInstall.lean)
applies to every row with the marked western background.
[Transfer](../../../Rule30/CouplerStripeBankGateTransfer.lean)
and the [final theorems](../../../Rule30/CouplerStripeBankGateResult.lean)
connect the gate to higher writes. The [native replay](coupler_stripe_bank_gate.py)
checks finite windows independently of these proofs.
