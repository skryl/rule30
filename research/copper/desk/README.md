# Two literal comparisons in one fixed Rule 30 gate

[DeskResult](../../../Rule30/CopperDeskResult.lean) proves that for every positive
station index `k`, a 16-cell patch on the Flare clock compares two two-bit
words `ac` and `bd`. Site 2 first shows a vertical `00` ending at
`50 + 572 k + 11 c` on equality. Otherwise the same site follows its original
11-tick clock forever. Arbitrary initial data east of the patch plus 42 guard
cells cannot change either conclusion.

The complete input wiring is independent of the answer. Put `B = 9 + 286 k`.
On bare Flare, XOR the fixed low-bit-first mask `10571` into sites
`B+6 … B+21`. Each high operand bit additionally toggles just the sites in
its own row.

| Operand bit | Offsets from B |
| --- | --- |
| a | 11 |
| b | 14, 15 |
| c | 18, 20 |
| d | 17, 21 |

The theorem `literal` proves that every site depends on at most one input
bit. All sixteen combinations use identical geometry. This avoids using
the operand values as station addresses as in [Loom](../loom_lace/README.md).

## What the orbit does

[Read](../../../Rule30/CopperDeskRead.lean) gives three raw cell values.

| Tick | Offset from B | Value |
| --- | --- | --- |
| 1 | 18 | c XOR d |
| 5 | 13 | a XOR b |
| 21 | 13 | (a = b) AND (c = d) |

A mismatch in `ab` closes a permanent [shield](../../../Rule30/CopperDeskShield.lean)
by tick 7. Both `00` and `11` in `ab` allow the other pair to decide. All
rejections close the shield by tick 22. Equality launches a westbound
[wave](../../../Rule30/CopperDeskWave.lean) at tick 33 for `cd = 00` or tick 44
for `cd = 11`. The [receiver](../../../Rule30/CopperDeskClock.lean) looks only at
the current and previous values of site 2, starting from initialization.

A separate **diagnostic copy** flips the first raw mismatch bit immediately
after tick 1. An `ab` mismatch still locks by tick 7. Given `a = b`,
the edit reverses the alarm for `cd = 01, 10, 11`. For `cd = 00` both copies
report. This test shows causal sensitivity and also its limit. The ordinary
detector has no edits.

## Scope and replay

`Pad.correct` equates this physical alarm with eventual exhaustion of the
five-rule [Bobbin Lace source](../../../Rule30/BobbinLaceWrite.lean) loaded with
`[(a,b),(c,d)]`. Desk recognizes the same finite family directly. It does
not simulate source steps or pass a later independent signal through a
sequence of reusable comparators. Both comparisons start concurrently.
A chain for arbitrarily many independent pairs remains open.

```sh
lake build Rule30.CopperDeskResult
python3 -m unittest discover -s tests -p 'test_copper_desk.py'
python3 -m research copper_desk 10 11
```

The example is quiet. Its diagnostic copy first reports at tick 644.
The tests replay all 16 ordinary and edited runs in Python at station 1,
and at stations 1 through 3 using the native runner when available. Their
finite windows check the implementation. The Lean clock and shield proofs
supply the all-time claims.
