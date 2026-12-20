# One input sets the clock and supplies an operand

Use two independently chosen nonnegative integers x and N. Install the
following ordinary five-appendant binary word, with no clock script.

```text
(01000)^x   00100   (00010 00100)^N   0000
```

Each 1 is read at its absolute position modulo five. The sequence of
high positions is therefore `1^x 2 (32)^N`. The trailing zeros put the
next write at position 4. A sweep consumes all bits present at its
start. The following table gives the bit at the front of the actual
binary queue after a stated number of sweeps, with all arithmetic in
the final column modulo five. Both x and z are unrestricted.

| N | Idle sweeps | Read after sweep | Front bit is high iff |
|---|---:|---:|---|
| 5z + 2 | 0 | 4 | x + z + 3 = 0 |
| 25z + 10 | 1 | 5 | x + 1 = 0 |
| 125z + 100 | 4 | 8 | x + 2z = 0 |

[Input](../../../Rule30/BobbinLogicTailResonanceInput.lean) checks all
three families in Lean. The binary [replay](bobbin_logic_return_tail_resonance.py)
executes the unmodified appendants. For x = 3 and N = 225, z = 1
in the third row. Sweep 8 ends after 9,673 commands with a high at
the front. With x = 4 and the same N the front bit is low there.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_resonance 3 225
python -m unittest tests/python/bobbin/test_bobbin_logic_return_tail_resonance.py
```

## A write that affects the next command

At write position 4 each high at residue 1 rewrites as 1. The nearby
marker follows the cycle `2 → 0 → 4 → 12`, adding a fresh 1 every
third sweep. During each idle sweep the independent data at the right
restores write position 4 too. Each 3 in those data advances the
cursor by one. At the first change, an advance of two puts it at 1.
This causes the accumulated 1s to turn into 3s. On the next sweep all
those 3s disappear, shifting the write cursor by the stored count
modulo five before the next marker writes. One more sweep makes the
result a front bit. This is the mechanism in
[Hold](../../../Rule30/BobbinLogicTailResonanceHold.lean) and
[Feedback](../../../Rule30/BobbinLogicTailResonanceFeedback.lean).

[Add](../../../Rule30/BobbinLogicTailResonanceAdd.lean) handles any
suffix C repeated 5z + r times. Suppose one C preserves the cursor for
t sweeps. Let d be its next advance, and g the length of its next high
output modulo five. When r·d = 2, this circuit reads x + gz plus a
fixed offset. The factor g appears because a group of five copies
covers all five cyclic translations of that output. Exactly one copy
of each position becomes a 3. The offset includes the marker, the
number of additions during the wait and the remaining r copies.

## An unbounded lower bound on the waiting time

[Resonance](../../../Rule30/BobbinLogicTailResonance.lean) proves
that 25 copies of **any** word preserve an arbitrary three-position
cursor history. In groups of five the first sweep is automatically
neutral. A nonzero advance from one copy makes the combined output
balanced over the five residues. Its 3s and 4s occur equally often,
so its next output length is divisible by five. A zero advance from
one copy instead leaves five identical output words. Either route
ensures three neutral sweeps for 25 copies.

[Order](../../../Rule30/BobbinLogicTailResonanceOrder.lean) iterates
this argument. If N is divisible by 5^k, the first floor(3k/2)
sweeps cannot change the clock. For N = 5^k and k from 0 through 8,
direct replay gave 0, 1, 4, 5, 7, 8, 11, 12 and 14 idle sweeps.
Whether a change must eventually occur for **every** k is open.

These are source computations. The command dates vary with the
input. Reading at a sweep boundary still requires knowing when the
sweep ends. The front bit is consumed by the source, and no fixed
physical Rule 30 halt alarm or indefinitely reusable control loop is
established here.
