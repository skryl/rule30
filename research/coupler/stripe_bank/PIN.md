# A literal word that hands off one bit at a time

A [comparison](README.md) starts a sequence of conditional writes.
Choose any nonempty finite list of pairs (b,x), one target and one
control per instruction. The physical bit c starts as the comparison
[A ≤ B]. At each instruction the target itself becomes the new c.

```text
c′ = b XOR (c AND x)
```

For example, with x high throughout, this computes the parity of all
targets and the comparison. A low x loads b unconditionally. The
layout needs only **two literal operand cells per instruction**.
The spacing and the extra high cells are independent of all operands.
Changing one input bit changes exactly one initial site.

The [two-tick processor](../stripe_weft/README.md) also passes values
forward. This construction has a different guarantee. At every write,
**all unread operands, spaces and separators are back in their initial
positions** in the frame moving east. A single bit can trigger a
write regardless of everything farther east.

## Why a single bit works

In ray coordinates at the start of an operation, place a register
ending at ray 9. Set ray 10 high. Blank all sites up to but excluding
ray 8+2D, which holds c. Leave the following bit d and all later
cells arbitrary. The output is due after D ticks. Any positive even
D works for a two-bit register. For more bits take D for which the
idle register returns in full.

| Time | Ray 10 | Ray 11 |
|---|---|---|
| Before D−1 | 1 | 0 |
| D−1 | NOT c | c OR d |

The leading bit c crosses the corridor at two rays per tick. The
following cell becomes c OR d. Their first encounter with the high
on ray 10 gives the table. The OR of the two rails is still one,
so the control on ray 9 follows its idle trajectory. The target on
ray 8 receives b XOR (c AND x), and everything to its west makes
the same update as in the idle run. Ray 11 need not go high if
both c and d are zero. The comparison's initial high is the only
announcement required to start reading the list.

[Leading cells](../../../Rule30/CouplerStripeBankPin.lean) ·
[Live write](../../../Rule30/CouplerStripeBankPinWrite.lean) ·
[Two-bit and general timing](../../../Rule30/CouplerStripeBankPinPhase.lean) ·
[Six-bit return](../../../Rule30/CouplerStripeBankPinSix.lean) ·
[Same trajectory](../../../Rule30/CouplerStripeBankPinLink.lean)

## Compile from the end of the list

The last pair occupies two cells, b followed by x, in increasing
site order. Given the word for the remaining instructions, of width
w, prepend the next logical operation by extending the physical word
on its east side.

```text
[remaining word]  1  [2D − 3 zeros]  b  x
```

Take D = 2 when w = 2, D = 16 when w = 6, and D = 6 × 2^w
otherwise. The new width is w+2D. The first three widths are 2,
6 and 38. The next one exceeds three trillion. The large spacing
is a sufficient bound for restoring the whole remaining word.

Load the completed word into the comparison register. Let U be the
tick immediately after the first high on ray 11. Every earlier
scheduled visit has the original word. At U the first target
holds the first answer. After d further ticks at a later instruction
boundary, read the new target at physical site U−d+8 and its control
at U−d+9. The target moves west one physical site per tick between
these boundary locations. The proof relates every prefix to these
raw cells and the whole unread suffix.

[Layout](../../../Rule30/CouplerStripeBankPinProgram.lean) ·
[Restored suffix](../../../Rule30/CouplerStripeBankPinAdvance.lean) ·
[Every prefix](../../../Rule30/CouplerStripeBankPinRoute.lean) ·
[Comparison start](../../../Rule30/CouplerStripeBankPinLaunch.lean)

## Three physical writes

For the literal program `01 11 11` use the [verified shorter
stride](../../../Rule30/CouplerStripeBankPinExample.lean) of
49,152 ticks. This installation uses the spacing exponent 13
instead of the general exponent 38. The earlier visits still restore
the entire word.

| Tick with A = B = 0 | Physical target site | Value | Remaining pairs |
|---|---|---|---|
| 49,152 | 49,160 | 1 | 11 11 |
| 49,168 | 49,144 | 0 | 11 |
| 49,170 | 49,142 | 1 | empty |

```sh
make orbit_fast
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_pin 0 0
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_pin
lake build Rule30.CouplerStripeBankPinExample
```

The [native replay](coupler_stripe_bank_pin.py) checks the signal at
every tick before the first answer and replays the literal suffixes.
The [tests](../../../tests/python/coupler/test_coupler_stripe_bank_pin.py)
also exercise arbitrary eastern continuations, the opposite comparison
outcome and all 64 three-pair words after launch by scalar evolution.

One running bit and a finite supply of operands do not suffice for
unbounded computation. In particular, a physical result has yet
to replenish this list or choose a new comparison on the same run.
