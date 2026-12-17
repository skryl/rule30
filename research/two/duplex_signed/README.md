# Opposite arithmetic on the same physical Y register

One physical DECJZ X can choose between **incrementing and
decrementing an unbounded Y**. The [Lean theorem](../../../Rule30/TwoDuplexSignInput.lean)
covers any two-counter table whose entry is DECJZ X and whose two
exits are each INC Y or DECJZ Y. The two successor instructions
can have arbitrary destination labels. One fixed 17-site detector
recognizes a failed Y debit, with the same alarm word and position
across all programs and both unbounded inputs.

The X report, the second opcode, all operand digits and the
Y-zero answer are measured on the same orbit. The encoder prepares
one representation of Y. Neither the X test nor the chosen operation
is needed to write that representation.

## A one-cell test

Use the policy that decrements Y on the nonzero exit of X and
increments Y on the zero exit. Compare the ordinary run with a
separate run reversing only the raw answer of the first test.

| Input | Tick and site of X answer | Ordinary result | Edited result | Stationary detector |
|---|---|---|---|---|
| (64,0) | 32 at 976 | (63,0) | (63,1) | Ordinary first hit at 800, edited never |
| (64,63) | 32 at 1,784 | (63,62) | (63,64) | Both silent forever |
| (0,64) | 8 at 1,000 | (0,65) | (0,63) | Both silent forever |

The edits deliberately force an alternate answer. They preserve
the X debit already made. The [handoff proof](../../../Rule30/TwoDuplexSignSource.lean)
shows that the Y input read after the edit is unchanged.
[Signed.altered](../../../Rule30/TwoDuplexSignEdit.lean) proves the alarm
equivalence for each choice after changing that **one actual cell**
and then letting Rule 30 run. No control input is supplied to the
receiver. It stays silent at every earlier tick, and forever on
a negative result.

## Why one bank suffices

Write Y as 2u+d with d the low bit. Let c be one for INC and
zero for DEC. Both operations complement the low bit before
handling a possible underflow. The high part changes exactly
when c=d.

| d | c | New low bit | Change to u |
|---:|---:|---:|---|
| 0 | 0 | 1 | Debit, with underflow reported |
| 0 | 1 | 1 | Hold |
| 1 | 0 | 0 | Hold |
| 1 | 1 | 0 | Credit |

For d=0 prepare ordinary base-four digits of u. For d=1 prepare
their complement. Only the low bit of the original operand
determines the representation. A physical carry into the second
kind of bank increments the decoded amount. The output low bit
also identifies the representation. A high terminal borrow marks
a failed debit and selects the logical value zero.

The two [Duplex gates](../duplex/README.md) between the banks have
different roles. The first copies the raw X-zero answer and
selects c from the two policy bits. The second emits the new
low bit and computes the equality c=d. Every high digit receives
the actual preceding borrow. [Signed.arithmetic](../../../Rule30/TwoDuplexSigned.lean)
proves the natural-number identity, including Y=0.

## Timing and the receiver

Take k and l to be the base-four widths of X and Y, using one
place for zero. There are n=k+l+2 stages. Put
T=808(⌊(14n+1)/101⌋+1) and J=200+T. The raw X answer arrives
at tick 8k at J−8k. Eight ticks later the next command is eight
sites farther left. The terminal at J−8n on tick 8n is high
exactly on a failed Y debit. The [stationary receiver](../../double_tape/alarm/README.md)
at sites 192 through 208 then has its first possible hit at T−8.
The patch has a fixed 101-cell period on the left
and blank cells on the right. The explicit encoding uses
242+12T sites, at most 10,034+1,344n.

For the fresh edit, the [receiver invariant](../../../Rule30/TwoDuplexSignResume.lean)
uses the triangular inverse twice. Up to the signal date, the
unused receiver is determined by a band ending just before the
editable cell. After that date the underlying stock is fixed at
the lower end. This proves the same lower cells work for either
future. A comparison preimage appears only in the proof.

## Check the result

```sh
lake build Rule30.TwoDuplexSignInput
python3 -m research two_duplex_signed 64 0
python3 -m research two_duplex_signed 64 0 --flip
python3 -m research two_duplex_signed 64 63 --policy 10
python3 -m unittest discover -s tests -p 'test_two_duplex_signed.py'
```

The Python replay samples absolute sites through the alarm
deadline. Tests cover all four direction policies, the same
opening words after the intervention, and carries and borrows
over a dozen digits. Lean proves the unbounded-time claims.

This is a two-instruction fragment. The detector reports a specific
arithmetic exit, which is a halt alarm only when the program assigns
that meaning to it. The closing digits are staggered samples. It
remains open to restore the two banks and dispatch an arbitrary
next label without another installation.
