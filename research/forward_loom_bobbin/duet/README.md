# Two independent registers on the original five Bobbin rules

Fix the cyclic tag table `(10000,00100,01000,0,00110)`. Given a
[two-counter program](../../../Rule30/TwoMachine.lean), an entry label, and
a natural number N, compile two fixed control words. Insert the
two initial register values independently. The binary queue empties
**if and only if the program reaches halt within N instructions**.
Both initial values range over all natural numbers.

[Duet.within](../../../Rule30/ForwardLoomBobbinDuetSource.lean) proves the
equivalence. [Duet.visit](../../../Rule30/ForwardLoomBobbinDuetSource.lean)
also locates both updated registers and the remaining control in
the same run after each instruction up to N. The compiler can hand
the two registers to a different pair of control words at each
possible exit label.

The instruction budget is part of the installation. Longer computations
need larger unrollings. Removing that budget would require a way to
reuse or regenerate control indefinitely. This result leaves five-rule
universality open and makes no claim of a physical Rule 30 alarm.

## Two values, one tape

Use the [FIFO of high residues](../fifo/README.md) at write
phase four. Encode the value x by 2·5^x copies of residue **one**.
The two-register boundary is

    left control    1^(2·5^x)    right control    1^(2·5^y)

[Separation](../../../Rule30/ForwardLoomBobbinDuetSource.lean) gives the
literal binary encoding. Every residue gets one fixed 30-bit record,
the residue-one record being XXXXYX for X = 01000 and Y = 00100.
End the whole tape with XXX and a single zero. Two sweeps install the
FIFO. Only the two runs of repeated records depend on x and y.

### How one register waits through a branch

The [single-register calculation](../scale/README.md)
first acts on the register at the back. For a predetermined part
of the computation the two controllers arrange for the front
register to see phase four on every sweep. Each of its ones then
writes a new high of residue one. A two-sweep conversion of the
back register from residue one to four starts its arithmetic.

The difficulty is the actual zero test. The back operand changes
the write phase according to its value. Both controllers must
receive this choice and deliver independent next instructions.
The [gate](../../../Rule30/ForwardLoomBobbinDuetGate.lean) uses these
five-sweep phase sequences.

| Where the signal enters | Positive | Zero |
|---|---|---|
| First selector | 04140 | 23022 |
| Parked register | 30241 | 00004 |
| Second selector | 30241 | 00004 |
| Active register | 41400 | 12102 |

The new adapters are 31 and 24 residues long. Both histories at
the parked register regenerate one residue one per input unit,
so the entire first value survives. Each selector can deliver
arbitrary different continuations on its two branches. The
second register becomes a fifth as long on the positive path.
On zero it returns to its original two units.

[Operate](../../../Rule30/ForwardLoomBobbinDuetOperate.lean) takes 39
whole sweeps for increment and 38 for either conditional exit.
These counts exclude installation and any rotations.

### How either register becomes active

[Rotate](../../../Rule30/ForwardLoomBobbinDuetRotate.lean) proves a partial
sweep in ordinary binary command time. Consume the first controller
and the first register. Their newly written versions now sit behind
the other register. The controller was encoded so its new word is
the one required at the back. Residue one at phase four preserves
the moving operand. Two such partial sweeps, one before and one
after the arithmetic, implement an operation on the first register.

[Step](../../../Rule30/ForwardLoomBobbinDuetStep.lean) proves the four
instructions and their finite composition. At the end,
[Reset](../../../Rule30/ForwardLoomBobbinDuetReset.lean) can discard both
operands and deliver an arbitrary chosen FIFO in 40 sweeps.
The halt test uses the empty state for a halt label and a permanently
productive state otherwise. In particular a missed budget stays
nonempty forever on that installation.

## Independent replay

[The Python replay](forward_loom_bobbin_duet.py) shares identical
pieces of the exact FIFO in a concatenation tree. It runs whole
sweeps from the two-sweep installation, even across partial
rotations. During execution it checks for a drained tape or a
nonempty phase-four state with no threes. It never needs to
decode the registers or choose a program branch.

The example tests X, then Y. With budget two it halts just when
both are positive. With budget one even X = 1, Y = 2 stays live.
For X = 1, Y = 2 and budget two, the literal input would have
456208445500822241809581697087682358436 bits. The exact compressed
replay gives first exhaustion at command
1155728567579866578922896579474429875724. Individual starting
bits can be queried through `Machine.raw`.

```sh
python3 -m research forward_loom_bobbin_duet 1 2
python3 -m research forward_loom_bobbin_duet 1 2 --budget 1
python3 -m research forward_loom_bobbin_duet 1 0
python3 -m unittest test_forward_loom_bobbin_duet
```

The replay is a finite check. The Lean proof covers arbitrary
programs, budgets and initial values without a bound on tape size.
