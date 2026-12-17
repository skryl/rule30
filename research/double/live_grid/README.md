# Local return rule for any finite two-counter prefix

For any table of M ordinary two-counter instructions, input registers
X,Y, and finite horizon H, [Grid.report](../../../Rule30/DoubleLiveRouteGrid.lean)
recovers every visited label and both zero tests through instruction H.
The underlying Rule 30 row runs uninterrupted. The observer stores
**no label, counter value, layer number or branch history** between
returns. At each selected row, a fixed local rule supplies a positive
number of Rule 30 ticks to wait before the next query.

The radius is at most **64·(4+7·bitlength(M))**, independent of H, X
and Y. The possible delays depend on M and H. This distinction matters.
A larger horizon requires another installation and a different lag
table. The 67-site halt word is sampled at returns. Unvisited packets
can also emit it. This establishes arbitrary finite prefixes with local
timing, leaving an unbounded installation and an all-tick alarm open.

## What the cells say

Let B = bitlength(M), P = 4+7B. A packet has P slots of 64 ticks each.

* At launch site −59 says X is positive. Site −123 simultaneously
  says Y is zero. Both are literal cells, including at a zero operand.
* The standard detector on sites −64 through 2 at +187 identifies
  a halting instruction. The next B slots carry the current label.
* Each of six moves has a B-bit output, read at site 1 in phase 61
  of each slot. These moves are INC X, INC Y, DEC X positive, DEC X
  zero, DEC Y positive and DEC Y zero. Each bit is the forward Rule 30
  AND of an instruction bit and an operand flag. For each nonhalt,
  **exactly one word is nonzero**. Its position supplies the register
  change and its value is one plus the next label.

The program train contains all possible instruction bits and target
labels. The operand train consists of constants and threshold bits
from X or Y. [Grid.independent](../../../Rule30/DoubleLiveRouteGridTape.lean)
proves that no operand bit depends on both registers. The installer
never computes a path or chooses a branch. A literal query uses the
forward gate readings. [Same.lag](../../../Rule30/DoubleLiveRouteGridLocal.lean)
also proves that the same delay can be computed from the bounded
current window alone by evaluating its finite cones.

## Returns

A layer contains every label at every displacement pair in the
square from −H through H. Put W = 2H+1 and L = M·W². An offset pair
(i,j) is measured from the central point (H,H). At label q, the
packet index on layer t is

```
L·t + M·(W·i+j) + q.
```

The two operand tests are X+i>H and Y+j>H. Start with the specified
label at the central point of layer zero. If the active move changes
the registers by (a,b) and the label from q to r, advance by

```
64·P·(L + M·W·a + M·b + r − q)
```

ticks. On a halt advance one whole layer, preserving the stopped
state. All visited offsets fit the next layer. Each gap leaves time
for every read. The expression for the gap uses no coordinates or
elapsed time. The full layout has (H+1)·M·W² packets, cubic in H.

[Position.advance](../../../Rule30/DoubleLiveRouteGridRun.lean) keeps the exact
remaining train suffix at every new return. `times` gives the actual
Rule 30 orbit times, `bounded` gives sampled halting through H, and
`family` quantifies over the family of finite installations. `residue`
identifies the same labels and halt events on the arithmetic compiler.

## One live bit changes the following instruction

[Position.patch](../../../Rule30/DoubleLiveRouteGridEdit.lean) changes only
site 1 at phase 58 of one slot. Whenever the new program word is
a legal instruction, the edited return selects its exact successor.
The proof uses the original pulses before the edit and the edited
orbit afterwards. Every later query uses the original table. The
patch is a diagnostic intervention, absent from the ordinary run.

`Fork.steering` uses three labels. Label 0 increments X and jumps to
0. Label 2 decrements X and jumps to 1. Label 1 halts. Start at 0
with X=0 and arbitrary Y. At +506 of the initial packet, changing a
single 0 to 1 changes the +509 output. The first increment now jumps
to 2. The following decrement restores X to zero and transfers to
the halt. At the second return the original run has X=2 and label 0,
while the edited run has X=0 and label 1. For H=2 the raw replay gives

| Return | Ordinary tick | Ordinary label | Edited tick | Edited label |
|---:|---:|---:|---:|---:|
| 0 | 41472 | 0 | 41472 | 0 |
| 1 | 145152 | 0 | 147456 | 2 |
| 2 | 248832 | 0 | 215424 | 1 |

The changed local output redirects which later packet is read. This
does not imply that the distant packet itself was rewritten.

## Verification

```sh
lake build Rule30.DoubleLiveRouteGridEdit
python3 -m research double_live_grid 1 --steps 2
python3 -m unittest discover -s tests -p 'test_double_live_grid.py'
```

[Python replay](double_live_grid.py) samples all candidate windows in
one cone for efficiency. The return rule consults only the current
packet. Tests cover all six moves, back-to-back conditional branches,
independent raw inputs, a full finite patch, and both live edits.
