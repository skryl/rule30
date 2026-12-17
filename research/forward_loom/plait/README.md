# Plait compares the first generated Bobbin residues

For any two depth indices i and j, one Rule 30 trajectory displays
the fixed Holly alarm exactly when the **binary Bobbin source**
on blocks(U(2i)) blocks(U(2j)) eventually empties. All unequal
inputs stay silent at every ordinary tick. Equal positive depths
produce every child of the first reduction. At a disagreement the
two unequal generated children meet in a stationary register and
the scanner latches a veto.

The installation alternates independently encoded groups from the
two inputs. This layout makes a synchronous comparison possible.
It does not solve the nonregular recognition problem for the original
concatenated stream using a finite-state reader. The physical result
covers the first reduction and uses the
[depth theorem](../../forward_loom_bobbin/depth/README.md) to infer eventual
exhaustion. The later generations and the precise emptying time
of the tag run are outside this simulation.

## Encoding the two inputs

In the [one-position FIFO](../../forward_loom_bobbin/fifo/README.md), let 0 stand
for P = 10000 and 3 for B = 00010. The input substitution is

    H(0) = 0
    H(3) = 333033
    U(d) = H^d(3333).

Group each operand from the start into single 0s and copies of
333033. The depth-zero operand is one group 3333. Each group has
six physical slots, with dots for padding.

| Group | Slots |
| --- | --- |
| 0 | ...0.. |
| 333033 | 333033 |
| 3333 | 3333.. |

Each pair of groups uses six left commands, six right commands
and a fixed reset. Every raw 3 uses **the same advance command**.
A left 0 uses write and a right 0 uses judge. Leading dots are
blank, trailing dots are pad. For positive depths both write and
judge occupy fixed slots even when the two inputs disagree.
`complete` and `preserved` check retention of the literal raw
digits. `leftOnly`, `rightOnly` and `keysFixed` prove command
independence. The western Rule 30 patch encodes the combined command
sequence, so there is no claim of disjoint sets of raw sites for
the two operands.

Use n pairs and then issue release and repeat probe forever.
The initial register is always phase 3. The board in `Plait.depth`
uses the left operand's group count for n and substitutes a single
zero group for missing right groups. A longer right operand may be
truncated. Any bound covering the shorter operand also works,
including a common bound fixed in advance for a whole input range.
There is no test of the two lengths or of equality in the installer.

To see why truncation is harmless, 3333 and the beginning 3330 of
every positive-depth word already disagree. Removing one layer of
H from two positive depths preserves any prefix relation. By
induction no U(d) is a prefix of a different U(e). The same reasoning
applies to the first generated words, and the two zero-depth cases
are handled by the exceptional group. Thus unequal positive depths
give an actual data conflict before either generated stream ends.

## One genuine reduction

Writing a raw 3 increments the FIFO write position q modulo five
and creates no child. A raw 0 leaves q unchanged and creates the
residue q. Starting at q = 0, the two ordinary groups both restore
q = 0. The child is 0 for the short group and 3 for the long one.
The controller realizes the increments before each zero, preserves
the left child, and checks the child of the right group against it.

Set T = 73,722 ordinary ticks and take pair k from zero. All sites
in the table are physical readings of the same trajectory. The
claims hold through the first mismatch on positive depths.

| Time divided by T | Observation |
| --- | --- |
| 13k + 3 | 2 x(4) + x(6) gives the left write position. |
| 13k + 6 | x(7) holds the generated left bit, with 0 for residue 0 and 1 for residue 3. |
| 13k + 6 through 13k + 9 | The same x(7) bit survives the right advances. |
| 13k + 9 | 2 x(4) + x(6) gives the right write position. Sites 7 and 4 carry the two residues. |
| 13k + 10 | The controller is in veto phase 6 iff the two cells differed. |

`Loaded.issued` identifies the outputs of the separate raw groups.
`Loaded.writes` and `Loaded.consumed` identify the two actual entries
of the **whole binary source's first generated FIFO**. They occupy
positions k and length(U(2i−1)) + k. On equal positive depths
`Loaded.reduction` reconstructs all first-generation one positions
from these physical cells. On unequal positive depths
`Loaded.conflict` and `Loaded.unequal` give the witnessed veto.
No later pair can undo it. At zero depth the exceptional group
creates no child and advances q by four. If it is on the left
and the right depth is positive, the first right child is 2 and
the scanner vetoes that mismatch as well.

## Alarm and a causal test

`Plait.exact` connects the binary tag exhaustion predicate to
existence of a fixed spatial alarm. `Loaded.stops` and `depth`
give both physical detectors at every tick. For i = j the first
alarm starts at

    73,722 (13n + 1) + 952.

It recurs every 73,722 ticks. At each post-release return, sites
4 through 7 read 0110 precisely on success. The 4,580-cell spatial
marker starts at −4964. The 4,096-tick single-site alternative starts
at −869. A veto reference with the identical western commands has
a periodic sensor from release onwards. `Loaded.loss` locates every
difference from that reference exactly 486 ticks after an alarm.
Only the marker itself is needed on the physical trajectory.

| i | j | Pairs installed | First conflict, numbered from one | First alarm |
| --- | --- | ---: | ---: | ---: |
| 0 | 0 | 1 | none | 1,033,060 |
| 1 | 1 | 24 | none | 23,075,938 |
| 1 | 2 | 24 | 19 | never |
| 2 | 1 | 624 | 19 | never |
| 2 | 2 | 624 | none | 598,107,538 |

For every i = j ≥ 1 the fourth generated left child is zero.
Changing **only site 7 at tick 3,317,490** to one makes the
otherwise successful comparison stay silent forever.
`changedChild` covers both alarms including windows crossing
this diagnostic edit. The ordinary runs require no interventions.

## Reproduction

Each command uses six stationary [Holly](../../hidden_tile/holly_nine_return/README.md)
visits. The additional opcodes follow
[Spindle Circuit](../spindle_circuit/README.md).

| Command | Opcodes |
| --- | --- |
| rise | 1 3 20 1 11 0 |
| blank | 0 0 25 0 0 25 |
| write | 0 0 0 0 4 4 |
| judge | 4 1 11 2 13 0 |
| reset | 0 1 6 0 3 2 |
| pad | 1 6 1 6 6 26 |
| release | 0 0 0 0 3 0 |
| probe | 5 0 0 2 0 1 |

```sh
python -m unittest discover -s tests -p test_forward_loom_plait.py
python -m research forward_loom_plait 1 2
python -m research forward_loom_plait 1 1 --edit 3
python -m research forward_loom_plait 0 0 --raw
python -m research forward_loom_plait 0 1 --raw
python -m research forward_loom_plait 1 1 --one
```

The default replay checks the register against a literal binary
Bobbin sweep. Use the native backends for raw light cones. Each
of the last three examples covers 1,105,830 ticks, all protected
returns and a full sensor window. The last example releases early
after the first pair and checks only that prefix. Positive-depth
full runs are much longer. The unbounded proofs are in Lean,
imported by `Rule30.ForwardLoomPlaitIssue`.
