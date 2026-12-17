# A self-copying Spool reserve fails on the fifth sweep

[Spool](../spool/README.md) supplies a regenerating control
word that sends phases 4444 to 4343. Its reserve must send 4343 back
to 4444, then do so again in every subsequent round.

A reserve can perform this inverse once and leave a full copy of
itself anywhere in its descendants. **It cannot also close the next
sweep.** This holds for every finite reserve and any extra words
on its two sides. [Clasp.fifth](../../../Rule30/ForwardLoomBobbinClaspResult.lean)
proves the obstruction on the original five-rule residue FIFO.

## Both possible failures occur

Let w be a proposed reserve. Read it for four sweeps entering at
4343. Suppose the exit phases are 4444 and the descendants are

    x ++ w ++ y

Neither x nor y has a prescribed alphabet or length. Enter the new
word at phase four. The only possible exit phases are 0 and 3.
[Clasp.sharp](../../../Rule30/ForwardLoomBobbinClaspWitness.lean) proves both
directions with two packed witnesses.

| Length of w | Length of x | Length of y | First four exits | Fifth exit |
|---:|---:|---:|:---:|---:|
| 1,166 | 44 | 92 | 4444 | 3 |
| 1,577 | 23 | 92 | 4444 | 0 |

The witnesses need no outside intervention. They give examples of
spatial self-copying whose boundary phases cannot regenerate.
The lengths here are witness sizes. No minimality is claimed.

## Why the flanks cannot compensate

Only a 3 shifts the write cursor. Thus w contains zero threes modulo
five because its first sweep enters and leaves at four.
[Clasp.shape](../../../Rule30/ForwardLoomBobbinClaspResult.lean) proves that
x contains one or three threes modulo five, and y contains three.
Their total is four or one modulo five. Starting at four, the cursor
must end at three or zero.

The proof uses the two sides of a self-crossing letter, as in
[Seal](../seal/README.md). The right-hand queue is followed
through every partial consumption. An extra cursor records the
effect of the current right fringe. The left-hand queue is followed
backwards. At each position where the phase list is 4343, the
remaining debt could be the initial left fringe.
[Clasp.west_bound](../../../Rule30/ForwardLoomBobbinClaspLeft.lean) checks
that case too. Emptying the debt gives a shorter balanced prefix
where induction applies.

The [replay](forward_loom_bobbin_clasp.py) finds 46 relevant predecessor
phase lists and reconstructs 21 fringe pairs from three left choices
and seven right choices. Lean needs only the cursor residues.
[The certificate](../../../Rule30/ForwardLoomBobbinClaspCheck.lean) distinguishes
no restriction, the required left cursor restriction, and impossibility.
[Clasp.join](../../../Rule30/ForwardLoomBobbinClaspFlow.lean) propagates these
restrictions through words of arbitrary size. The finite kernel tests
cover the 625 four-phase lists.

A reserve that changes representation each round remains possible.
This argument requires a literal contiguous copy after four sweeps.
It leaves general five-rule universality open.

## Replay

```sh
python3 -m research forward_loom_bobbin_clasp
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_clasp.py
lake build Rule30.ForwardLoomBobbinClaspWitness
```
