# Cubic phase control in the original five rules

[Bobbin](../overview/README.md) can deliver **any two boundary
histories of the same duration and any final word** from an initial
block of polynomial size. This gives a smaller reserve for the
regenerating [Spool](../spool/README.md), independent
operands on one binary tape, and an alternative compiler for the
arithmetic routes in [Scale](../scale/README.md).

## What gets compiled

Give the compiler an entering phase list s and an exit phase list t
of length n. Choose the desired list w of all descendants after those
n sweeps. In [residue FIFO](../fifo/README.md) notation,
[Drift.realizes and Drift.size](../../../Rule30/ForwardLoomBobbinDriftDeposit.lean)
give a word u satisfying

    act u s = t
    below u s = w
    length u ≤ 60 ceil(n/2)³ + c length w

Here c is 5 for even n and 30 for odd n. For the empty histories
the compiler simply returns w.

The phase lists are specifications of a block inside a larger word.
For u to run by itself from phase p to phase q, the successive
boundaries must agree, i.e. `p :: t = s ++ [q]`. Under this condition
[Drift.fifo](../../../Rule30/ForwardLoomBobbinDriftResult.lean) proves that
n genuine FIFO sweeps take (p,u) to (q,w). No outside phase updates
are needed.

## A timer made from passive digits

At phase four the rules on passive digits are

    1 → 1        0 → 4        4 → 12        2 → 0

Each digit keeps the phase unchanged. A marker chosen from 0,2,4
ends in 0 after any specified wait d, accumulating floor((d+1)/3)
ones to its left. This growth is useful. On an activation sweep at
phase one, every 1 becomes 3 and every 0 becomes 1. On the final
sweep the threes shift the cursor and vanish. The surviving 1
writes the digit two ahead of the new cursor.

To print a digit r, add zero to four ones before its marker. Choose
their number so that the final cursor, including the shift from
accumulated ones, is r−2 modulo five. Repeat from that cursor for
the next digit. Up to four extra ones at the end bring it back to
four. [Drift.encode_ok](../../../Rule30/ForwardLoomBobbinDriftBead.lean)
proves that this costs at most five input digits per output digit
plus four, independent of the wait.

Two timers surround this passive region. At the end of 2j sweeps the
left timer is 33 and the right timer is 333. They turn four into one
and one back into four on the activation sweep. The next sweep then
prints the entire desired word. To construct a timer for 2n sweeps,
choose j = floor(n/2) and print a shorter timer for 2(n−1−j) sweeps.
When n is zero simply supply the threes. All three recursive waits
have at most half the original duration.
[Drift.guard_size](../../../Rule30/ForwardLoomBobbinDriftTimer.lean)
bounds each timer by 13 max(1,n)³ residues. The activation pair
can therefore delay a word w by 2(j+1) sweeps for at most

    26 max(1,j)³ + 5 length w + 4

residues. For an odd wait prepare a one-sweep preimage of w first.

## Arbitrary phase lists

A [control](../../../Rule30/ForwardLoomBobbinDriftControl.lean) changes s to
a list of fours and has no descendants at the end. Its reverse
direction changes fours to t and also vanishes. The base cases
schedule one or two shifts. Split a longer list into two roughly
equal parts, making the first part even in length. Delay the control
for the second part by the duration of the first. The two controls
operate in order because the first has vanished by then. For the
reverse direction place the delayed block on the left.

Each control costs at most 15 ceil(n/2)³. Place the delayed w
between a control for s and a reverse control for t. This gives the
two specified histories even if w is empty.

## One physical source

[Drift.raw](../../../Rule30/ForwardLoomBobbinDriftSource.lean) runs any finite
list of independent operands on the same binary tape. For each
operand choose n incoming phases and supply the corresponding exit
phases. Put a reverse control before that operand and a forward
control after it. The operand occurs once. Its controls depend only
on the two phase lists, so all operands sharing the lists can use
the same layout. At the end only the concatenated descendants remain.

The total FIFO length is bounded by the sum of the operand lengths
plus 30 ceil(n/2)³ per operand. The binary installer uses exactly
30 bits per residue and 16 bits for the ending. It takes two initial
sweeps. The same construction supplies [Scale arithmetic
routes](../../../Rule30/ForwardLoomBobbinDriftResult.lean) with an arbitrary
continuation prefix.

## A reserve for a finite number of Spool rounds

Spool's central word emits `42` on the left and `0` on the right
while regenerating itself every four sweeps. The reserve must take
4343 to 4444 in each round. Applying only the forward control gives
a sufficient reserve of **at most 120 n³ residues** for n rounds,
independent of both operands. [Drift.source and Drift.discharged](../../../Rule30/ForwardLoomBobbinDriftSource.lean)
verify all returns on the binary tape. The reserve has vanished at
the final return. The operands and central word remain.

| Rounds | Constructed reserve | Proved upper bound |
|---:|---:|---:|
| 1 | 27 | 120 |
| 2 | 162 | 960 |
| 4 | 820 | 7,680 |
| 8 | 3,430 | 61,440 |
| 16 | 14,165 | 491,520 |
| 32 | 82,990 | 3,932,160 |

The earlier uniform repeated reserve costs 17(5^(4n)−1) residues.
For one and two rounds the earlier special reserves of 16 and 59
residues are smaller. These are sufficient sizes, with no claim of
optimality. The right operand itself can still grow exponentially.

The compiler chooses the duration in advance. A finite controller
that sustains arbitrary iteration remains open.
[Clasp](../clasp/README.md) rules out one route through
literal self-copying of the reserve.

## Replay

The first command checks the reserve in isolation. The second checks
all five binary appendants including both growing operands.

```sh
python3 -m research forward_loom_bobbin_drift 1 2 4 8 16 32
python3 -m research forward_loom_bobbin_drift --literal 4
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_drift.py
lake build Rule30.ForwardLoomBobbinDriftSource
```
