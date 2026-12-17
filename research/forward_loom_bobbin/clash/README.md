# Independent deadlines in a single Bobbin queue

The [fixed five rules](../fifo/README.md) can compare
arbitrarily many independent nonnegative integers with independently
chosen deadlines. One comparison takes a list of integers and a
deadline. Give the source any finite sequence of comparisons, in any
order. It empties exactly when **every integer is at most its own
deadline**. Each late entry leaves an ordered, permanent record whose
size depends on how far it missed its deadline.

For example, one X/Y input compares 0,1 with 1 and 2,1 with 2.
It empties at command 32775. Replacing only the first group's second
operand by 2 produces an infinite run. The first comparison leaves
five copies of residue 2 next to ten still-active deadline and data
residues from the second comparison. The five survivors flip to 1
as that second comparison finishes. From command 43595 the entire
queue repeats every 50 commands.

## An opening and a closing timer

Use the FIFO of absolute one positions modulo five. Its write position
q is command time plus tape length, reduced modulo five. Encode the
digits 2 and 3 by Y = 00100 and B = 00010. An alternative uses only
X = 01000 and Y. Represent 2 by YXXXXX and 3 by XYXXXX, then append
XXXX and a single zero once at the very end. Two sweeps put the same
residues in the FIFO with q = 0.

A new constant-length substitution K provides the timing.

    K(2) = 323333
    K(3) = 332333
    T(k,i) = K^i(3^k)

Each 3 advances q by one and writes no new high. The single 2 writes
q+1 at its own position in the sweep. Thus each K block restores
its incoming q. With q = 0 the sweep removes one layer of K. With
q = 4 the very same sweep maps K(2) to 1 and K(3) to 2.

For a group of operands i₁ through iₘ with deadline j, concatenate

    T(4,j)  T(5,i₁) ... T(5,iₘ)  T(1,j).

Concatenate these groups directly. All boundaries between groups
stay at q = 0 on every sweep. Each operand that reaches 33333
consumes itself without disturbing q. At sweep j, numbered from
zero, the left timer has become 3333 and the right one has become
3. They switch q to 4 for exactly the intervening operands and
return it to zero. A timer due exactly then disappears. A late
operand i contributes T(5,i−j−1), with every digit reduced by one.
These words stay in input order. At q = 0 the residues 1 and 2
exchange places in the alphabet every sweep. They never change q,
so the other groups keep working through their own deadlines.

The [local proof](../../../Rule30/ForwardLoomBobbinClash.lean) checks both
decodings, the collision and each subsequent step.
[ClashBank](../../../Rule30/ForwardLoomBobbinClashBank.lean) proves the exact
ordered FIFO at every generation. In particular, after the largest
deadline D, the number of high positions is permanently

    S = sum of 5 · 6^(i−j−1) over all operands with i > j.

This also gives a two-cycle of the FIFO. The
[command theorem](../../../Rule30/ForwardLoomBobbinClashResult.lean) verifies
both input encodings. At the start of generation D+2, measured after
the two initial sweeps for X/Y input, the raw tape has length 5S.
For a nonempty family with S = 0 this is the first empty command.
If S is positive, 10S is a period of the entire queue at every
subsequent command, possibly longer than its least period.

These timers cost k · 6^i residues each. The decoder uses only
fixed substitutions and concatenation of independent operands.
The result concerns the source. It does not supply a Rule 30
implementation for arbitrary inputs or feedback from the surviving
records into a new comparison.

## Replay

Each argument is a comma-separated operand list and a deadline.
The replay applies the five raw appendants to every high command
in each sweep and checks the predicted ordered residues.

    python -m research forward_loom_bobbin_clash 0,1/1 2,1/2
    python -m research forward_loom_bobbin_clash 0,2/1 2,1/2
    python -m research forward_loom_bobbin_clash 2,1/0 3/2 --blocks
    python -m unittest discover -s tests -p test_forward_loom_bobbin_clash.py
    lake build Rule30.ForwardLoomBobbinClashResult
