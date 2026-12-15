# Composing two-counter programs across control regions

A finite table can have many independent transfer loops. A run may move
between these loops, carrying both counters with it. A ranking lets the
[stationary installer](TWO_COLUMN_SHEET.md) handle such programs without
an instruction limit supplied by the user. This covers arbitrarily many
strongly connected components of up to **five running labels each**, and
some larger components.

## Certificate

Assign a natural number to each label. Every control edge must be
nonincreasing, including both exits of each conditional decrement.
For each rank in turn, replace all instructions of other ranks by HALT.
The resulting table must meet at least one of these conditions.

* Every edge from a running label goes to a running label.
* Some register has no increment with a running successor.
* Some register has no decrement with two **distinct running** successors.
* Each register has at most one increment with a running successor.

`Region.check` tests this certificate exactly. The two valuations
`X = Y = 0` and `X = Y = 1` suffice to inspect all edges. In
`two_column_regions.py`, iterative Kosaraju traversal gives each strongly
connected component its own rank in sink-first order. A failed certificate
leaves the question open.

Why five? To miss all four alternatives, we need three usable increments
covering both registers, two genuine branch instructions covering both
registers and another running label with an exit. These six labels are
distinct. See `Rule30.TwoColumnRegionFive`.

## Budget and output

For a table with M = m+1 labels and operands below B, a restricted run
that reaches HALT does so within `Transfer.cutoff m B` steps. At that
point both counters are below `Region.capacity m B`. The capacity is
the maximum of the following three bounds, with A = B + M(B + M).

* B + `Height.stages m B`
* (M + 1)(2B + 25)
* A + M(A + M + 1)

`Region.pass` transfers the exact exit state to the original program.
An artificial HALT enters a strictly lower rank. Thus at most the initial
rank plus one passes are needed. Start with budget zero at depth zero.
For each positive depth add the local cutoff and recurse with one less
depth and the new capacity. Capacity grows at most linearly in B.
For B positive, `Region.quadratic` proves

    budget m n B ≤ budget m n 1 × B².

This bounds source steps for a fixed ranked table. The physical time and
width also depend on the retained paths. The eleven-site word at sites
−10 through 0 detects first HALT in the installed Rule 30 evolution.
The installer is finite for each input, and this result does not settle
unrestricted two-counter universality.

## Reproduce

```sh
lake build Rule30.TwoColumnRegionScale
python -m unittest tests.test_two_column_regions tests.test_two_column_sheet
python tests/crosscheck_sheet.py
python two_column_regions.py 2 1 1
```

The last command uses two doubling loops before the six-label transfer.
The operands pass from (1,1) through (0,3) and (6,0) to a first halt at
instruction 122. The conservative shared bound is 435852210322588266480
steps. Exhausting the frontier takes just 123 retained stages. The word
appears at tick 1626 over a window of 1651 ticks with 6605 installed sites.
Long-lived paths can still make a large bound impractical. The crosscheck
compares both rank decisions and time wires between Lean and Python.
