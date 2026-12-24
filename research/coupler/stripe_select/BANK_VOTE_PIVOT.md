# One changing selector alternates between near and deeper reads

Start Rule 30 once from the 32-bit word `0xde2d3d3b`, low bit at
site zero, with zeros on both sides. In the frame moving one cell
east per tick, a [depth scan](BANK_VOTE_DEPTH.md) repeatedly
complements the cell at depth 13. Each written answer does three jobs.

1. It determines whether the second transfer in the outgoing
   [CNOT chain](BANK_VOTE_FLOW.md) is immediate.
2. In inverted polarity it determines the address class of a later scan.
3. It returns in its written polarity as the next input at depth 13.

This happens indefinitely. On this **one fixed row**, the selected
payload depths alternate between 15 and strictly greater depths.
For every bound there is a greater depth which recurs infinitely often.

## What the cells do

Depth D means site t − D at tick t. Test the existing 29-cell
launch word at t + 3 through t + 31 and require zeros at depths
3, 5 and 10. These conditions hold exactly at multiples of 32768.
Read depth 12 to distinguish updates (one) from decisions (zero).
Tick zero is the initial state. No simulation counter supplies
these marks, and no cell is ever edited.

Write T = 32768 + 65536j for any j ≥ 0. The following sequence
repeats with the freshly written bit v alternating between 0 and 1.

| Tick | Physical event |
|---|---|
| T | A high at depth 12 selects depth 13. Its input is NOT v. |
| T + 6 | The scanning pair encounters the marker and fetches NOT v. |
| T + 9 | The circuit writes v at depth 13 and starts a CNOT chain there. |
| T + 11 | The first transfer finishes. Its successor starts immediately iff v is zero. |
| T + 17 | At depth 13 the answer is v. The next deeper bit has received the binary carry. |
| T + 32768 | Depths 1 through 12 are blank. Depth 13 is NOT v and supplies the next candidate marker. |
| T + 65536 | The next depth-12 marker selects depth 13 again. Its input is v. |

The [feedback proof](../../../Rule30/CouplerStripeSelectBankVotePivotWrite.lean)
includes the transport of **either** possible bit along the same
path with the strict eastern continuation held fixed. Flipping a
literal initial bit at −13 reverses the immediate versus delayed
choices and the presence of the depth-13 marker.

## Why the deeper reads are strictly farther

For the unmodified seed the first decision sees the marker at depth
13 and therefore reads depth 15. On the next decision depth 13 is
blank. Depth **14** must also be blank to move the read beyond 15.

The [two control cells](../../../Rule30/CouplerStripeSelectBankVotePivotCycle.lean)
at depths 12 and 13, called b and c, return every 32768 ticks as
`(NOT b, c XOR NOT b)`. Across four successive phases they realize
all four possible bit pairs. This stays true at every common elapsed
tick because the right-moving update on these cells is triangular and
invertible. The four OR masks on depth 14 therefore have odd parity.
Over an even number of ticks that parity cancels. The
[adjacent-cell proof](../../../Rule30/CouplerStripeSelectBankVotePivotAdjacent.lean)
shows that depth 14 returns exactly to its input every four phases.
That input is zero here. On every second decision the first marker
therefore has depth at least 15 and its payload has depth at least 17.

The [unbounded-depth theorem](../../../Rule30/CouplerStripeSelectBankVotePivotResult.lean)
places recurring visits P, 5P, 9P, ... with P divisible by 131072
at these deeper decisions. Each has a near decision exactly 65536
ticks before it. As in the original scan, the first pair failure
determines the depth. The dates and the greater depth are proof
witnesses. They are never provided to the automaton.

## Binary carry on the literal data

Let d be the cell at depth 14. The
[17-tick gate](../../../Rule30/CouplerStripeSelectBankVotePivotGate.lean)
holds for all eight literal input triples at a return with the same
fixed eastern continuation. From depth 12 westward the outputs are

```text
b
c XOR b
d XOR (c AND b)
```

That is addition of b modulo four to the two-bit integer c + 2d.
Both values of b and c occur on the same fixed orbit. This statement
concerns the 17-tick operation. The following long return has its
own dynamics, so it does not establish a persistent integer counter.

## Independent replay

Optionally put one extra bit at a selected far address. The proof
shows that it flips the far answer and switches whether the second
transfer after that answer is immediate. It leaves the preceding
near answer and wait unchanged. The native replay gives these
examples from the first two decisions.

| Initial bit at −17 | Decision tick | v | Depth read | Read | Written | Second transfer after read |
|---|---|---|---|---|---|---|
| 0 | 65536 | 0 | 15 | 1 | 0 | Immediate |
| 0 | 131072 | 1 | 17 | 1 | 0 | Immediate |
| 1 | 65536 | 0 | 15 | 1 | 0 | Immediate |
| 1 | 131072 | 1 | 17 | 0 | 1 | Delayed |

These observations test a finite segment. The infinite recurrence
and unbounded-depth claims are Lean theorems. Reversing only the
selector input at −13 can also give a depth-14 marker. In that
variant a missing depth-13 marker alone does not force a deeper read.

## Remaining limitation

The feedback at depth 13 is a toggle. The alternating choice follows
a fixed cycle. A farther answer can change the outgoing chain but
cannot alter depth 13 in this moving frame. An adaptive computation
would need another way to let a data-dependent answer select a future
operation, for example by moving the controller to greater depths.

```sh
lake build Rule30.CouplerStripeSelectBankVotePivotResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_pivot
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_pivot
```

The [replay](coupler_stripe_select_bank_vote_pivot.py) accepts
`--rank 4 --count 2` or larger values for longer trajectories.
