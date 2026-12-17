# Fixed detectors for phase-aligned cyclic tag tables

[Aligned.certificate](../../../Rule30/CompassBellCrestAligned.lean) allows
**any positive number p of phases, any marked phase and every binary
input**. Each unmarked appendant must have length divisible by p.
The marked appendant is unrestricted. Empty appendants are allowed.

Watch `11101` at sites 13 through 17, or `0011` at sites −2 through
1. Either detector alone works at every ordinary tick from zero.
The lower detector first fires 29 ticks after the upper one. Both
remain silent forever exactly when the source never reads a one at
the marked phase. Empty source tapes stay silent.

This is a simulation by **complete source generations**. One generation
reads exactly the tape present when it begins. The program graph
supplies a finite bound on the first reporting generation. Preprocessing
uses that bound. These statements do not apply to arbitrary cyclic
tag tables or give a universal simulation.

## Program preparation

For each possible residue r of the input length modulo p, make a
directed graph on the p phases. There is an edge from i to
`(r+k) mod p` for every one at position k of appendant i. Number
positions and phases from zero. At depth zero admit only the marked
phase. At each later depth admit the marked phase and every vertex
with an edge to a previously admitted vertex. Prepare the p layers
numbered 0 through p−1. This table preprocessing calculates bounded
reachability. It can be done before reading any input bit.

[AlignedBase](../../../Rule30/CompassBellCrestAlignedBase.lean) proves that
these edges follow the phases of actual generated ones. After the
input, each new generation starts at phase r, since every earlier
unmarked write used a whole number of phase cycles. A marked rule
need never be executed to prove the first report.
[AlignedGraph](../../../Rule30/CompassBellCrestAlignedGraph.lean) proves
stabilization by counting admitted phases.
[AlignedPass](../../../Rule30/CompassBellCrestAlignedPass.lean) proves that
an initially present one in a phase admitted by depth d is equivalent
to a source report by generation d. The same argument proves the
decision bound for this family.

## Installation

[AlignedLayout](../../../Rule30/CompassBellCrestAlignedLayout.lean) uses p
lines of length m for an input of length m. In line d at position i
copy input bit i if its phase `i mod p` was admitted at depth d in
the graph for `r = m mod p`. Otherwise install zero. Each connection
is independent of all input bits, once m and the table are fixed.
The installer never searches the input for a first eligible one or
runs the source queue.

The board uses [the Ribbon geometry](../crest_ribbon/README.md).
For line bit b use the triple `0b0`. Then store each original bit x
as `x0x` in a final archive. [AlignedBank](../../../Rule30/CompassBellCrestAlignedBank.lean)
proves that the physical operands are exactly the direct line bits
and ordinary background pairs. The stored archive cannot cause a
report. The patch starts at 9 and has length
`4647 + 1606 × 3m(p+1)`. Its left period is 143 and the right
background is blank.

If the first admitted one is at position i in line d, the first
upper report is at tick `11+286(md+i)`. Site 17 reads each line bit
up to and including that report. A separate intervention setting
this site high triggers the lower alarm 29 ticks later. Setting it
low prevents the lower alarm for 40 ticks.
[AlignedTime](../../../Rule30/CompassBellCrestAlignedTime.lean) locates both
first reports inside the exact reporting generation's interval.

[AlignedSimulation](../../../Rule30/CompassBellCrestAlignedSimulation.lean)
compares the complete padded source frames from the project plan,
using stride `286 max(1,m)`. These comparisons include all generations
of an infinite silent computation. The relation is single-valued
by a whole-row argument that can use the isolated marker. This
supplies no bounded local decoder of the frame. The detectors know
neither the comparison stride nor the number of generations.

## Independent examples

The replay's `--chain d` uses d+2 phases. Phase zero produces two
full blocks with a one at phase zero, so that branch doubles each
generation. Phase one starts a chain of d transfers to the mark.
A one-bit change removes the chain while keeping the doubling branch.

| d | First marked command | First reporting generation | First 11101 | First 0011 |
|---:|---:|---:|---:|---:|
| 3 | 89 | 3 | 4,587 | 4,616 |
| 8 | 5,189 | 8 | 23,177 | 23,206 |
| 12 | 114,841 | 12 | 48,345 | 48,374 |

These numerical command counts illustrate the distinction between
commands and generation intervals. The installation uses the
precomputed table reachability graph. A whole generation can contain
more commands than physical ticks in its interval.

```sh
lake build Rule30.CompassBellCrestAligned
python -m research compass_bell_crest_aligned --chain 3
python -m research compass_bell_crest_aligned --rules 0001,,01,0011 --mark 2 1101
python -m unittest discover -s tests -p test_compass_bell_crest_aligned.py
```

The replay reads every physical tick first. It then executes the
ordinary queue directly through at most p generations to check the
first reporting generation. The queue can grow exponentially in p.
