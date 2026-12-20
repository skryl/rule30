# A command on two raw cells after a program of arbitrary length

The [period-34 field](../../../Rule30/HiddenFollowPhaseProduct.lean)
executes a program of pairs. Each pair holds two independently
installed bits. If both are high, the pulse saves 34 ticks.
Six cells appended to the west turn this timing difference into
a conditional operation at **fixed sites 0, 1 and 2**. The sampling
date depends only on the number of instructions.

## The program

One slot has three input bits S, Z and U. S selects Z when low and
U when high. Feed the field two pairs, (NOT S, Z) and (S, U).
At most one pair saves time. Exactly one does if the selected bit is
high. Let P mean that all selected bits in the program are high.

For equality of two words, install one slot per position with
S = A, Z = NOT B and U = B. For disjointness, use S = A, Z = 1
and U = NOT B. In either case the A and B encoders operate
independently. More generally, Z = f(0,B) and U = f(1,B) test
any binary relation f at each position.

The [finite installer](../../../Rule30/GridRevisitPhaseInput.lean)
uses blank exterior cells. For n slots the patch occupies sites
−8650n−7 through 2822n+18 inclusive. A separate two-bit operand
H,L occupies six initial cells in a phase-dependent code.

## The operation

Let T = 8650n. At tick T the receiver has decoded H and L into
individual cells at sites −6 and −5. The rest of the six-cell word
reads 0,H,L,0,0,0. The [phase test](../../../Rule30/GridRevisitPhaseSample.lean)
observes the new pulse exactly when every slot succeeded. Even one
failed slot leaves the clock in its idle phase for at least another
34 ticks.

| Time | Site | Value |
| --- | ---: | --- |
| T+7 | 0 | P XOR (H AND L) |
| T+7 | 1 | P XOR H |
| T+7 | 2 | L |
| T+8 | 1 | H XOR (L AND NOT P) |

With H = L = 0, site 0 at T+7 gives P directly. At the next tick
Rule 30 itself consumes all three outputs for a conditional toggle.
The [raw-cell proof](../../../Rule30/GridRevisitPhaseEdit.lean)
shows that changing only sites −6 and −5 at T changes the operand
to any desired value without affecting the command.

## Timing and counting

[The register](../../../Rule30/GridRevisitPhaseCounter.lean) advances
one step modulo four per 34 idle ticks. At a phase-18 boundary
with register M,L the raw word is 0,M,L,0,0,0. Seven ticks later
its first three cells read (M AND L),M,L on an idle beat, or
(NAND(M,L)),(NOT M),L on arrival.

For n slots and k selected highs the travel time is 8684n−34k.
The earliest possible arrival is T. Each input uses the same width.
Start the register at 2H+L+n and run it through 156n idle phases
before installing the six cells. This phase correction depends
only on the length and operand. At T the total idle duration is
8806n = 34·259n, so the net offset is 260n modulo four, exactly
zero. [The slot proof](../../../Rule30/GridRevisitPhaseMux.lean)
works for every finite list.

## Replay

~~~sh
make orbit_fast
lake build Rule30.GridRevisitPhaseEdit
python -m research.general.grid_revisit.grid_revisit_phase 1100 1100
python -m research.general.grid_revisit.grid_revisit_phase 1100 0011 --disjoint
python -m research.general.grid_revisit.grid_revisit_phase 1100 1110 --operand 1
python -m unittest discover -s tests/python/general -p test_grid_revisit_phase.py -v
~~~

[The runner](grid_revisit_phase.py) samples the ordinary light cone.
Use `--edit 2` for a diagnostic replacing H,L by 1,0 at T.
For all three four-slot programs T = 34,600. The first two panels
read 110, and the third reads 001.

Both outcomes eventually emit a pulse. This operation uses a known
date. A [separate receiver](ALARM.md) turns the same timing difference
into an alarm that can be watched continuously at fixed sites.

## A larger register at contact

A separate [counter installer](../../../Rule30/GridRevisitPhaseStore.lean)
accepts N ordinary dot-product pairs and a nonnegative starting
count A. The initial western record uses 68·(A+130N+1) cells.
All cells farther west are blank. During the wait this region
follows a [reference register](../../../Rule30/GridRevisitPhaseBank.lean)
with a period-34 boundary. Each idle beat advances its leading
one by 68 rays.

At release the entire visible record gives count A+130N−K, where
K is the dot product. Two different values of K at the same length
give different records. The [digit proof](../../../Rule30/GridRevisitPhaseRead.lean)
shows that just m taps suffice when N < 2^m ≤ 126N. Before contact,
those taps also display every m-bit pattern on the same run.
Selecting the taps and decoding their patterns require an external
reader. This counter has a different installation from the small
fixed-site command above.

~~~sh
lake build Rule30.GridRevisitPhaseRead
python -m research.general.grid_revisit.grid_revisit_bank 1010 1101 --bits 7 --count 9
python -m unittest discover -s tests/python/general -p test_grid_revisit_bank.py -v
~~~

[The replay](grid_revisit_bank.py) observes a dot product of one,
a pulse at tick 17,334 and count 528. All 128 seven-bit words occur
in the earlier interval on rays −4, −5, −7, −8, −10, −15 and −16.
