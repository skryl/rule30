# Writing a bit and restoring its address

A single Rule 30 row holds an eastern count i, a western register
initialized using count a, and one of 16 fixed instructions u. The
instruction occupies the same 428 sites (0 through 427) in every row.
All backgrounds are blank. The word of interest has six bits.

    time                     sites             contents
    t = 12i                  t−6 … t−1         v | address
    t = 12i + 324            t−6 … t−1         w | address

The five address cells return to their actual starting values. They
encode the residue r = (a + i) mod 4. In increasing site order, the
codes for 0, 1, 2 and 3 are 00010, 11110, 01010 and 00110.
The change to the sixth cell is

    w = v XOR bit_r(u)

For example, u = 8 is a controlled flip when both bits of the residue
are high. The [instruction table](VISIT_COMMAND.md) lists every
function. The shorter 252-site instruction returns a bit and has a
moving completion signal. The 428-site version restores the five
address cells and accepts either value of the target.

## Try both target values

```sh
python3 -m research.general.grid_revisit.grid_revisit_visit_write 5 2 8
# avx512 target | five address cells
# tick 60, site 54   0 | 00110
# tick 384, site 378   1 | 00110

python3 -m research.general.grid_revisit.grid_revisit_visit_write 5 2 8 --invert
# avx512 target | five address cells
# tick 60, site 54   1 | 00110
# tick 384, site 378   0 | 00110
```

Here the sum is seven and the residue is three. Only initial site −6
differs between the two runs. The [replay](grid_revisit_visit_write.py)
takes two raw samples from each orbit. It uses the known eastern count
to schedule them. No cells are modified during these runs.

## What Lean checks

* [The instruction field](../../../Rule30/GridRevisitVisitWriteData.lean)
  consists of 25 records in scan order, each 14 or 20 sites wide.
  They produce a sequence of full clock periods and a shorter final
  signal. The number of periods can vary, but their combined duration
  with the final signal is always 324 ticks.
* [The register law](../../../Rule30/GridRevisitVisitWriteCell.lean)
  covers all four address values with either target and arbitrary
  data beyond those cells. Applying the register transformation twice
  restores all six. That algebraic identity alone provides no second
  physical instruction.
* [The orbit theorem](../../../Rule30/GridRevisitVisitWriteRun.lean)
  proves one update on any compatible western field. The
  [ordinary row](../../../Rule30/GridRevisitVisitWriteBoard.lean)
  realizes this for all i and a. An external decoder can still recover
  the sum with an opcode-dependent offset on that standard input.
* [A one-cell intervention](../../../Rule30/GridRevisitVisitWritePersistent.lean)
  at any tick on the target ray reverses its value at every later tick
  and leaves the five address rays alone. The proof uses Rule 30's
  [dependence on the left neighbor](../../../Rule30/BobbinRelayRecFront.lean).
  The target can change over time in both runs. It is the difference
  between the two runs that persists.

This is a finite write on moving cells. Further work must show how the
updated value can choose later operations repeatedly, and how a
computation can signal its own termination at a fixed physical detector.

[Two writes on one orbit](VISIT_DUET.md) now supplies twenty pairs of
operations and a moving signal that identifies both results.
