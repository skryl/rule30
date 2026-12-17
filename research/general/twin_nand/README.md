# A physical NAND result feeds the next gate

`Rule30.RecurrentTwinCausal` proves the following behavior of a
single Rule 30 orbit. A finite command stream and two raw bits are
encoded in a finite patch on a fixed period-12,238 left background
with a blank right end. No changes are made during the run.

* The two bits at sites 21 and 32 are independent. Their NAND is
  the cell at site −120 on tick 420. This is the initial bit G.
* Each command carries two bits C and Z. Three separate physical
  cells hold C, G and Z. Four ticks later the first two cells have
  become [C = G] and G. Their NAND stays the same.
* A cell on the ray of Z takes the value
  **F = Z XOR NAND(C, G)**. The next gate receives this actual
  result as G. This transfer works for all eight combinations of
  C, G and Z, and at every position in a finite program.
* After the last command the same background supplies CZ = 10
  indefinitely. This makes a fresh copy of the circuit compute
  NOT on every further visit.

The four commands act as follows.

| CZ | F |
|----|---|
| 00 | 1 |
| 01 | 0 |
| 10 | NOT G |
| 11 | G |

## Positions and timing

Let E be the number of command turns before this instruction and
set N = 34 + E. A turn takes 13 ticks. Local tick t means global
tick 13N + t. Ray y means global site y + t − 6N, so a ray moves
one cell right per tick.

| Local tick | Rays | Physical contents |
|-----------:|------|-------------------|
| 0 | −2 | NOT C |
| 47 | −2, 4, −23 | C, G, Z |
| 51 | −2, 2, −23 | [C = G], G, Z |
| 65 | −23 | F |
| 84 | −48 | F |
| 88 | −54 | F |

Checkpoints alternate between the first and second visits. The
last two rows give a common delay of 37 ticks after either visit.
The three 19-bit control words, with the lowest bit first in space,
are as follows. The remaining turns use the background word 280326.

| CZ | First | Second | Third |
|----|------:|-------:|------:|
| 00 | 393736 | 190687 | 280326 |
| 01 | 403555 | 458662 | 280327 |
| 10 | 280326 | 280326 | 280326 |
| 11 | 366640 | 172636 | 280326 |

`Twin.program` gives both visits. `Twin.transfers` identifies the
output with the actual high cell of the next visit.
`Twin.left_tail`, `right_tail`, `raw` and `apart` give the patch
bounds and two raw sites. `Twin.short` uses 52 turns, or 676 ticks,
from each launch to the next. The short seed has linear size in
the command count.

## Reading every old record on one row

`Twin.sparse` uses a longer spacing so every previous triple and
reader is present at the current checkpoint. It uses the same
control words with extra periods of the background between them.
The finite program is compiled for the chosen schedule.

`Twin.archive` proves that every record i through n still decodes
its command and G at checkpoint n. Every recorded triple computes
F into its own reader on the same row 37 ticks later.
`Twin.gates` proves that each reader equals the next record's G.
This simultaneous archive uses very large times and seed lengths.
The waiting times are synchronized using powers of two and the
blank right tail, as in `RecurrentCoupleClock`.

## Causal checks

The comparison orbit can change the two operands of the chosen
visit independently and can also flip the output cell at tick 65.
All 128 combinations of CZ, G, visit, two operand changes and output
change return a certified 102-cell packet. `Twin.intervention`
identifies the following input with the actual output after the
changes. `Twin.normal` and `unedited_test` recover the original orbit.
`Twin.target_change` separately checks that changing Z alone flips
the output on its ray. The packet return after this last single-site
test is outside that theorem.

Even in the comparison orbit, a later sparse board retains both
changed operands and the changed output. A change at tick 65 appears
as a changed Z in the later record. `Twin.saved` and `Twin.measured`
show that the resulting archived triple reports its own gate law.
`Twin.difference` identifies exactly how far a single output change
propagates. It reaches all successive enabled gates until a command
with C = 0 resets the chain. In the background continuation the
difference persists indefinitely by `Twin.permanent`.

## Replaying the short schedule

```sh
python -m research recurrent_twin 11 00 01 10 11 --count 8
python -m research recurrent_twin 11 00 01 10 11 --count 8 --edits 000 101
python -m unittest discover -s tests -p 'test_recurrent_twin.py' -v
```

The program columns use CZ order. Each visit prints three bits in
low, high, target order, and each optional diagnostic mask specifies
low, high and output changes. The script evolves the entire sampled
light cone from tick zero. The tests cover all 128 packet cases.

The autonomous continuation carries a single Boolean result. Arbitrary
old records can still be read in parallel, but only the newest result
has been routed into the growing end. A simulation of unbounded
computation still needs a mechanism to use earlier data there.
