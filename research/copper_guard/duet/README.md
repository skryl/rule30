# A four-state controller on a generated queue contact

On one ordinary Rule 30 orbit, a Duet program executes a sequence
of arbitrary maps on four states. A fixed pair of sites reads the
final decision. The same orbit runs a binary cyclic tag program.
A match at a specified launch puts the decision on its physical
head tap. The receiver itself has no access to the launch schedule.

## From transitions to a signal

Write `q` for the first bit of the last state. Four ticks after
the last instruction, five consecutive cells are

| q | outlet |
|---|---|
| 0 | `00110` |
| 1 | `00001` |

The second state bit and the higher payload are arbitrary. The
rail has five high cells at its eastern end. Its remaining cells
are chosen from the empty approach to a two-input OR gate.
The first two arriving rays carry the complement of `q`. A high
guard suppresses all reports. Without it, the fixed 01 detector
reports exactly at the stated first tick. The same decision is
visible by loss of recurrence at site zero.

The compiler writes one instruction per transition. A state is
present at every boundary, 3,040 ticks and 1,056 cells apart.
`Board.intermediate` gives the actual read sites. `Board.encode`
works with a fixed periodic left wall and a blank right exterior.

## What the source adapter proves

* `Board.Matches` certifies liveness, head value up to a fixed
  polarity, and width at a rank chosen before the run.
* `Matches.command` and `unique` give ordinary binary parsing
  and a unique next move. `Matches.chain` identifies the same
  signal on the genuine command tap and at its later crossing.
* The interventions are separate runs. A launch edit erases that
  head from every parse and reverses the later sample. A single
  edit at the crossing itself suppresses the alarm indefinitely.
* `Witness.begins` supplies a common simulation relation once the
  source adapter proves the selected predicate agrees with source
  exhaustion and that the exhausting launch precedes the alarm.

The Duet program and source tape may encode related input data.
The matching certificate is essential. This construction does
not discover the rank of an unknown future halt or prove a causal
effect on the alarm from a launch edit alone.

## Verification

Build `Rule30.CopperGuardDuetSimulation` with Lake. The Python
test `tests/python/copper_guard/test_copper_guard_duet.py` also compares scalar and
native replay of the transition train through the four-tick
outlet. The full queue and receiver are covered by the Lean proof.
