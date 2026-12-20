# A chain of live OR updates with a fixed alarm

A register moves west. At each visit a **single cell** holds its current
value D. A second cell 879 sites west holds the next operand X. Rule 30
writes D OR X into the next register cell. The tape can contain any finite
sequence of operands, including none. No intervention or observation is
required between visits.

After the last update the same register and another raw bit F determine
whether the [193-cell stationary detector](ALARM.md) ever fires. Just
watch sites −194 through −2 for the same word on every tick. The tape
length sets a deadline internally, so this does not yet announce the halt
of an open-ended computation.

## Reading one run

[The source](../../../Rule30/GridRevisitPhaseCircuit.lean) uses four input
bits A, B, C and F. One site writes A OR B at tick 155 and the AND of
that value with C at tick 375. The register starts at the complement of
this second result at tick 1909. With A=1, B=0, C=1, F=1 and tape 10
the [ordinary replay](grid_revisit_phase_fold.py) gives the following.

| Tick | Register site | D | Other site | Other bit | Operation |
| ---: | ---: | ---: | ---: | ---: | --- |
| 1909 | 151280 | 0 | 150401 | 1 | Write 1 |
| 3447 | 150787 | 1 | 149908 | 0 | Write 1 |
| 5223 | 150175 | 1 | 148102 | 1 | Accept D OR NOT F |

The word appears at tick 1,015,796. In a separate diagnostic, change
only site 150787 at tick 3447 to zero. Site 150175 then reads zero at
5223 and the alarm never fires.

[The instruction proof](../../../Rule30/GridRevisitPhasePins.lean)
gives the exact raw input and output cells at every visit. For X=0
the next register is 612 sites west after 1776 ticks. For X=1 it is
493 sites west after 1538 ticks. At the final visit F is 2073 sites
west. The alarm condition is D OR NOT F.

[The intervention proof](../../../Rule30/GridRevisitPhaseDecision.lean)
applies at **every split** of any tape. Replace only D after reading it.
Every later report is the OR of that replacement with the intervening
operands. The detector then tests the replacement OR the remaining
operands OR NOT F. In particular with F=1 and a remaining tape of zeros
the result depends on that one cell at any depth. X and F are stored as
instruction patterns with identifiable raw cells. The intervention
theorem concerns D.

A [separate experiment](PAIR.md) identifies two adjacent, jointly
editable cells inside each zero instruction. Their implication controls
the next report and the eventual alarm.

## How the timing works

The [period-34 commands](../../../Rule30/HiddenFollowPhase.lean) have
states base, low and high. Let H be one for high and zero otherwise.
A command b updates H to b AND NOT H. Each incoming H=1 costs 34
extra ticks. A pair of commands 1, NOT X therefore applies
H ← H AND NOT X. It pays exactly one such charge regardless of H and X.
The [tap](../../../Rule30/HiddenFollowPhaseTapCore.lean) inside command
one carries D = NOT H. The [register proof](../../../Rule30/GridRevisitPhaseRegister.lean)
tracks this cell through every pair.

The [installer](../../../Rule30/GridRevisitPhaseControl.lean) writes the
following commands from east to west, after the source and bridge.

1. For each X write 1, NOT X.
2. Write 1, 1 and then NOT F, F, 0, 0 to gate and reset.
3. For each X write 1, X and finish with one zero.

The last group balances both width and time. It starts after the final
live read. The full command region measures 6930 + 4419n cells for n
operands. The receiver boundary has initial phase 94 + 52n. Its common
deadline is d = 6622 + 3314n. Acceptance brings the first pulse at d.
Rejection delays the pulse by 34 ticks. The receiver is the same for
every input of that length. The exterior periods stay fixed for every
length.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
lake build Rule30.GridRevisitPhasePins
python -m research.general.grid_revisit.grid_revisit_phase_fold 1 0 1 1 10
python -m research.general.grid_revisit.grid_revisit_phase_fold 1 0 1 1 10 --flip 1
python -m research.general.grid_revisit.grid_revisit_phase_fold 1 0 1 1 00000100 --short
python -m unittest discover -s tests/python/general -p test_grid_revisit_phase_fold.py
~~~

The full replay builds the receiver once, runs Rule 30 and samples
the detector within one tick of the possible report. The all-time
proof is in Lean. The faster `--short` replay omits the receiver and
stops at the contact bit. It checks the same commands and register
updates and makes no detector measurement.
