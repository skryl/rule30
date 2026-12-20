# Spending a decision while keeping its count

For two equal-length input words A and B, an independent address r
and a payload c, set

```text
K = 135*r + Hamming(A, B)
D = 11826 + 4097*(11*n+1) + 34*n + 2667
```

The input contains the two words, complementary operand copies,
a request at record `4*r`, the payload encoding and a serial program.
The overlapping prefixes of Rule 30 compute each equality as a raw
cell and accumulate K in the travel time. The construction works for
arbitrary n and r. It has the same alternating western tail for all
inputs and can use an all-zero eastern tail.

At a site i fixed by word length and program duration, the orbit
splits the work in two directions.

```text
                           i
D                          [K>0]
                         /       \
D+1              serial bit       .
                      /            .
                    ...             .
D+272       subtraction, logic       [K>1]
                  /                     .
                 |                       ...
                 |                         [0] at D+272*K
                 v                            \
        fixed 193-cell alarm                   c at D+272*K+14
```

* Going left, the first decision controls an arbitrary list of
  [serial](../lamp_stop/borrow_script.py) Boolean instructions and
  conditional subtractions. The same 193-cell detector at sites
  −194 through −2 fires exactly once, on the scheduled tick, if the
  final bit is 1. If the final bit is 0 it stays silent forever.
* Going right, at `(D+272*m, i+272*m)` the literal cell equals
  `[m<K]` for every m from 0 through K. Fourteen ticks after
  exhaustion the same moving cell contains c. Its value beyond
  these observations is unconstrained.
* Replacing the first decision with its opposite changes the serial
  input and complements the later payload. This single-cell edit
  diagnoses causality. The ordinary computation needs no edits.

With no jobs, the alarm accepts exactly a mismatch or a nonzero
address. With one NOT instruction (opcode 5, literal 0), it accepts
exactly equal words and address zero. The alarm's installer needs
the scheduled length. It never needs K. In particular, the alarm
does not wait for the countdown to finish.

## Reproduce the moving signals

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch 1 0 1 5:0 000 7:1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch 1 0 1 5:0 000 7:1 --flip
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_phase_fork_wake_subtract_epoch.py'
```

In the first example the decision at tick 63,691 and site 702,672
is 1. NOT, subtraction on 000, and NAND with 1 give register bits
0, 0 and 1. The next unary observation 272 ticks later is 0, and
the payload is 1. With the edit, those same serial outputs are
1, 1 and 0, and the payload changes to 0.

For speed the default replay omits the detector beyond the serial
output. Pass `--alarm` and build `hidden_tile_pin` to include
the full receiver and sample it at the predicted date and its
two neighbors. This installation can take several minutes even
with SIMD acceleration. The all-time result comes from Lean.

## What remains

The detector answers a predicate at a date fixed by input size
and the chosen finite serial program. A universal halt reduction
would need to respond after an unknown number of computation steps.
The surviving countdown is physically present, but there is still
no repeatable instruction here that writes a new value back into
it. The [moving first-change detector](HOLD.md) is a separate
attachment with an external decoder for binary precision.

## Checked statements

* [Epoch](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpoch.lean)
  proves each unary observation and the delayed payload.
* [EpochRead](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRead.lean)
  gives arbitrary western operands and the one-cell intervention.
* [EpochAlarm](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochAlarm.lean)
  connects the first test to a stationary detector on the same run.
* [DistanceAlarm](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldDistanceAlarm.lean)
  proves the arithmetic, finite support above the west tail, and
  the two concrete all-time predicates.
* [DistancePins](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldDistancePins.lean)
  locates the physical input copies and intermediate comparison bits.
