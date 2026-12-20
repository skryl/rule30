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

For a full AVX-512 check with `1 1 0 5:0 --alarm`, the final bit
was 1 and the match occurred on tick 4,839,837. With
`1 0 1 5:0 --alarm` the bit was 0 and all three detector samples
were silent.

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

## Running arithmetic indefinitely

There are two additional ways to use this first decision.

[Cycle](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochCycle.lean)
launches a repeating list of serial jobs at site 1 on tick D.
Each lap passes its computed bit to the next. The
[triple arithmetic commands](SERIAL.md) can conditionally decrement
words of arbitrary chosen width.

[Station](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochStation.lean)
keeps the arithmetic at the same sites indefinitely. Set the polarity
to start with either `[K>0]` or `[K=0]`. Let the western program
supply one new bit per command. At each tick `T=D+65+96*n` the
following cells implement a half-adder.

| Tick | Site | Physical bit |
|---|---|---|
| T | −19 | Stored bit g |
| T | −39 | Operand b from the program |
| T+24 | −19 through −13 | `0110101` iff g AND b |
| T+96 | −8 | Carry g AND b |
| T+96 | −19 | Next register g XOR b |

A separate raw pin at site −10 on tick D+15 holds the complement
of the starting register. Overwriting just that pin redirects the
entire later run. At tick `D+272*m` and site `−3+272*m` the
original unary countdown is still present. Its payload emerges at
`D+272*K+14` on site `11+272*K`. Both survive the pin edit.

The [bridge](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochSwitch.lean)
uses 36 western cells immediately before the countdown, at sites
−40 through −5 on tick D. With the westernmost cell as low bit,
`0xc1eca9f5d` selects positivity and `0xc1eca7b8c` selects zero.
For either decision and either payload a given seed presents
exactly the same 17 successive western boundary pairs. Thus one
[initialization](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochSwitchLoad.lean)
works for every input with the same nominal date. At D+17 the
register has entered the second intermediate record of an active
toggle. The next 48 ticks deliver its computed sum.

[StationOrbit](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochStationOrbit.lean)
proves that an ultimately periodic operand stream gives an ultimately
periodic western tail, shared for a given n, polarity and stream.
[StationFinite](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochStationFinite.lean)
instead gives any finite number of operations with an alternating
western tail and a blank east. The carry detector then stays silent
after the final operation. Both detector theorems start at **D+17**.
They give no exclusion of accidental matches before that date.
The earlier 193-cell detector and this seven-cell carry detector
are different installations.

```sh
make orbit_fast hidden_tile_pin
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_station 1 0 1 110110 --closed --extra 256
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_station 1 0 1 110110 --flip
```

The first run gives register bits `1011011`, carries `100100`
and reports on ticks 63,780 and 64,068. Changing only the pin
gives register bits `0100100` and carries `010010`. In both runs
the countdown reads `10` and the payload is 1.

The repeated additions use one stored bit. They have no operation
yet that changes the incoming count or reloads another unbounded
counter at this station.

For another western attachment, the [moving register](ROTOR.md)
uses each remaining epoch for a fresh arithmetic update. Its three
literal pins also start an unbounded sequence of slower carry stages.
