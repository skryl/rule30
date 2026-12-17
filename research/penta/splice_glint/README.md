# Five cells steer and report

[Chime](../splice_chime/README.md) gives a repeating tag source
and two generated wires. A second observer, Glint, uses **the
same five cells for movement and for the entire alarm**.
Ordinary commands can create an exact copy of the alarm at the
very site and phase of a positive event. The walker's earlier
movement distinguishes them.

Start at site `−5`. On every raw Rule 30 tick, including zero,
read sites `j` through `j+4`, western bit least significant, as
a five-bit integer `v`.

* Report if `v = 18`, the word `01001` west to east.
* Move one site west if bit `v` of `0xA30D4194` is set.
  Otherwise stay.

This is the entire observation rule. There is no timer, state
register, access to the program or special treatment of the first
tick. The position itself carries information. The observer is
external and moving. A stationary detector for unbounded runs
remains open.

## An exact decoy on a silent input

Let `p` be the current mode, `b` the operand and `d` the old
register. At tick `65 i + 13`, the generated wire is
`c = b OR d`. The following table describes tick `65 i + 26`.
Coordinates are relative to the packet origin `−27 i`.

| p | c | Word at −12 | Cursor | Report |
|---|---|-------------|-------:|:------:|
| 0 | 0 | 01001 | −14 | no |
| 0 | 1 | 01000 | −14 | no |
| 1 | 0 | 01000 | −11 | no |
| 1 | 1 | 01001 | −12 | yes |

`Glint.location` proves the table. For the low-mode low-wire
case, looking for the positive word at its successful location
and time gives a false positive. The cursor has already moved
two cells farther west. `Guided.signal` excludes spurious
reports on every other tick. The timer values here are consequences
of the proof. The observer uses neither of them.

The movement table was found by branching on still-unassigned
five-bit inputs, requiring a common endpoint while allowing
intermediate paths to differ. Six resulting paths are certified
in Lean by `GlintCert`. The mode, generated wire and next operand
determine the route. The current register and current operand
also affect the wire. All routes end 27 sites west after 65
ticks. `GlintLocal` uses three-tick bounds on the unresolved
eastern edge with separate checks for every intervening tick.
`GlintPatch` proves the same certificate valid after a single
wire intervention. The induction in `GlintScan` derives the
path from actual local observations all the way through the
intervention, including possible changes of route.

## Tag events

`Glint.compiled` applies to every periodic Chime program using
the AND test. An alarm occurs iff the corresponding ordinary
cyclic tag tape empties. Its first alarm is at tick `65 i + 26`
iff the tape first empties at step `2(i+1)`.

The repeating NOR, NOR, OR trials from Chime work unchanged.
For any `n`, the first `n` actual OR probes miss. Then the
walker reports exactly at `195 k + 156` for every `k ≥ n`.
The draining source first empties at step `6(n+1)`. On the same
physical orbit the always-regenerating source has a high even
head at step `6 k + 4` exactly for the positive trials.
The repeated tail has this latter interpretation.

`silentRun` proves silence forever on the all-low control.
`flipped` gives the entire same report schedule as the positive
program after a single diagnostic change of the generated
low to high at site `−4−81 n`, tick `195 n+13`, on that
silent run. The ordinary positive program uses a periodic row
description and no interventions.

Every fixed source here has finitely many phases and one register
bit. Increasing the period allows arbitrarily many initially
unsuccessful trials. These statements do not establish
universality or an internal physical cursor.

Run `python -m research penta_splice_glint --misses 2 --reports 3`.
The finite replay displays the decoys, checks both ordinary
cyclic tag computations against physical heads and replays
the single-wire diagnostic. Tests are in
`tests/python/penta/test_penta_splice_glint.py`.
