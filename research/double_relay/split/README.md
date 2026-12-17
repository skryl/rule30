# One-bit eastern register and two independent counter heads

`Rule30.DoubleRelaySplitInput` proves a two-counter strict comparison in
`Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split`. The detector
reads **00001 at physical sites 9 through 13** at every tick. It first
matches at tick **512X + 7** when X < Y. For X ≥ Y it never matches.

Each input controls a separate half of the initial row. A fresh single
one in the live blank gap replaces the X countdown even between
instructions. The physical zero flags drive a strict gate, XOR and OR.
The strict output itself moves six more sites to become the reporting
bit of the detector.

## Layout

* Sites below 20 depend only on Y. Use the inverse bank of
  [Balance](../balance/README.md) translated to put its origin at
  physical −512Y. The last one in this half is at 19 − 512Y.
* Sites at and above 20 depend only on X. Write a single one at
  20 + 512X and leave the rest blank. The proof allows an **arbitrary
  infinite continuation** strictly east of that one.
* The canonical patch starts at −35 − 2048Y and has length
  56 + 512X + 2048Y. The left exterior repeats `10` indexing outwards,
  and the right exterior repeats `0`. The Lean encoder uses the counts
  of true and false in the input word for X and Y.

Every pair of positive counters reproduces this layout 512 ticks later
with both counts decreased by one. A zero X stops that reproduction by
bringing the one to the station. A zero Y closes the station for good.
The bank is constructed solely from Y. Neither initial half needs to
evaluate the comparison.

## Instructions and readout

| Label | Instruction | Positive exit | Zero exit |
| --- | --- | --- | --- |
| first | DECJZ X | second | last |
| second | DECJZ Y | first | spin |
| last | DECJZ Y | halt | spin |
| spin | DECJZ Y | spin | spin |
| halt | HALT | | |

`sim` is a `Two.Realizes` proof. The first instruction takes one tick.
The positive loop returns to first 511 ticks later. The two terminal
cases enter halt on the detector tick or spin when the absorbing
half-line forms at relative tick 13. The spin relation only needs
Y = 0 and a locked half-line. The full counter reader applies at first,
second and last, through the final test.

`observed` reads the PC and both ordinary naturals from the row alone,
with a common spatial search limit at least max(512X, 512Y + 1). Let
d be the distance to the first one scanning west from 18. Then Y is
⌊(d + 2)/512⌋ and the second instruction is active exactly when
d mod 512 belongs to {1, 510}. On first, scan east from 20 and divide
the distance by 512. On the second instruction, sites 17 XOR 20 select
last with X = 0, or second with its decremented X read by scanning
east from 21 and dividing by 512.

## Live tests and interventions

For a checkpoint row write A for its bit at 20 and B for its bit at 19.
They indicate X = 0 and Y = 0 respectively. `control` proves the following
values uniformly over all live checkpoints and allowed tails.

| Ticks later | Site | Raw bit |
| --- | --- | --- |
| 1 | 17 | B |
| 1 | 19 | A AND (NOT B) |
| 1 | 20 | A XOR B |
| 2 | 18 | A OR B |

When both counts are positive, flipping the strict output at +1 site 19
forces a report at +7 (`force`). When only X is zero, clearing that
same physical output defers the report to +8 (`defer`).

More generally take a shorter S < X and any tick t ≤ 512 min(S,Y).
Flip the single blank site **20 + 512S − t**. The original head remains
in place. `reroute` proves the edited row eventually reports exactly for
S < Y. `resume` proves the simulation relation and both full readouts
at every subsequent pair of instructions with values S − i and Y − i
at checkpoint 512i. This gives an arbitrarily late one-bit change from
an infinite silent computation to a finite halting one. For S < Y,
`retimed` extends the first-report formula through t = 512S + 7, counting
the edited row itself as elapsed time zero.

The zero-bank silence proof tracks a prefix guaranteed to agree with
the calibrated reference ending at site 19. At each tick a true
boundary cell protects its site from any unknown eastern neighbor.
The last guaranteed site drops only to 13 by tick 13. The alternating
half-line through 12 then remains fixed forever. The positive case uses
a literal leading one moving west through blanks and the four blank
cells immediately preceding it.

## Replay

```sh
lake build Rule30.DoubleRelaySplitInput
python3 -m research double_relay_split 6 4 --backend python
python3 -m research double_relay_split 6 4 --edit 3 513 --backend python
python3 -m unittest discover -s tests -p test_double_relay_split.py -v
```

The unedited run stays silent. The edit inserts a one at site 1043 on
tick 513 and the first match occurs on tick 1543. Replay checks the
finite prefix using exact Rule 30 light cones. The infinite guarantee
comes from the Lean proof.

This fixed program only decrements. The one-site interventions diagnose
causal dependence externally. A repeated autonomous source of replacement
heads and general independently programmable counter writes remain open.
