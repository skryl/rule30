# Read the quotient from earlier INC X writes

The [division machine](../counter_race_division/README.md) formerly
installed a Y-zero probe and a separate X-zero probe on every positive
pass. This version removes **every X-zero probe**. Lean proves the same
ordinary two-counter program on the new Rule 30 input, with the same
stationary `0011` detector. On a refill the receiver reads only the
current finite suffix from site 6. Its other argument is the fixed
program parameter P. The receiver recovers the full X balance and the
number of successful refills, with no input amounts, clock or pass index.

The price is an unbounded spatial read. The [four-site finite reader](../counter_race_reader/README.md)
still applies to the former installation. The new installation has local
word `0001` at sites 4 through 7 at **every** X refill, including zero.
This makes the change visible in a direct replay.

## What remains on the input

The nonnegative half depends only on X. The negative field depends only
on P and Y. At alignment m, starting with m = 2, install a probe at
m + Y. For positive Y, replace Y by q = floor(Y / 13) and m by
m + 26q + 39, and continue through the empty prefix. The construction
does not test the digit predicate or cut the list at a halting prefix.

For d positive numeral prefixes the old layout had 2d + 1 probes and
the new one has d + 1. The initial comparison stays unchanged. It
triggers the detector on X ≠ P. On equality, a digit in
{1, 3, 7, 8, 11, 12} eventually triggers the detector. Otherwise the
empty prefix launches the same forever-silent growing suffix.

## How the receiver works

Write C = 286(P + 1) + 3 and A(n) = C + 135 + 11n. The initial
rightmost one on equality is E = 15 + 143(P + 1). The rightmost one
advances by one site per tick. The receiver can trim any blank padding
from a finite crop ending at or beyond that one.

For a single Rule 30 step from x to w, the inversion law is

```text
x[k-1] = w[k] XOR (x[k] OR x[k+1]).
```

Starting at the right blank exterior, this recovers earlier bits by
moving left. The value of site 6 at age d depends only on the present
suffix starting at 6 + d. The Lean proof works with this recurrence.
Python packs the earlier bits of each moving column into an integer
and computes its prefix XOR in parallel.

Suppose i successful X debits have occurred and r = Y mod 13.
The current absolute tick and the previous two kinds of writes satisfy

| Event | Tick or age |
| --- | --- |
| Current DEC X | A(m + 13(q + 2) + 13i) |
| Last Y-zero write | age 11(26 − r + 13i) − 1 |
| Unspent INC X at depth j | age 296 + 286i + 143j |
| Same credit when written | A(m + 13(q − i − j) − 1) + 1 |

Looking for the first low site-six write of age 11D − 1 for D ≥ 1
gives D = 26 − r + 13i. This determines i = floor((D − 14) / 13)
and r = 26 + 13i − D. The receiver does not receive i or r as input.

At each candidate depth j, read the credit and check for an end mark.
The first pass uses the actual equality mark at C. On later passes, if
the preceding digit was v, the candidate age of its Y-zero write is

```text
11(195i + 65 + 13r − v) + 2002j − 1.
```

All thirteen v are checked. The last one on the right gives the
earliest possible visit, so a candidate predating that visit is ignored.
For j < q − i all visible candidates correspond to ordinary positive
writes. Exactly at j = q − i the genuine mark is found. The first
missing credit gives the whole remaining X balance. DEC X needs just
the top entry plus the consistency check below.

## What a deletion proves

Every possible thirteenth success is on the grid n = 1 mod 13. A
Y-zero contact in that color would have halted the machine. At an
actual refill every earlier slot of this color therefore contains a
high write. The receiver checks this redundant condition independently
of its cursor. A deleted credit then forces it to report empty even
when the edit has also moved the inferred cursor.

At **any** positive refill and for **any** still-unspent INC X,
`Store.intervention` proves both counterfactuals.

* Set site 6 to zero on the actual INC X tick and evolve back to the
  nominal refill time. The same receiver returns empty.
* Flip only site 6 + 296 + 286i + 143j in the current row. The receiver
  again returns empty.

This is an intervention on the receiver at a specified time. The proof
does not assume that a damaged row still follows the source program.
The consistency check can reject changes to older slots as well.
A canonical credit by itself is always high, so the end marks supply
the essential boundary information. The Y contacts remain installed
from the numeral prefixes. No arbitrary table is implemented.

## Replay and proof

```sh
lake build Rule30.CompassGrowthCounterRaceStoreCrop
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_store.py'
python3 -m research compass_growth_counter_race_store 0 0 26 --erase 0 1
python3 -m research compass_growth_counter_race_store 1 1 169
```

For P = X = 0 and Y = 26, the first three X visits at ticks
1018, 1161 and 1304 read balances 2, 1 and 0. All three local words
are `0001`. The unedited machine reaches the growing suffix with no
alarm. In replay, erasing the first INC X at tick 579 also causes the
physical alarm at tick 620. The corresponding one-site change at
tick 1018 is site 445. For P = X = 1 and Y = 169 a second positive
pass occurs and the unedited alarm first fires at tick 5625.

The Lean namespace ends in
`Race.Cancel.Feedback.Cascade.Division.Store`. Useful entry points are
`count`, `Pass.noRefill`, `finiteRead`, `intervention`, `simulation`,
`launched`, `realizes` and `behavior`. The simulation checks positive
delays and every intermediate detector tick for each ordinary instruction.
Python decodes the live inputs before checking the emitted instruction
sequence against the independent machine table.
