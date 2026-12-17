# Repeated ternary division on a single incoming wave

A 23-label two-counter program repeatedly replaces Y by ⌊Y/3⌋
when X starts empty. The entire Y field is periodic material
ending in three ones and a blank tail. The successive quotients
come from meeting the **same** approaching wave on a round trip.
The input contains no list of pass lengths, quotient digits or
future branch choices.

All Y zero tests use individual Rule 30 bits. The reader has one
unbounded position in the original physical coordinates. It
moves at most one site per tick and can test coincidence with
site −1. It has finite control, no second walker and no moving
reference line. The separate stationary detector checks for
`0011` on sites −2 through 1 at every tick.

This is a different source table from
[Division](../counter_race_division/README.md). The present
construction dispenses with stored numeral prefixes. The cost is
a more restricted halting condition. Every input with X = 0
halts, though Y controls all the division passes and the exact
time of the alarm.

## Input and branches

The effective encoding has a fixed cut before site 12. The
lower sites depend only on X and the upper sites only on Y.
The backgrounds are the period-143 ether in the west and zeros
in the east. When X = 0 the terminal block of three ones in
the upper field begins at site 13 + 429Y. The row to
its west is exactly the ether at phase 12.

The first DEC X reads site 11. On a positive X, let n = X−1.
A separate [lower probe](../counter_race_feedback/README.md)
supplies the later X tests at site 5 on ticks 424 + 11i, for
0 ≤ i ≤ n. Site 4 on the final test selects STOP or a loop
that increments X forever. The successful residues of n modulo
13 are 0, 1, 3, 5, 9 and 10. On that branch the first alarm
occurs at 444 + 11n, nineteen ticks after STOP. On the other
branch the detector remains silent forever. This arm leaves Y
alone. The increment loop has no physical readback of its
growing value.

## How one front becomes the next quotient

For X = 0 and input Y, let m be the amount at the beginning of
a pass, and T = 858(Y−m). The program visits BEGIN with registers
(0,m) at T+25. The reader stands at zero. DEC Y consults site 2.
An empty Y leads to STOP one tick later, exactly at the first
stationary alarm. A positive Y starts the eastward leg.

At the i-th outward test, for 1 ≤ i ≤ m, the registers contain
(⌊i/3⌋, m−i). The program label retains i modulo 3. These tests
have particularly simple geometry.

| Quantity | Value |
|---|---|
| Ordinary tick | T + 286i + 7 |
| Reader position | 286i − 18 |
| Sample site p | 286i + 11 |
| Bit at p | 0 for i < m, 1 at i = m |
| Next bit at p+1 for i < m | 1 |

Each complete group of three debits earns one INC X. That
instruction reads the just-written one at p+1. The terminating
debit sees one at p and goes directly to BACK.

Write m = 3q+r with r in {0,1,2}. The final outward instruction
takes 17 + 572r ticks with signed displacement 17 − 286r.
These three bounded corrections land the reader at 858q−1 on
tick T + 858(m−2q) + 24. Each positive DEC X and INC Y pair
then moves 858 sites west in 858 ticks. At site −1, DEC X takes
its zero arm back to BEGIN in one eastward tick. The registers
are now (0,q).

The wave center at relative tick t is 13 + 429m − ⌊t/2⌋.
After 858(m−q) ticks this is precisely the center for q.
The same shift preserves the 26-step phase. Thus the original
wave satisfies the full smaller-input invariant on the next
visit to BEGIN. The formulas for m, q and T are proof facts.
The controller receives only its label, position test and
bounded-offset samples. Each simulated instruction consumes
between 1 and 1161 ticks.

For Y = 81 the replay visits 81, 27, 9, 3, 1 and 0. It executes
253 instructions through the first alarm at tick 69,524.

## A single bit can change all later passes

At any outward test with 1 ≤ i < m, the word from p−1 through
p+3 is `10100`. Replacing the zero at p by one gives `11100`,
a valid phase-25 front for amount i. This cancels the write at
p+1 on the very next tick and makes the reader turn. The altered
row represents the same X credits, same PC and same position
with Y now zero.

No reset of the reader, change to the other cells or computation
of a replacement prefix is needed. From this instant onward the
entire reader trajectory, including every tick between instructions,
equals that of the independent input (0,i) from its own terminal
outward test. The next pass uses ⌊i/3⌋. The alarm moves from
T + 858m + 26 to T + 858i + 26.

The change can be made after arbitrarily many completed passes.
A second one can be made on the freshly formed quotient. For
(0,24) the following runs have the same initial row.

| Intervention | First changed test | Second changed test | First alarm |
|---|---:|---:|---:|
| None | — | — | 20618 |
| Turn at i = 17 | 4869 | — | 14612 |
| Then turn at i = 2 in the new pass | 4869 | 10875 | 12038 |

The second test at tick 10875 is absent from the original reader
trajectory. Both interventions are diagnostics. Ordinary runs
have no external writes. The observer is still external and the
return-leg X test uses its physical position. This gives one
fixed program and does not establish a universal interpreter.

## Verification

The [Lean entry point](../../../Rule30/CompassGrowthCounterRaceReboundResult.lean)
imports the complete proof in the namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound`.

- `encoded` and `splitAt` establish the effective independent input fields.
- `At.advance`, `Follows.actual`, `Seen.step` and `realizes` connect
  each source instruction to ordinary ticks and the fixed detector.
- `outcome`, `stops`, `increments`, `full` and `report` classify the runs.
- `Pass.smaller`, `rounds` and `renewal` prove successive quotient visits.
- `DebitAt.reuse`, `At.equal`, `DebitAt.legal`, `unbounded` and
  `two_changes` prove the single-site continuations.

The replay uses packed right-moving coordinates. The cut arguments
count observed passes from zero and actual paid units from one. An
independent source interpreter checks the instruction stream after
the reader has run.

```sh
lake build Rule30.CompassGrowthCounterRaceReboundResult
python3 -m research compass_growth_counter_race_rebound 0 81
python3 -m research compass_growth_counter_race_rebound 0 24 --cut 0 17 --cut 1 2
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_rebound.py'
```
