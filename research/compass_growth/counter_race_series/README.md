# Repeated comparisons using the unspent register

Give the [split-input comparison](../counter_race/README.md)
any finite list of X refill amounts. Each reached refill consists
of actual INC X instructions. Y retains its unspent units across
the handoff. The next DECJZ loop tests both registers on the same
ordinary Rule 30 trajectory. X and Y at launch have no bound.

For a list of length k and total W, the generated two-counter
table has **20 + 2k + W labels**. The very same stationary 0011
at sites −2 through 1 reports a halt exactly when Y ≤ X + W.
On larger Y the continuing transfer starts with Y − X − W
units and triples its amount each round.

## How to replay

```sh
lake build Rule30.CompassGrowthCounterRaceHandoff
python3 -m research compass_growth_counter_race_series 1 4 2 1 --backend python
python3 -m research compass_growth_counter_race_series 1 5 2 1 --backend python
python3 -m research compass_growth_counter_race_series 1 3 0 1 --legs 1 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race*.py'
```

The first two numbers are X and Y. The rest give successive refills.
In the first two commands X starts at one, then receives two new
units and finally one. The programs and all negative initial sites
are identical in these two runs.

| Tick | Completed instructions | Registers for Y = 4 | Registers for Y = 5 |
|---|---|---|---|
| 0 | 0 | 1, 4 | 1, 5 |
| 1144 | 5 | 2, 3 | 2, 4 |
| 3146 | 11 | 1, 1 | 1, 2 |

The Y = 4 run gives its first detector hit at 4030. For Y = 5,
the first growth instruction starts at 4068 with Y = 1.
The detector stays silent forever on this run.

The replay reserves sampling windows on the exact light cone. It
computes the required part of the inverse lower field, keeping
the rightmost discrepancy and the full portion below it needed
for all reads. Higher bits alone determine these cells during
backward construction. The `--full` flag builds the entire finite
patch. Tests compare both paths. All detector ticks through the
selected horizon are observed. Only the replay horizon depends
on `--legs`.

## Compiling a table

Start with the twenty-label comparison and growth program.
Prepending refill n adds an X test, a Y test and n increment
labels. Its loop tests X first. On X positive it decrements X,
then tests Y. On Y positive it decrements Y and loops. On a Y
zero it halts. An X zero starts the n increments and enters the
rest of the program. A zero-size refill proceeds directly.

The last comparison retains the original Y-first convention.
Its extra refund on X zero preserves the exact surplus before
entering growth. The X-first stages and the last comparison
can all be observed with one fixed stationary detector.

Each refill n gets a timing allowance f(n) = 1 + floor(n / 286).
Write U for the sum of these allowances and S = U + 1. Within
each positive comparison loop one pair of decrements takes
286 S ticks. The interval 286 f(n) is enough for the X zero
test and each of the n separate increments.

Use the ordinary split-input launch on physical amounts

```text
A = U + S (X + W)
B = U + S Y
```

Negative sites depend only on X and the fixed program. Nonnegative
sites depend only on Y and the fixed program. There is no choice
of stop date or successful branch in either field. If the detector
fires, its first tick is 286 B + 26.

## Physical readout

Before a comparison let u and w be the remaining total allowance
and refill amount, including the current stage. That stage's X
test always uses site

```text
j = −44 − 286 (u + S w)
```

It reads 101 starting at j on zero and 001 on positive. The next
ordinary tick at j + 1 writes zero or one respectively. Changing
the first input bit alone changes this output. Every Y test uses
the ordinary three-cell receiver at sites 0 through 2. Its zero
write completes the stationary detector. Both last-stage tests
reuse the [original read sites](../counter_race/README.md).

Suppose the list begins with a prefix P followed by refill n and
a remaining list R. If Y ≥ X + sum(P), that refill is reached.
Put M = X + sum(P). The handoff occurs after exactly

```text
2 M + length(P) + 1 + sum(P) + n   source instructions
286 (allowance(P) + f(n) + S M)    ordinary Rule 30 ticks
```

The resulting source state has X = n and Y = original Y − M.
Let u and w now count only R. The same row has the following
first mismatches with the periodic wall on either side of zero.

```text
left  = −44 − 286 (u + S (n + w))
right =  14 + 143 (u + S (original Y − M))
```

All intervening cells equal the wall. Each reached refill is
therefore visible in the physical interval. The theorem includes
the case where Y was just exhausted. The next Y test can still
stop the machine.

## Scope

The order of the refills belongs to the finite table and its
read schedule. Only W and U influence the physical launch.
For example, interchanging two refills leaves that row and its
alarm time unchanged. This construction uses repeated subtraction
with fixed programmed addends. It has no mechanism to store an
arbitrary new addend selected during execution or to choose the
next refill from physical data. The continuing growth phase uses
the same three-position observer as the single comparison.

## Lean proofs

Relative to `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race`

| Results | Guarantees |
|---|---|
| [Scale.simulation](../../../Rule30/CompassGrowthCounterRaceScale.lean) | Scaled final comparison and exact growth entry |
| [Device and Layer.size](../../../Rule30/CompassGrowthCounterRaceDevice.lean) | Finite table interface and label count |
| [Layer.contact, chooseX, chooseY](../../../Rule30/CompassGrowthCounterRaceLayer.lean) | Physical writes selecting both branches |
| [Layer.loaded, fillStep](../../../Rule30/CompassGrowthCounterRaceLoad.lean), [simulation, compose](../../../Rule30/CompassGrowthCounterRaceCompose.lean) | Every increment and reuse of the next table on one orbit |
| [Series.size, separate, correct, first, surplus](../../../Rule30/CompassGrowthCounterRaceSeries.lean) | General list compiler, binary split and all-tick detector |
| [Layer.travel](../../../Rule30/CompassGrowthCounterRaceTravel.lean), [Series.advance](../../../Rule30/CompassGrowthCounterRaceVisits.lean), [Series.handoff](../../../Rule30/CompassGrowthCounterRaceHandoff.lean) | Exact source count, physical date, state and raw endpoints after each reached refill |
