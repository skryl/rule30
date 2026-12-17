# Growing transfers with one reader and one blind walker

For all natural inputs X and Y, the same ordinary two-counter
program compares the registers and halts exactly when **Y ≤ X**.
On Y > X the same physical Y wave supplies every unit of the
difference. The reader then alternates between the origin and a
blind walker. Each return doubles the amount transferred, and the
two debit decisions on the eastbound leg come from consecutive
Rule 30 bits.

There are no passive pebbles. A local command starts the walker
at the X zero. It travels west one site every three ticks, with
a 22-tick pause at each meeting. The reader can sense whether
they coincide and can give a command only at coincidence. Both
are external observers. Their positions provide unbounded memory.

The same four sites −2 through 1 detect `0011` throughout. On the
ordinary input they first report at 858Y+26 for Y ≤ X, and stay
silent forever for Y > X. At any return of a growing run a
one-cell intervention represents an extra Y unit and changes the
next two source decisions. The very same detector first reports
16 ticks after that edit.

## Program

Start at CHECK_Y. DEC subtracts one on success. The subscript f
ranges over first and regular, giving 16 labels including STOP.

| PC | Instruction | Positive or unconditional successor | Zero successor |
|---|---|---|---|
| CHECK_Y | DEC Y | CHECK_X | STOP |
| CHECK_X | DEC X | CHECK_Y | FIRST_PUT |
| FIRST_PUT | INC X | COLLECT | |
| COLLECT | DEC Y | PUT | WEST first |
| PUT | INC X | COLLECT | |
| WEST f | DEC X | WY f | EAST |
| WY f | INC Y | WY2 f | |
| WY2 f | INC Y | WEST f | |
| EAST | DEC Y | HALF | WEST regular |
| HALF | DEC Y | EX | STOP |
| EX | INC X | EX2 | |
| EX2 | INC X | EAST | |
| STOP | HALT | | |

The finite controller has a startup delay of 25 ticks. After
that each instruction takes 1 to 831 ticks. Its inputs are the
current label, a local bit at an offset of at most 23 from the
reader and the coincidence flag. It never receives the date,
the input operands, the register values, or an absolute position.

## Disjoint physical input

Use [Race](../counter_race/README.md) on binary operands
3X and 3Y. All negative sites depend only on X, all nonnegative
sites only on Y. The infinite tails are fixed, period 143 to
the west and blank to the east. The extra factor of three
matches the relative speeds of the two readings of the Y front.

For each paired round i, CHECK_Y tests site 2 at 858i+25.
A positive Y debit leads to CHECK_X at site 4 at 858i+52.
Both see 1 for a positive register, 0 for zero. A successful
X debit starts the next round 831 ticks later. When Y empties
first or simultaneously, the stationary detector fires on the
next tick and the program stops with X−Y remaining in X.

When X empties first, write q = Y−X and T = 858X+52.
One unmatched Y unit is already debited. The reader starts
the walker and moves east. At T+1 it sees the X zero's write
at site 3 and credits the first unit to X. For i = 1,…,q it
reaches the following tests along one moving ray.

| PC | Tick | Site | Raw value |
|---|---|---|---|
| COLLECT | T+286i−23 | 286i | 0 for i < q, 1 for i = q |
| PUT | T+286i−22 | 286i+1 | 1 for i < q |

A final 23 ticks east bring the reader to 286q. At that instant
the source has exactly (q,0). The transfer duration has also
determined how far the blind walker has gone.

## Local meetings and doubling

The first westward leg spends 572 ticks on each X unit, including
both Y increments. At time T+858q the reader has reached −286q.
The walker has taken exactly 286q steps. Coincidence supplies
the western zero. The walker rests 22 ticks. The reader holds
13 ticks before EAST, then moves one site per tick eastward.

For m units just transferred from X, the Y register contains 2m.
Every 286 ticks EAST reads site 8 ahead of the reader. With
a pair left it sees a 1 and moves one site east. HALF sees a 0
at the next tick from the actual Rule 30 update of the local
three-cell word `101`. The two credits to X complete that pair.
At the origin EAST instead sees a 0. The reader holds nine
ticks, completing the 22 ticks of total hold time in the round.
The walker has accumulated 286m ticks of motion while the reader
returned. The next 572m ticks suffice for the westbound reader
to meet it at −572m, now paying 286 ticks per X unit.

For j starting at zero the j-th eastern return has

    m = (Y−X) 2^j
    t = 858X + 65 + 1144m + 22j
    (PC, X, Y) = (EAST, 2m, 0).

These formulas predict the observer's trajectory. The transition
rule uses neither m nor j.

## One altered unit on any return

At t the raw sites 8 through 10 are `000` and the reader is at
the origin. The unedited zero starts the next western transfer.
Change only site 8 to 1 at this instant. With the identical
observer state, the new row represents (EAST, 2m, 1). The first
debit succeeds. The update of `100` writes 1 to site 9, causing
HALF to take its zero edge. STOP is reached at t+2, and the
stationary detector reports for the first time at t+16.
Ordinary Rule 30 runs throughout both continuations.

For X = 1, Y = 4, the first three returns are at 4,355, 7,809
and 14,695. At the third return X = 24. Flipping the endpoint
bit gives the first report at 14,711.

**Limits.** The unedited growing orbit has only even transfers.
The one-site change is an externally injected unit. Its legal
source continuation is proved from that instant, with no claim
that a second split input produces this edit on its own. The
walker still supplies the western zero test. This is a fixed
program with an external observer, without a compiler for
arbitrary programs or a proof of universality.

## Verification

Import `Rule30.CompassGrowthCounterRaceMarchResult` and open
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March`.

| Theorems | Scope |
|---|---|
| `splitAt`, `trace`, `never` | Operand separation and the stationary detector at every tick |
| `debit`, `credit`, `pairs`, `paidAgain` | Moving residual and eastbound physical bits |
| `speed`, `local_only`, `met`, `Follows.timing` | Local gait, meetings and instruction times |
| `At.advance`, `realizes`, `outcome` | Ordinary source simulation and all input outcomes |
| `visits`, `collecting`, `westVisit`, `eastVisit`, `growing` | The uninterrupted observer at each instruction |
| `endpoint_eq`, `returned`, `redirect`, `arbitrarily_late` | Exact return dates and one-site causal alternatives |

```sh
lake build Rule30.CompassGrowthCounterRaceMarchResult
python -m unittest discover -s tests -p 'test_compass_growth_counter_race_march.py'
python -m research compass_growth_counter_race_march 3 1
python -m research compass_growth_counter_race_march 1 4 --index 2
python -m research compass_growth_counter_race_march 1 4 --index 2 --flip
```

The replay uses ordinary packed Rule 30 steps in coordinates
site−time. Dropping rays below the last required coordinate is
exact. The selected index defines the replay horizon and the
optional intervention. Every detector tick is read directly.
A separate pass checks each observed decision against the
two-counter program. The replay time grows quickly with the
index because every physical tick is executed.
