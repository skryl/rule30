# One bit steers opposite arithmetic instructions

Start the [single-head observer](../counter_race_solo/README.md)
on the [running digit-sum machine](../counter_race_sum/README.md)
with a successful comparison X = P. A single Rule 30 bit, read by
the moving head, can change an arbitrarily long DEC X transfer and
reverse its terminal correction from **INC Y to DEC Y**. The two
experiments start that instant with identical controller state and
head position. For a distant enough input one bit of the initial
row can also produce this effect, with no intervention in flight.

These are statements about the station's instruction trace. The
intervened row need not remain a valid input. A raw 0011 pulse can
occur before the changed transfer has finished. The ordinary halting
theorem applies to the two original valid encodings separately.

## A family with two independent unbounded parameters

For j, r ≥ 0 set

```text
K = 123 + 1859j
Y = 409 + 1859(j + r)
A = 286(P + 1) + 160
D = K − 12
T = A + 132 + 10D
```

Run the larger input Y to tick T. The head is at site 5 − D.
Compare the untouched trajectory with one in which that single
cell is flipped and Rule 30 continues normally. Both use the same
observer. The first drain ends at a cold residue of six in each.

| Observation | Original | One-bit change |
| --- | ---: | ---: |
| First Y zero | A + 11Y | A + 11K |
| Successful X debits | 31 + 143(j + r) | 9 + 143j |
| Transferred units modulo 13 | 5 | 9 |
| Selected correction | Add 6 | Borrow 7 |
| Next actual instruction | INC Y | DEC Y |

The changed run reaches DEC Y exactly 1629 + 22308j ticks after
the flip. The original takes an additional 6292 + 40898r ticks
to reach INC Y. The difference in the number of successful X
debits is 22 + 143r. Each parameter can grow independently.

The checked interval includes the first instruction of the selected
correction. The altered tape may no longer support the remaining
correction instructions or the next drain.

## Why two columns suffice

Let B(K) = A + 11K and b = 5 − B(K). The shorter and longer valid
input rows agree at every site strictly greater than b and differ
at b. Left permutivity carries that difference at unit speed.
Copy just the two initial cells b − 1 and b from the shorter row.
At every tick t the new row now agrees with the shorter one at all
sites ≥ b − 1 + t.

This cone contains all fixed taps through the shorter Y terminal
and all moving samples through the turn. Its two leading columns
set sites 4 and 5 at that terminal, selecting a real stop or
transfer. During the subsequent X transfer the head never reads
again. Its position alone supplies the X-zero test. Consequently
for **every** shorter cold amount 13 ≤ K < Y the two-cell
replacement matches the shorter run through the X-zero decision.
The comparison, every Y decrement and X credit, every X debit
and Y increment, and the terminal choice all have their ordinary
instruction marks. The lower continuation beyond those two cells
is still from the larger row.

For the family above and P < j, even b − 1 agrees before the edit.
The fixed exterior of the comparison seed covers the entire
backward cone needed to prove this. Flipping b at time zero then
suffices. The time-zero edit and the late flip need not produce
the same detector history.

## Why a single moving read suffices

At T the leading two sites are 5 − D and 4 − D. For K = 123 + 143n
the smaller row has the complement of the larger at the first site.
The adjacent site coincides because the two phase values satisfy

```text
charge(76) XOR charge(100) = bit(100).
```

The shorter trajectory on those columns therefore follows from
one flipped cell at the moving probe. The proof uses a pullback to
connect this edit to the same cone calculation and proves exact
equality of the station state at T. The executable replay edits
only the current cell. It has no pullback or remaining-amount
parameter in its transition function.

## Proof and replay

Import `Rule30.CompassGrowthCounterRaceShortenSeed`. The namespace
ends in `Division.Store.Sum.Solo.Shorten`. The main statements are
`initial`, `twoCells`, `oneCell`, `opposite`, `visits` and `initialBit`.

```sh
lake build Rule30.CompassGrowthCounterRaceShortenSeed
python3 -m research compass_growth_counter_race_shorten 0 0 0
python3 -m research compass_growth_counter_race_shorten 0 1 0
python3 -m unittest discover -s tests -p test_compass_growth_counter_race_shorten.py
```

For P = j = r = 0 the original Y = 409 reaches INC Y at tick 9609.
The moving edit at (1688, −106) reaches DEC Y at 3317, following
the Y = 123 trace. Flipping the initial site −1794 produces the
same marks. The two edited trajectories first hit 0011 at ticks
1798 and 1804 respectively. For P = 0, j = 1, r = 0 the original
and altered transfers have 174 and 152 successful X debits. The
moving flip occurs at (20278, −1965) and the initial alternative
changes just site −22243.

The replay compares every instruction mark and head position with
the valid shorter input. It runs the ordinary source table as an
independent check after recording the physical paths.
