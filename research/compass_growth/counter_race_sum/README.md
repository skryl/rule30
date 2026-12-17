# A repeated choice between addition and subtraction

On each pass, the last X debit chooses **real INC Y or DEC Y
instructions**. The next drain consumes the corrected register. A
single finite two-counter table for each P works for arbitrary X and Y.
The same four stationary sites report halting on every trajectory.
After a successful comparison, arbitrarily many changes of arithmetic
direction can occur before either a first alarm or permanent silence.

The [original division table](../counter_race_division/README.md)
tested each input digit separately. This table tests the running sum
of the digits, least significant first, reduced modulo 13. The selected
residues remain {1, 3, 7, 8, 11, 12}. The tests agree on a single digit.
For Y = 67 the individual digits 2 and 5 are both cold, but their sum
7 is hot. In the other direction, Y = 41 has a hot high digit 3,
but the running residues 2 and 5 are both cold. For Y = 123 the
digits 6 and 9 give a sum that wraps to 2.

## What is installed

The nonnegative half depends only on X. The negative side depends on
P and Y. The encoder uses an initial comparison against P, followed by
the entire list of numeral prefixes on a grid with visit time

```text
A(n) = 286(P + 1) + 138 + 11n.
```

Start at n = 2 + Y and q = floor(Y / 13). Install a contact at n.
While q is positive, add 14q + 39 to n, install the next contact and
replace q with floor(q / 13). That is the entire list. Its construction
does not evaluate any digit predicate, accumulated residue, transfer
branch or halt label. In particular, an early report does not shorten
the input. There are no X refill probes.

## Why the next amount changes

At a Y drain, suppose the register value is y = 13q + s. The machine
decrements Y, incrementing X once per thirteen successes. The raw
Y-zero contact supplies the report bit. On a cold pass X now holds q.
Each successful DEC X is followed by an INC Y. The finite control
tracks the number of transferred units modulo 13. The
[current suffix](../counter_race_store/README.md) supplies the
actual X balance, its zero test and the earlier Y residue s.

When the transferred amount q is positive, let r = q mod 13. At X
zero the table takes one of two paths.

| Condition | Correction | Next Y |
| --- | --- | --- |
| s + r < 13 | s increments | q + s |
| s + r ≥ 13 | 13 − s decrements | q − (13 − s) |

Every correcting DEC Y tests its own current physical row. Its nonzero
exit is taken on the canonical run. A completed correction leaves
the high part floor(q / 13) unchanged, and replaces r with
(s + r) mod 13. The next Y-zero contact reads the new residue. If there
was no credit at all, the table starts the indefinitely growing,
silent suffix. A zero input Y can enter that suffix directly.

The time arithmetic ties the two paths to the same installation.
For a drain starting at index m, X debits start at
m + 13(q + 2), with stride 13. The last one is at m + 26q + 26.
The next Y drain starts 13 slots later on addition or 26 slots
later on subtraction. Adding the corrected Y count gives the same
next contact formula on either path, namely m + y + 14q + 39.
The residue is carried by the phase of that contact. The next
instruction always has positive physical delay.

As in the quotient receiver, the X test uses an unbounded finite
suffix. Inverting the current row from the last one recovers the
most recent Y-zero write and the previous credits at site 6. For
i successful debits and depth j the credit age is 296 + 286i + 143j.
The earlier-contact age now has thirteen candidates

```text
11(195i + 65 + 14v − s + 182j) − 1,    0 ≤ v < 13.
```

At the empty boundary one candidate aligns with the actual earlier
marker. At every positive depth all visible candidates are strictly
between contacts. The comparison mark seeds the first pass.

## Unbounded alternation

Use low digit 2 and then k copies of the pair 4, 9. The low residue
2 plus 4 gives 6, requiring two increments. The residue 6 plus 9
wraps to 2, requiring seven decrements. Each pair therefore restores
the same residue and repeats these opposite corrections. Appending
a leading 5 produces a first alarm. Omitting it gives permanent
silence. Every individual digit in both families is cold.

`Sum.unbounded` proves these outcomes for every k, together with
the actual transfer, debit and correction visits of each cycle.
`Sum.direction` checks an intervention five debits before a subtracting
return. Removing one still-unspent INC X at its actual tick or flipping
one current site makes the finite controller select six increments
at that observation. In the original run it transfers the unit,
then at the genuine zero selects seven decrements. The altered
receiver uses the same redundant credit check as the quotient receiver.

`Sum.borrowAlarm` is a separate diagnostic. Replacing at most eleven
initial cells, by the [bounded construction](../counter_race_interlock/README.md),
takes a chosen corrective DEC Y through its zero exit. The first
stationary report is exactly three ticks later. The two diagnostics
concern observations on altered rows. Neither is needed to run
the unedited table.

## Replay and proofs

```sh
lake build Rule30.CompassGrowthCounterRaceSumDigits
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_sum.py'
python3 -m research compass_growth_counter_race_sum 0 0 123
python3 -m research compass_growth_counter_race_sum 0 0 1575 --archive
python3 -m research compass_growth_counter_race_sum 0 0 12560 --archive
```

The default replay computes the exact cone through the reporting
interval. `--full` materializes the entire finite installation.
The default X reader inverts each current suffix. For larger examples
`--archive` retains the raw site-six stream as a cache of that history.
The tests compare the two modes and the full input. The reader is
given the physical row and P. A separate execution checks each emitted
instruction against the source table after decoding.

For P = X = 0 and Y = 1575, the replay reached the silent suffix at
38914 after 2106 instructions. Appending the 5 gives Y = 12560 and
the replay observed the first report at 300843 after 16756 instructions.
Lean proves the behavior for all sizes and covers the full infinite
tail on silent inputs.

The namespace ends in `Race.Cancel.Feedback.Cascade.Division.Store.Sum`.
Useful theorems include `finiteRead`, `chosen`, `correctRead`,
`simulation`, `launched`, `realizes`, `criterion`, `machineCriterion`,
`through`, `unbounded`, `direction` and `borrowAlarm`.

This construction still prepares the future Y contacts from numeral
prefixes and uses an unbounded suffix read. It establishes a repeated
two-counter arithmetic program. A general compiler with fresh
data-dependent control remains open.
