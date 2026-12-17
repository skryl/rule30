# Reading the pending queue from a single Rule 30 row

For [the shift program](../counter_race_pair_tag_shift/README.md)
the entire tape can be read from the current row at **every command
of a terminating run**, including the generated pairs and the first
empty tape. The same reader works on the continuing run through the
first two shifted commands. One tick later a separate measurement
locates the pending extra zero at site 11 and counts all the other
pairs from sites 12 and higher.

Each reading takes a finite, variable width of **one** raw row.
The reader has no date, input size, marker location, previous queue
or evolved comparison orbit. The [stationary nine sites](../counter_race_pair_tag_shift/README.md)
still suffice for the clock, head and alarm. The wider scans are
passive checks of the queue contents.

## Opening a command

Take the ordinary cyclic tag table **(10, 10, ε, 10)**.
Let B(n) = 13(n+1)−2, b = B(n). Start with 2b copies of 10.
An optional extra zero follows 2c pairs, for c = B(k) with
0 ≤ k ≤ n. Use the same board and 97 preparatory updates as in
the shift construction. Command i opens at tick 11⌊i/2⌋+(i mod 2).
The reader determines the command opening directly.

| Sites 3 through 7 | Opening | Phase s | Offset d | Expected head |
|---|---|---:|---:|---:|
| 11001 or 01111 | First | 9 | 3 | 1 |
| 00111 or 01000 | Second | 10 | 8 | 0 |

Let R(s,j) be bit (12+39s+j) mod 143 of
`0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7`, counting from the
low bit, starting at zero.

1. Find the first site x ≥ 11 where the row disagrees with R(s,x).
   Set a = ⌊(x−d)/11⌋.
2. Read the complement of site 8. If this differs from the expected
   head, return **0(10)ᵃ** at a first opening or **(10)ᵃ** at a
   second opening.
3. Otherwise search sites −u, in order for 0 ≤ u < 22(a+1), for
   the first disagreement with R(s,−u). If there is none, set
   w = (10)ᵃ. If one occurs, put m = ⌊(9+u)/11⌋ and set
   w = (10)ᵐ 0 (10)ᵃ⁻ᵐ.
4. Return w at a first opening or 0w at a second opening.

On the unmarked input this works through command 8b inclusive.
The pair count is 2b−⌊(i+1)/4⌋. At the empty tape x = 11 and
a = 0. On a marked input the result holds through command 4c+1.
While the marker is pending before command 4c, the western
disagreement sits at site 9−22c plus the current tick. During
commands 4c and 4c+1 the inverted head in step 2 takes over.

The eastern packet has a five-cell window at whose left edge
the undisturbed periodic prefix ends or is about to end. The
proof checks all 26 phases of the moving window against the
periodic background. Each allowed window contains a discrepancy.
Rounding the position removes the uncertainty within these five
cells. A separate calculation handles the final empty command.
A bounded scan that ends too soon reports no result. Every longer
successful scan agrees.

## One tick after the second read

At tick **22j+2** on an unmarked input, 0 ≤ j < 2b, search
east from **12** for the first discrepancy x with R(0,x).
Now a = ⌊(x−8)/11⌋ = 2b−j. Return (10)ᵃ when site 11 is low,
or 0(10)ᵃ when it is high.

At j = c the same scan reads both ordinary computations after
command 4c+1. The two whole rows agree everywhere except at 11.
The count uses no bit that changes. On either row, changing just
site 11 both changes the decoded tape to its counterpart and
selects its [entire subsequent evolution](../counter_race_pair_tag_shift/README.md).
For k = n the extra zero at this instant is the second item of
the pair generated on tick zero. This measurement is available
nine ticks before the next command.

For n = k = 0 there are 22 original pairs. On the marked input
the first western discrepancy moves from −233 at tick 0 to −2
and −1 at ticks 231 and 232. Tick 242 reads the marker and tick
243 reads the first generated one. At 244 both rows give x = 130,
so both contain eleven pending pairs. Only the marked row has
the additional leading zero. On the unmarked run the last three
commands give 10, 0 and the empty string at ticks 473, 474 and 484.

## Scope and checks

This is a compressed run of identical pairs with at most one
distinguished extra zero. No independently variable item payload
is proved. The command reader has no guarantee beyond the first
two shifted commands. The second reader is proved on a marked
run **only at j = c**. The continuing run's later heads, clock
and permanent alarm silence are covered by the shift result.
The replay uses dates to select the proved measurement domain
and compares against the ordinary FIFO after recording samples.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftScanIssue
python3 -m research compass_growth_counter_race_pair_tag_shift_scan 0
python3 -m research compass_growth_counter_race_pair_tag_shift_scan 0 --marker 0
python3 -m research compass_growth_counter_race_pair_tag_shift_scan 2 --marker 0
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_scan.py'
```

The [proof entry point](../../../Rule30/CompassGrowthCounterRacePairTagShiftScanIssue.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Shift.Scan`.

| Theorems | Result |
|---|---|
| `stays`, `unique` | Finite scan stability and uniqueness |
| `edge_difference`, `east_view`, `present` | Pair count and marker position |
| `plain`, `before_shift` | Ordinary FIFO shape |
| `unshifted`, `live_approach`, `entire` | Current row gives the full source tape |
| `count_pairs`, `unchanged`, `output`, `switched` | Separate measurements of the common count and the extra zero |
