# A fixed first report from two repetition trees

Start with [two compact binary words](SUCCINCT_GATE.md) and blank
exteriors. Watch the sixteen sites −10985 through −10970, starting
at tick zero. Use whichever of these words appears first.

| First word | Decision | Site −10984 one tick later |
|---|---|---|
| `0010100011111001` | Accept | 1 |
| `1010100011111001` | Reject | 0 |

This first-report problem on the template below is **PSPACE-complete
under polynomial-time many-one reductions**. The two raw words
include every cell of the starting patch, including the full receiver.
There is no supplied clock or query address. A later match of either
word remains possible. Looking for an accepting word *at any time*
would be a different question.

## The template

Use the [timed record](SUCCINCT_GATE.md#the-timed-template) with one
change of orientation. Here the two words run from **east to west**.
Take the 36-cell headers and R records, omitting the final zero field.
This ends the enable word. The data word continues with the receiver.
The formulas below give its entire length and position.

~~~text
N       = 10R
pad     = 13(1+565N) mod 20
epochs  = (1+565N+3pad)/20
wall    = 36+9586N+756+56pad
anchor  = wall+25282
size    = wall+100345+168(4epochs+9)
~~~

The first cell of each word is at anchor. The enable word has
36+9586N cells, so it determines N by its length. Both words are
combined by OR with zero extension. The data word has size+1 cells.
The last one is a single high at anchor−size.

To print the receiver use the [first-report supply](RACE.md).
After the records, the next 756+56pad+18844+4 cells are one of
twenty fixed alternatives determined by pad. Then repeat the
fourteen bits of the stock at phase two starting at offset four,
for 5821+12(4epochs+9) copies. Append the first three bits of that
period and the final high. The [closer proof](../../../Rule30/SuccinctComplexCloser.lean)
checks the phase, total length and each position. Only the
repetition count needs a growing binary number.

## The lower and upper bounds

[The two-sheet compiler](../../../Rule30/SuccinctComplexReport.lean)
uses the same nested NOR table and periodic enable word as the
[timed reduction](SUCCINCT_GATE.md#quantified-formulas-and-size).
For its parameters e and D, the combined bit length of the two raw
word codes is at most 287,580D + 62,400 + 2e. In particular the
balanced quantified CNF reduction has polynomial printing cost.
The expanded row and physical elapsed time can still be exponential.

[The installation theorem](../../../Rule30/SuccinctComplexStation.lean)
identifies the exact unmodified orbit with the existing Bell board.
Suppose b is 1 if the five-state product before any final zero
command ends at label 2, and 0 otherwise. The first report occurs
at 65,422+672epochs+168b and starts with b. This is a theorem
about the run. Neither the loader nor the detector needs b.
[The quantified formula theorem](../../../Rule30/SuccinctComplexFirst.lean)
shows b is precisely the complement of the truth of the formula.
The next cell update supplies the truth value.

For membership, reject malformed codes and check the widths, header,
data and enable records, fixed closing segments and last bit while
streaming the two trees. Maintain the five-state product of the
records. Two stacks of binary repetition counters and the fixed
record buffers use polynomial space. Accept a valid template iff
its product sends the initial label 2 to a different label. The
upper bound uses the template. The reduction still gives a lower
bound for the unrestricted overlay first-report problem.

## Reproduction

~~~sh
LEAN_NUM_THREADS=1 lake build Rule30.SuccinctComplexFirst
make orbit_fast
python -m unittest tests.python.general.test_complexity_succinct_complex_first
python -m research.general.complexity.succinct_complex_first --backend avx512 --long
python -m research.general.complexity.succinct_complex_first --backend avx2 --long
~~~

[Both native replays](succinct_complex_first.py) gave the same first
reports and following bits. The [tests](../../../tests/python/general/test_complexity_succinct_complex_first.py)
also compare the whole initial rows to the independent receiver layout.

| Record data | Enables | First tick | Following bit |
|---|---|---:|---:|
| 1 | 0 | 255766 | 0 |
| 1 | 1 | 255598 | 1 |
| 0010 | 1111 | 826294 | 0 |
| 0000 | 1111 | 826126 | 1 |

The last two rows change just the data of one enabled record. The
large quantified example only computes code sizes and queries
individual cells. The full reduction is proved in Lean.
