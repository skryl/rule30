# Multiple records on one pulse

`Rule30.ForwardLoomBooksHistory` extends [Record](FORWARD_LOOM_RECORD.md).
The namespaces are `Rule30.SparseTag.Books` for the source and
`Rule30.ForwardLoom.Books` for the script.

The input is a leading D or E, then any x of n U, D and E frames,
then a final E. Each frame still has fourteen slots. D and E at the
front share the same receiver and time. The installer uses the
weighted strobe formula from Record on x E. That formula accepts
interior E frames. No stage of the script tests the sign of a
record, its rank, or whether a previous record was balanced.

If the leading frame is E, the very first generated E marks.
For a leading D, split D x at every E, retaining empty records.
The source marks exactly when some record has nonzero signed rank.
All zero ranks keep the queue nonempty through every halving.
See `Books.exact`, `source` and `perpetual` in the source namespace.

## Positional weights without sign routing

Let m start at 2 and a start at 1. Emit one initial true test.
For each interior frame, use the following instructions in order.

1. If the frame is E, replace a by m.
2. Emit 4a identical tests, false for D and true for U or E.
3. Emit 2(m−a) complementary pairs, each false then true.
4. For D, emit a dash to turn the physical bit.
5. Double m.

Finally emit one dash per non-D frame. There are exactly n dashes
and 1 + 8(2^n−1) tests. The threshold is 4(2^n−1). These counts
exclude the common guard and polarity correction described in
Record. The number of tests is exponential. The correction, guard
length, pin position and stopping geometry are functions of n alone.

Here is why the single final comparison suffices. A signed accumulator
z starts at 0 and obeys the following updates.

| Frame | Next z |
| --- | --- |
| U | z − a |
| D | −a − z |
| E | z − m |

At an E, the incoming value satisfies −m < z < m. For the following
record y, its final value is m times the rank of y, plus or minus
that incoming z. Thus the combined value can vanish only when both
vanish. Repeating this argument proves that no cancellation between
unbalanced records can hide them all. This arithmetic is used in the
proof. The tests and turns implement the updates in Rule 30.

For any input prefix u of x, let h count matches through u including
the leading test. Let d be the current physical bit, starting at b,
the decoded value of the generated tap. Then

    h − 4(2^|u|−1) = b + 2 (if d then −z else z).

`ForwardLoom.Books.measure` and `SparseTag.Books.history` expose the
time of the first discrepancy and the adjacent bit on a moving ray
after every prefix. The all-time alarm remains the fixed word on
sites −64…0. The terminal equality test and both one-cell interventions
use the Balance hardware unchanged.

## Actual Queue and limitations

The raw command at index N+3, where N = 14(n+2), is the first marked
command for a leading E. The tap is read from the same ordinary
orbit as the stationary alarm. The D branch is sampled inside the
active generated command at index N+1 with no full parse at any
address. The sample time is supplied by the placement. The lower
inverse can use earlier boundary pairs. The use of a raw parser in
`observer` is for comparison only.

`detects` proves the equivalence for all times and `initialized`
gives the positive-duration simulation. `single` and `intervention`
describe the effect of flipping the sampled cell. When every
record is balanced in the D branch, `returnTime` and `exchangeTime`
give the exact report and the effect of flipping only the later
cell at absolute site 612. Unboundedly many nonempty closed
records can be balanced simultaneously.

`forward_loom_books.py` produces a run-length description and
predicts its score. The tests compare the scores, launch times and
mark criteria with independent tag runs. They do not expand the
full Rule 30 rows. Lean proves the orbit statements. The source
family is decidable and universality remains open.
