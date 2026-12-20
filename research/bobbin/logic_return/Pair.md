# Store and pop the sums of two independent bit streams

The five-appendant binary source writes a stack during a run, then
pops the computed values and branches on them. If the input streams
are `10` and `11`, the values on the stack are 2 then 1. The first pop
can launch any of three chosen continuations while keeping the rest
of the stack intact.

**The storage depth is unbounded.** A fixed 77-sweep instruction works
on the top of any nonempty stack. Reading k entries in succession
currently uses k compiled pop calls. The initial tape includes their
code. Regenerating a controller without preloading the future calls
remains open.

This concerns the five-appendant cyclic tag source. Neither source
universality nor a physical Rule 30 alarm for arbitrary computations
follows from this result.

## Write

Encode the equal-length input words x and y independently. Place an
independent initial count n between them.

```text
       x supplies                y supplies
       the left side             the right side and reader
            ↓                             ↓
 [ left program ]   [ 0 repeated n times ]   [ right program ]
```

Each register zero here represents one high bit at position zero
modulo five. Its literal binary packet is `10000`.

For each pair of bits a and b, start with register count N. The two
sides of the program drive one 40-sweep multiplication by five.
The left adds 3a and the right adds 3 + 3b. Only their effects on the
central register are combined.

```text
N' = 5N + 3 + 3a + 3b
```

Write from the last input pair to the first, so the first pair is
on top. The resulting population remembers the ternary sum of each
pair. It treats `01` and `10` alike.
[Pair.faithful](../../../Rule30/BobbinLogicReturnWeightedFaithful.lean)
proves that for a fixed depth two counts agree exactly when the entire
sum sequences and initial counts agree.

The reader adds five to the stored population and takes 19 sweeps
to convert every unit to a three-way arithmetic packet. Both input
encoders and the conversion run on one tape. The
[scaling proof](../../../Rule30/BobbinLogicReturnWeightedScale.lean)
and [write proof](../../../Rule30/BobbinLogicReturnWeightedPair.lean)
check the individual flanks, the deposits and every intermediate
population size.

## Pop

Before a pop, let N denote the previous population, before writing the
top pair. The current reader population is N' + 5. Its low digit
selects the branch directly on the running source.

| Pair | N' + 5 | Low digit | Quotient | Correction | Popped value |
| --- | --- | ---: | --- | ---: | ---: |
| `00` | 5N + 8 | 3 | N + 1 | +4 | 0 |
| `01` or `10` | 5N + 11 | 1 | N + 2 | +3 | 1 |
| `11` | 5N + 14 | 4 | N + 2 | +3 | 2 |

Every branch restores N + 5. This correction is essential because
the carries differ. The next pop sees precisely the previous stack.
Each branch independently supplies its next source word.
[Pair.pop and Pair.recovered](../../../Rule30/BobbinLogicReturnWeightedPop.lean)
check a single pop and any finite sequence of pops.

## Example

With x = `10`, y = `11` and an initial count of 4, write the 0+1 pair
first and the 1+1 pair second.

| Event | Population | How it changes |
| --- | ---: | --- |
| Initial | 4 | Both streams are still separate |
| Write sum 1 | 26 | 5 × 4 + 6 |
| Write sum 2 | 139 | 5 × 26 + 9 |
| Enter reader | 144 | 139 + 5 |
| Pop sum 2 | 31 | 28 + 3 |
| Pop sum 1 | 9 | 6 + 3 |

The binary replay checks the resulting reader state and remaining
population after 253 sweeps and 1,038,845,220,564,581,600 commands.
Its finite control updates a state s to (2s + popped value) modulo
three. That makes the order of the pops matter.

## Launch a binary program

The more general [launch proof](../../../Rule30/BobbinLogicReturnWeightedLaunch.lean)
allows any chosen state update on each of the three pop results.
For an initial count of the form 5r + 4, a final operation erases the
remaining count and dispatches the binary program selected by the
state. In 117k + 119 sweeps on k input pairs, the raw queue and
command phase agree exactly with the selected program after its
first sweep. They agree on every later command too.

A separate [comparison variant](../../../Rule30/BobbinLogicReturnWeightedFold.lean)
runs a chosen arithmetic update on each matching bit and preserves
the two mismatch regimes from [weighted comparison](Weighted.md).
This supports multipliers that are products of powers of 2, 3 and 5,
with an added nonnegative constant.

## Reproduce

```sh
lake build Rule30.BobbinLogicReturnWeightedLaunch Rule30.BobbinLogicReturnWeightedFaithful Rule30.BobbinLogicReturnWeightedFold
python -m unittest tests.python.bobbin.test_bobbin_logic_return_pair
python -m research.bobbin.logic_return.bobbin_logic_return_pair 10 11 --read 2
python -m research.bobbin.logic_return.bobbin_logic_return_pair 1 1 --launch
```

The first replay checks two complete reads. The second one writes a
single computed sum and joins program `101101` after 236 sweeps.
Full branching controllers grow rapidly. Omit `--read` and `--launch`
to check the stored stack alone for longer words.
