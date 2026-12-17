# What the moving sensor can tell about Bell

A single change to a [Bell](../../compass_bell/overview/README.md) program makes the
difference between consuming a freshly written one at the marked
phase and never marking. On the [prescribed walk](../../forward/slice/README.md),
the sets of movies at every depth can be identical in the two runs.

Take four instructions, mark phase 1 and begin with 4n zeros followed
by a one. Program A appends a one on the first instruction and
nothing elsewhere. Program B appends nothing anywhere. The zeros
advance through n full cycles. Program A consumes the original one
at phase 0, then consumes the new one at phase 1. Program B empties
at phase 0. Both installations contain the program as well as the tape.

Fix a site offset, a positive clock modulus and any finite number
of movie rows. At every tick the sensor records consecutive rows
starting from its current site, keeping the same spatial coordinates
throughout that movie. It may inspect the **whole right half-line**
of each row. At each depth it retains the set of movies paired with
the clock reading. For all sufficiently large n the two programs
give equal sets at **every** depth. This even holds for the wider
class of walks in [the period bound](../stride/README.md).

[The proof](../../../Rule30/TransitBellWrite.lean) uses a uniform result.
Once enough zeros lead the input, the sets are independent of the
continuation, the payload and every appendant, provided the marked
phases follow the same schedule. See
[hidden](../../../Rule30/TransitBellViews.lean). Even with the table fixed,
no local test of that kind can report the marked event exactly on
all inputs. The order of readings and elapsed time within a depth
remain available to other observers.

## What six or seven rows reveal

Take the standard site t − k, with k the integer base-two logarithm
of floor(t/2), taken as zero when the argument is zero. The following
classification is exact. It works without a clock. It also works if
each movie carries the time modulo any divisor of the indicated
clock period.

| Rows | Clock period | Information in the sets over all depths | A sufficient rectangle at one depth |
| ---: | ---: | --- | --- |
| 6 | 832 | First gate label | 16 columns at depth 4 |
| 7 | 3,328 | First gate label and a second value | 22 columns at depth 10 |

The first gate label reports emptiness, or else the first bit and
whether phase 0 is marked. On a tape of two or more symbols, the
second value counts how many of two statements are false.

- Phase 1 is marked, with phase numbers taken modulo the table size.
- The second input bit is one.

With just one symbol the value is zero. On an empty tape it is the
payload modulo four. Each line of the table means that two runs have
the same sets at all depths **if and only if** the listed information
agrees. Even the single rectangle size at the stated depth suffices,
retaining the set of occurrences without their order.

For instance, program A on tapes `0` and `01` gives the same
seven-row sets for all time. The second tape reaches the mark and
the first never does. The six-row sets on `0` and `00` also agree,
but seven rows distinguish them. See
[the gate classification and examples](../../../Rule30/TransitBellHead.lean).

## Why the thresholds are exact

Let s denote the strobe index. The initial row has age 32s + 1
on the master trajectory. For unrestricted strobe indices the
six-row sets distinguish exactly s modulo 26. With seven rows
the modulus rises to 104.

The two directions use complementary facts.

- [Recovery](../../../Rule30/TransitBellTrace.lean) uses the Rule 30 update
  in reverse at its left input. Each additional movie row recovers
  one more cell to the left on the first row. At depth 4, six rows
  expose the suffix starting at ray −9. At depth 10, seven expose
  ray −16. Their exact periods are 832 and 3,328 ticks respectively.
  The visits last just 32 and 2,048 ticks. An interval shorter than
  a full cycle has no nontrivial rotational symmetry. Its set of
  phases fixes its starting phase.
- [The converse](../../../Rule30/TransitBellClass.lean) uses the same
  respective periods down through rays −14 and −17. This covers
  the early depths. By the next depth, each visit lasts at least
  a whole period. Each extra depth doubles the visit length and
  at most doubles the period. Changing the initial age by whole
  periods therefore preserves the sets forever.

[Exact periods](../../../Rule30/TransitBellClock.lean) follow from a short
return calculation on the two-cell reference pulse and the
independent upper clock. [Finite rectangles](../../../Rule30/TransitBellCrop.lean)
suffice because five pilot cells and one parity cell determine the
entire right tail.

## Verification

The Lean theorems in `Rule30.Transit.Stride.Chime` include
`hidden`, `noLocal`, `sameTape`, `sixKeys`, `sevenKeys`,
`sixCrop`, `sevenCrop`, `twin` and `change`.

```sh
lake build Rule30.TransitBellWrite
make orbit_fast
python3 -m research transit_bell --backend avx512
python3 -m unittest discover -s tests -p 'test_transit_bell.py'
```

The independent replay takes ordinary spacetime samples from a
single master trajectory for all 104 representative strobes. It
checks both rectangle sizes, finding 26 and 104 distinct sets.
Additional finite Bell examples use the proved phase reduction,
giving five and sixteen classes respectively. The infinite claims
come from Lean.
