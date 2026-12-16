# A finite search criterion for the two-counter return

The [held receiver](PENTA_TOLL_SWIFT_HOLD.md) uses one fixed periodic
western installation. Fix a CM2 table, start state and periodic right
background, and choose a nonnegative integer B. A candidate lists at
most B offsets at which to reverse the background bits, counting from
site 8. The phases of the unchanged background stay fixed. Repeated
offsets in the list name the same change.

[Sparse.Held.criterion](Rule30/PentaTollSwiftBootSparseHeld.lean)
proves that the following two statements are equivalent.

1. For **each** horizon n, some list of at most B offsets below
   417222n + 221 passes the first n physical group tests.
2. **One fixed finite list** of at most B offsets works at every
   group on one unassisted Rule 30 orbit.

The lists in the first statement may differ completely. Neither
a bound on their positions independent of n nor consistency between
experiments is assumed. The budget B is uniform in the horizon and
may depend on the input. Proving existence of such a budget and
witnesses for all horizons remains open.

## The finite tests

The [predicate](Rule30/PentaTollSwiftBootSparseHeld.lean) checks
groups g below n. A group with no open slot contributes no constraint.
For each other group the pickup at site 220 must equal the Boolean
OR of the prescribed seed and the corresponding earlier western
pulse. Group zero uses the receiver's fixed low convention. The
pulse is low before the fixed delay, then uses the measured
`voice` of this very orbit. These are precisely the terms of
[Hold.Returns](Rule30/PentaTollSwiftHoldStation.lean).

The radius covers both the pickup and the earlier pulse by their
light cones. An offset past that bound can be removed with no
effect on the test. [Sparse.patch](Rule30/PentaTollSwiftBootSparseCone.lean)
pads the finite word to a multiple of the background period and
proves the pointwise bit formula. The stationary and arbitrarily
late detection theorems apply to the resulting single word.

## Why moving edits can be frozen

[The general proof](Rule30/PentaTollSwiftBootSparse.lean) starts
with the fixed background. If it already passes all horizons, use
it. Otherwise, a failing test fixes a finite interval in which
every sufficiently good correction must put a change. There are
only finitely many choices for that position. One choice permits
arbitrarily long passing tests. Freeze that position and repeat with
one fewer available change. After B steps there is no remaining
choice. This argument uses classical existence of an arbitrarily
successful branch. It gives no algorithm to select one.

[The same criterion](Rule30/PentaTollSwiftBootSparseGrow.lean)
applies to the [growing unary queue](PENTA_TOLL_SWIFT_GROW.md).
Here offsets begin at site 221, the right exterior is blank, and
the finite search radius for n generations is 69537 times their total
number of turns. Thus a uniform bound on the number of extra highs
in experiments of arbitrary length would give one all-time growing
queue. A sequence of longer tests paid for with ever more corrections
does not meet this condition.

## Using a known least budget

A stronger conclusion is available **if the least feasible budget
is known**. Reject every smaller budget at some common finite
horizon k. Then any candidate passing horizon k has all its positions
below the radius at k. Otherwise deleting the outlying positions
would give a smaller candidate passing k. [Sparse.Scope.lock](Rule30/PentaTollSwiftBootSparsePool.lean)
formalizes this argument. There are only finitely many survivors
and every bad one eventually fails a finite test.

[Held.ask](Rule30/PentaTollSwiftBootSparseOracle.lean) implements
one stage of the following conditional procedure with an oracle
that decides eventual firing of the fixed plate for finite inputs
on this installation.

1. At horizon n enumerate the bounded candidate lists. Continue to
   the next horizon if any smaller budget still passes.
2. Ask the oracle for each surviving list of the given budget.
3. Return their answer if unanimous. Otherwise increase the horizon.

`Held.sound` proves that every answer returned is correct for CM2
termination. `Held.total` proves that every sufficiently late stage
returns an answer. This removes the need for a selector of a single
all-time patch in this conditional procedure. It still needs the
least feasible budget. A computable way to supply it for every input
would yield a reduction using finitely many detector queries on each
run. The proofs do not show how to compute that budget, establish a
practical running time, or prove an unconditional undecidability result.

## How many independent bits can a budget carry?

An arbitrary word is a stronger requirement than one particular
counter trace. For a fixed western installation and eastern
background, **some word of length 23B+1 is missing** from turns
1 through 23B+1 at site 220 on the open receiver if only B eastern
sites may be changed. Each word may choose fresh positions arbitrarily
far to the east. The initial site 220 is held fixed.

The [physical bounds](Rule30/PentaTollSwiftBootSparseSites.lean)
apply to any selected set of taps within their corresponding cones.

| Fixed observations | Word length at which at least one pattern is impossible |
| --- | --- |
| Solo, one site-220 pickup per turn after turn zero | 23B+1 |
| Hold, one site-220 pickup per group after group zero | 26B+1 |
| Hold, one designated group in each period of 9^36 slots | 141B+1 |

The last case permits a different predetermined position in each
period. The observation schedule is fixed independently
of the word. In particular the last row covers a repeatedly
enabled address. The consecutive-group bound treats every physical
sample as freely specifiable, including those which the receiver
would normally ignore.

The [counting proof](Rule30/PentaTollSwiftBootSparseCapacity.lean)
uses a short [binary code](Rule30/PentaTollSwiftBootSparseCode.lean).
Clip the edits to the finite cone. Split that interval into C chunks
of 2^L positions. Within each chunk write a one and L address bits
for each edit, and close the chunk with a zero. This uses at most
(L+1)B + C bits. In the first case, 2B chunks of 2^20 cells cover
69537(23B+1) cells for B positive, so the code needs at most 23B
bits. A list of all such codes cannot cover every word with 23B+1
bits. The empty budget has only one possible row.

These limits do not rule out a fixed budget for an individual
machine or a family whose required trace is highly constrained.
In particular they leave the [unary loops](PENTA_TOLL_SWIFT_GROW.md)
open at unbounded lengths.
