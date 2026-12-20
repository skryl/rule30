# Testing unbounded counter transitions on finitely many whole queues

Each label may choose a write cursor and five words L, U, M, V, R.
The input at counters (x,y) consists of the high residues

```text
L   U^H(x)   M   V^H(y)   R
```

Here H(n) = (5^n − 1)/4. Register units, control words and durations
can change between labels. Each branch has a fixed positive number h
of sweeps. Testing a transition compares the full output queue and
cursor with the target. No matching of internal cuts is required.

## Three probes when the empty register paths are neutral

Run the real input at (0,0). At each register boundary, record the
write position arriving on every sweep. Check whether a single copy of
that register's unit would preserve this whole phase history. If both
do, it suffices to compare the three inputs (0,0), (1,0) and (0,1).
This includes all finite register sizes. Inserting any number of
units then repeats a fixed descendant block without changing the
other phases.

Even when the target puts the inserted block at a different position,
comparing zero and one insertion is enough. Cancelling the common
prefix and suffix reduces the displacement to an identity of the form
`U K = K V`. By induction `U^m K = K V^m`. The same cancellation
allows insertion at the second register too, because the two
insertions stay in order.

[Displaced boundaries](../../../Rule30/BobbinLogicReturnSampleCorners.lean) ·
[Three-probe theorem](../../../Rule30/BobbinLogicReturnSampleQuick.lean)

## A finite fallback for every frame

Set d = ceil(2h/3). By the [phase exponent bound](../../../Rule30/BobbinLogicAffinePower.lean),
5^d copies of any word preserve every h-sweep entering history.
All counter values at least d have the form

```text
H(d+n) = H(d) + 5^d H(n).
```

After fixing the first H(d) copies, the rest therefore consist of
groups that preserve the phases. Compare zero and one group, at
values d and d+1. For smaller counters use direct tests. Applying
this argument successively to each register proves that the square
0 through d+1 suffices. At 50 sweeps this is 36 × 36 inputs per
branch. The largest literal inputs can be enormous.

[Single-register proof](../../../Rule30/BobbinLogicReturnSample.lean) ·
[Two-register grid](../../../Rule30/BobbinLogicReturnSampleGrid.lean)

## Which equations to test

For an increment, use the frame for n+1 on the output side. For a
positive test, use it on the input side. Replacing U by five copies and
appending one U just before the next control word handles either case.
A zero test omits that register in both frames. The halt label targets
an empty queue at cursor zero. Each live label has a nonempty control
part.

[Sample.ok](../../../Rule30/BobbinLogicReturnSampleProgram.lean) tests
each instruction. [Sample.cm2](../../../Rule30/BobbinLogicReturnSampleResult.lean)
proves that passing the finite table audit would give source exhaustion
exactly on terminating inputs for that program, with no instruction
budget. [The latch](Latch.md) gives concrete cyclic test instructions
that pass the local check. A passing controller for a universal program
is still missing.

```sh
lake build Rule30.BobbinLogicReturnSampleResult
```
