# One physical contact time across all labels

[Factor](../../../Rule30/QueueDialFactorResult.lean) synchronizes the
[Portal branch](../portal/README.md) for every compiled two-counter
program and input. Fix any even label width N. For every assignment
of those N independent letters, the actual generated head reaches
**the same physical site on the same ordinary tick T**. The entire
western half-line agrees across all assignments at that tick.

A stationary listener watches site zero for vertical `010` from tick
zero. Odd weight drains the program, with a first report at `209T + 43`.
Even weight restores the exact original two-counter continuation
on the same moving clock and the station stays silent forever.
Changing just the contact bit reverses the receiver's outcome in a
separate diagnostic. Ordinary execution requires no intervention.

The guarantee is one-sided. Every report implies exhaustion of the
augmented input. All halts of the resumed computation are missed.
The installer still reserves a known branch and encodes information
about the answer in its choice of stride.

## Multiplying the stride

Let k be the rank of the selected generated record. Its value depends
on the continuation and the label width. The initial X tape length L
and the flattened table length R also stay fixed. Write

```
d = 2^(k+1)               A = 1 + 2d(N+1)          B = A + d
U = 2^(L+8+k(R−1)) + N    C = 2dU(k+1) − 1
P = 2^(L+R)               T = P · (AB)^N · C
```

For each original zero choose A, and for each original one choose B.
Multiply the chosen factors to get r. The clock period is Pr. There
is no division by a predicted execution duration and no enumeration
of the input space. This product still carries the parity. In
particular `r−1` modulo `2d` is zero on even inputs and d on odd
inputs.

For verification, let s be the product obtained from the complemented
labels. Then `rs = (AB)^N`, so the trial occurs after exactly sC scaled
periods. [Product](../../../Rule30/QueueDialFactorProduct.lean) proves
`A^N ≤ s ≤ B^N ≤ 2A^N`. [Phase](../../../Rule30/QueueDialFactorPhase.lean) proves
that the absolute strobe `1 + sC` is a multiple of d, with quotient
odd exactly when the label weight is odd.

## Where the input and decision live

The [literal field](../../../Rule30/QueueDialFactorField.lean) holds the entire
table followed by the X tape. The [plate](../../../Rule30/QueueDialFactorPlate.lean)
protects the actual head ray and every site to its east.
[Origin](../../../Rule30/QueueDialFactorOrigin.lean) allows construction with
only r−1 reference strobes for the target, less than one scaled clock
period. Preparing the western field still requires inversion across
the full flight time.

The [moving reader](../../../Rule30/QueueDialFactorClock.lean) starts at the
initial tape age E after E−1 scaled periods. Use Portal's rank-only
wait with coefficient `A^N U`. At the fixed trial tick T the record
is [strictly inside its live command](../../../Rule30/QueueDialFactorBounds.lean)
and [exactly on a whole-period echo](../../../Rule30/QueueDialFactorEcho.lean).
The receiver takes that raw bit at site `19 + 104T`.
[Report](../../../Rule30/QueueDialFactorReport.lean) also proves that equal
initial rows at fixed rail length have equal literal contents.

[Common](../../../Rule30/QueueDialFactorCompiled.lean) gives the common
appointment on arbitrary compiled continuations.
[RouteAfter](../../../Rule30/QueueDialFactorResult.lean) authenticates every
future live command on the silent branch. This verification uses
the moving band. The listener needs only site zero.

## Checks

```sh
lake build Rule30.QueueDialFactorResult
python3 -m research queue_dial_factor
python3 -m unittest discover -s tests -p test_queue_dial_factor.py
```

For the toy continuation, all four two-label trials have rank
55,128 and the same T, an integer with 5,100,465 binary digits.
Python checks full integer timing and explicit source commands.
The AVX receiver replay uses a reduced flight length. Lean proves
the full installation.
