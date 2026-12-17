# One stationary oscillator with fixed pair wiring

Import `Rule30.ForwardLoomFoldSimulation`. In
`Rule30.ForwardLoom.Fold`, a single receiver at each size handles
an unbounded comparison table. The installer decodes neither
operand. Its two word inputs are the unmodified tape and a copy
with the same two-bit operation on each of the first four fifths
of its disjoint pairs.

## Raw tapes and the promise

Use the cyclic tag program (10, ε, ε, 01), with U = 10 and V = 01.
Take n ≥ 1, 1 ≤ b ≤ n and 0 ≤ c ≤ n. The raw length is 60n.

| Part | Contents |
| --- | --- |
| Prefix | 4n−b blocks, including exactly 2n−b copies of 0011. The other 2n blocks may each be 0000 or 0010. All orders are allowed. |
| Middle | U^(16n+2c) V^(6n−2c) |
| End | V^(2b) |

The prefix consumes its four-symbol blocks at phase zero and writes
one V for every 0011. At the end of the prefix the actual tape is
U^(16n+2c) V^(8n+b−2c). The number of prior writes, their placement
and the separate middle word all vary at one length.

* When b ≤ c and c is a power-of-two divisor of n, first exhaustion
  is at command I = 112n − 4 popcount(n) − 4.
* When 3c < b, the queue continues forever.

These regions include the entire square b = 4^i, c = 4^j for
0 ≤ i,j ≤ k and n = 4^k. The stationary alarm computes b ≤ c
throughout the full rectangle of displayed words. Its equivalence
to actual tag exhaustion is proved only on the two regions above.
For example, n = 4, b = 2 and c = 1 lies outside them and drains
at a different command count.

`shrink` treats any number b of V tokens between one and c.
After log₂(c) passes only a phase or one remaining token survives
from this contribution. Its time correction cancels with the
correction of the next three passes. `advance` then leaves the
ordinary Spark boundary with n/c V tokens. `drained`, `first`,
`permanent` and `classification` give the source result. A
finite-state separator would need at least k+1 distinct state
transformations of the fixed-length middle word at size 4^k.
See `table`, `nonregular`, `hard` and `hardPhysical`.

## What is installed

For a raw tape w of length 60n, form v by replacing each pair
(a,b) in the first 48n bits with (a OR b, a AND b). Leave the
last 12n bits alone. This changes 01 to 10 and leaves every other
pair intact. It uses no block count, write count or operand test.

Let E and D be the ordinary initial Queue launch ranks for w and
v respectively. The upper reference has the empty-tap calibration
through command I, the same at each fixed n. Set

    C = 2^(3I+4)
    Q = 2^(3I)
    P = 16M
    T = P Q
    F = P D.

The external installer advances the upper generator by C−D and E
strobes, mounts the common Flare aperture for T, then takes its
ordinary moving frame after F ticks. M is a common multiple of 143
congruent to 1 modulo 16, calibrated below. `code` fixes the same
physical tails, data width and site 9 origin for all these words.
`reverse` gives one age-zero external parser for the original tape,
and `faithful` proves injectivity on **every** raw word of length
60n. The translated board retains the correct program and each
true empty cell through I, even on raw inputs outside the promise.
See `aligned`, `literal`, `raw`, `history` and `light`.

In this family the pair operation changes exactly 2 max(b−c,0)
consecutive V tokens ending at the fixed cut. Therefore the phase
difference E−D depends only on d = max(b−c,0). For d > 0 its first
nonzero binary place is 3(48n−4d)+1. The size-specific dial fits
the n possible positive excesses, using only these canonical
displacements. No matched word, operand-specific period, or
operand-specific choice of aperture enters the construction.
See `split`, `preserved`, `phase`, `clearAll` and `chosen`.

## Physical test

The following geometry comes from `geometry`, `date` and `word`.

| Observable | Value |
| --- | --- |
| Contact tick | T − F |
| Contact site | 159 + 104T − F |
| First missing beat on b ≤ c | 314 + 209T − 3F |
| First spatial 0011 | 315 + 209T − 3F |

All accepted tapes at the same size are ordinary moving frames
of one common board. Their contact ticks, sites and loss dates
are pairwise distinct by `linked`, `preserved` and `separate`.
On the positive promise the physical control cell is the true first
empty launch by `genuine`. Flipping it alone removes every empty
parse at that instant and restores the entire stationary rhythm
by `single`, `erased` and `veto`. Every negative aperture has
a genuine unaligned singleton parse. On the negative promise this
is strictly inside a real wait after the original tape and all
prefix-generated V tokens have been consumed. See `ghost`,
`unaligned`, `crossing`, `periodic`, `correct` and `initialized`.

This remains a specialized installation. On the displayed tapes
the comparison can also be recovered from whether the pair
operation changed the tape. The two rank advances encode that
discrepancy in a phase. The length supplies a candidate command
count and a dial fitted to reject the possible displacements.
The lower inverse strip may depend on the upper trajectory.
The stationary loss test at site 2 is physical, whereas parsing
the evolving Queue and identifying its commands still use an
external reader.
