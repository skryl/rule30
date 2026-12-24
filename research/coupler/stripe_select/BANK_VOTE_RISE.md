# Two far answers select a still deeper write

The [alternating selector](BANK_VOTE_PIVOT.md) can reach
unboundedly many addresses. At a sequence of its **far** decisions,
the answer written at one address and the first CNOT result from
that answer jointly control the next address. Both results are
computed before the next selected scan begins.

The initial row is still the single 32-bit word `0xde2d3d3b`,
low bit at site zero, with zeros on both sides. Depth D means
physical site t − D at tick t. All times and positions below refer
to ordinary Rule 30 evolution. There are no interventions.

## One path through the generated memory

Consider the visits P = 131072 × 2^m for m = 0, 1, 2, ... .
Every one is a [marked scan](BANK_VOTE_DEPTH.md), with the
first failure of a moving pair determining the read time k and
depth D = 2k + 1. Write A for the answer at depth D and B for
the first [CNOT](BANK_VOTE_FLOW.md) result at D + 1.
The latter is the XOR of A with the neighboring bit at the
time of the write.

At the next visit 2P, the previous marker has cleared. One of
two things happens.

- The scan reads the same slot again. The answer A supplies the
  new read with a fixed polarity. This can happen only when
  the old marker was at D − 2 and the new one is at D − 1.
  It cannot happen twice in succession.
- The scan advances. Depths 1 through D − 1 are blank. Let X,
  Y and Z be the cells at D, D + 1 and D + 2 on this new launch.
  The two candidates X and Y decide where the next write goes.

The [path theorem](../../../Rule30/CouplerStripeSelectBankVoteRisePath.lean)
links all consecutive ranks. The slot never moves shallower.
Every two steps advance by at least one slot. Each slot is unique
at its launch. There is no upper bound on the advancing ranks.

## The physical decision

At every advancing rank, including arbitrarily deep ones, the
[decision](../../../Rule30/CouplerStripeSelectBankVoteRiseBranch.lean)
obeys this rule for two fixed bits p and q.

```text
enable = X OR Y = (A XOR p) OR (B XOR q)
```

On the next ordinary tick Rule 30 writes `Z XOR enable` at D + 2.

- When enabled, the scan selects D + 2. The completed scan answer
  there is exactly this first-tick value, NOT Z. It becomes the
  new CNOT source.
- Otherwise, the scan goes strictly farther. Z itself is now the
  next candidate marker. A high Z gives the marker at D + 2 and
  reads D + 4. A low Z sends the marker search past D + 2.

The signs describe how A and B travel through the intervening
field. The actual gate uses X and Y directly. For the same eastern
continuation the right-moving evolution preserves the difference
of either possible value at the first differing cell. Thus equality
of both outputs A and B is equivalent to equality of both X and Y.
Exactly one output pair maps to 00. Calling it (p,q) proves the
signed OR. The same argument proves a signed OR on the two
literal initial cells at −D and −D − 1.

## What the proof quantifies over

At any advancing rank, keep the initial cells strictly east of
−D fixed. An arbitrary finite change at or west of −D preserves
the current launch and the two-candidate decision at the next
launch. The [truth table](../../../Rule30/CouplerStripeSelectBankVoteRiseTruth.lean)
realizes **all eight** triples (A,B,Z) using only three literal
initial cells at −D, −D − 1 and −D − 2. These are separate initial
rows. In each enabled case changing just the third cell reverses
the next [timing choice](../../../Rule30/CouplerStripeSelectBankVoteRiseUse.lean)
after the write, with the address and both earlier answers unchanged.

The [recurrence theorem](../../../Rule30/CouplerStripeSelectBankVoteRiseResult.lean)
also gives infinitely many copies of this channel on each such row.
Shift both visits P and 2P by 32P times any nonnegative integer.
A, B, Z and the two input signs are unchanged at these copies.
The proof allows the deeper destination of a skipped write to vary.

To check the [time order](../../../Rule30/CouplerStripeSelectBankVoteRiseDeadline.lean),
a narrow strip along the western edge proves k + 11 ≤ P.
The corrected answer is ready in at most k + 4 ticks and the
first CNOT waits at most four ticks before transferring.
Consequently B is already written strictly before 2P.

## Finite independent checks

The unmodified seed gives these first four visits in the native replay.

| Tick | Marker depth | Payload depth | A | B |
|---|---|---|---|---|
| 131072 | 15 | 17 | 0 | 0 |
| 262144 | 18 | 19 | 0 | 0 |
| 524288 | 19 | 21 | 0 | 1 |
| 1048576 | 22 | 23 | 0 | 0 |

For the first transition all eight tests at depths 17 to 19 give
`enable = A OR NOT B`. With (A,B) = (0,1), the two tested third
bits instead lead to depths 21 and 23. With each other pair the
next depth is 19, and changing Z switches whether the second
transfer there is immediate or delayed.

## Limits

The physical selector now moves into the generated memory.
The doubling times identify a subsequence of existing scans.
The 29-cell word marks many other launches too. No local rule
has yet been proved to isolate exactly this whole sequence of
visits. The input signs may vary with rank. The three-cell test
at one rank gives no guarantee that the modified row continues
to reach unbounded depths. There is no program encoding or
simulation invariant for a universal source machine here.

[Native replay](coupler_stripe_select_bank_vote_rise.py) ·
[Two-bit transport](../../../Rule30/CouplerStripeSelectBankVoteRiseTransport.lean) ·
[One repeated slot](../../../Rule30/CouplerStripeSelectBankVoteRiseRepeat.lean)

```sh
lake build Rule30.CouplerStripeSelectBankVoteRiseResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_rise --levels 4
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_rise
```
