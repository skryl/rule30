# A stationary oscillator for a full grid of tag inputs

Import `Rule30.ForwardLoomGridSimulation`. In
`Rule30.ForwardLoom.Grid` the same fixed site 2 and the same
eleven-tick rhythm work for all independent pairs 0 ≤ i,j ≤ n.
At a single input length, there are n+1 different first exhaustion
commands and n+1 different first missing beats. The other n(n+1)
trajectories preserve the rhythm forever.

## What the oscillator detects

Use the cyclic tag program (10, ε, ε, 01). Each command consumes one
symbol, appending the current rule only on 1, then advances cyclically.
Let U = 10, V = 01, B = 8^n, b = 8^i and c = 8^j. The input is
the following concatenation of length 248B.

| Raw segment | Contents | Operand |
| --- | --- | --- |
| Active prefix | (0001)^(4B+2b) | i |
| Padding | (0000)^(4B−3b) | i |
| First outer run | U^(16B−2b) | i |
| Middle | U^(2c) V^(16B−4c) U^(32B+4c) V^(16B+2c) U^(16B−4c) | j |
| End | U^(4b) V^(12B) | i |

The middle always has length 160B. Both operands can change the
verdict with the other held fixed. This admits the full square of
pairs, including both orders of inequality. A finite automaton
separating the two outcomes would have to assign n+1 different
state transformations to those n+1 middle words at every sufficiently
large size. See `nonregular`, `hard` and `hardAlarm`.

The first 8B−b four-cell blocks write exactly 4B+2b copies of V.
After those blocks there are six alternating runs beginning with U.
Their lengths, counted in tokens rather than tape bits, form the sum

    16B (1, 1, 2, 1, 1, 1)
     +2b (−1, 0, 0, 0, 2, 1)
     +2c (1, −2, 2, 1, −2, 0).

All six entries are nonnegative. In a full pass U copies on even
token positions and V on odd ones, with a phase bit carried over
between passes. Thus one pass divides each count by two with
deterministic rounding according to the lower bits of the counts
and the phase. `Runs.one` proves this directly for source states.
`Runs.descend` proves that higher binary places simply shift down
until they reach the rounding step.

Equal lower contributions cancel after three passes at their scale.
The two lower contributions together give a time correction of −4
against four commands per token. The large contribution has correction
−8. If the lower scales are different, either order stabilizes at a
positive recurrent row. These finite calculations extend by the
binary shift lemma to all n. See `together`, `drain`, `apart`,
`unequal`, `loaded`, `first` and `permanent`. Including the prefix,
the first empty command count on equality is

    I_i = 480B + 12b − 12.

## The physical construction

Let E_ij be the Queue launch rank of this whole word at address zero.
Let Z_i use the same formula for the word but with c = 4B in the middle,
extending its initial U run beyond any allowed choice. Let C be the
fourth power of the product of all E_kk for 0 ≤ k ≤ n. Define

    H_j = (C / E_jj) Z_j
    A_i = 2^(3I_i) − E_ii.

Each H_j is an integer congruent to 1 modulo 16. There is one
additional multiplier M per length, also 1 modulo 16. The actual
Queue period is 16 M H_j. The initial reference row age in units of
the original 16-tick clock is M H_j E_ij. The lower receiver opens
at ordinary tick T_i = 16 M H_i A_i.

The installer recovers n from length, i from the leading four-bit
blocks, and j from the first U run of the middle field. The outer
operand picks the command and the opening date. The middle operand
picks the dilation. The entire original word supplies its literal
launch. There is no comparison of i with j during this installation.
`code` allocates one width per length with fixed outer tails.
`parsed`, `parsed2`, `installed`, `period` and `timing` verify this
factorization. `original` uses an age-zero external reader configured
with the two operands. `faithful` proves the physical row itself
distinguishes all pairs of the same size.

At contact the reference date divided by M is

    D_ij = H_j E_ij + H_i A_i.

On equality this is H_i 2^(3I_i). The real empty launch reaches the
retained tap. On inequality the first differing bit of E_ij and Z_i
has index g_ij = 192B − 24b + 12c + 1. The exact binary order of
D_ij is the smaller of g_ij and g_jj. These orders are always one
modulo three. The negative contact is therefore never a legal
launch, even when a strobe coincides with it. In fact `crossing`
places it strictly inside a real Queue wait, after the original
input and at least one new write have been consumed. Both
neighboring launches are calibrated low.

The calibration uses all unequal pairs at the given size. With
J_i = 3I_i+2 the controllable bit of the dial is J_i minus the
binary order minus four. Its exact value is

| Condition | Control bit |
| --- | --- |
| j < i | 1248B + 60b − 12c − 39 |
| i < j | 1248B + 36b + 12c − 39 |

These bits are all different. `Dial.sound` and `clear` fit all
negative constraints with one M while preserving each calibrated
legal tap. See `cut`, `reference`, `physical`, `lower`, `upper`,
`chosen`, `address` and `wrong`.

## The observable and its limits

The gate sits at 159 + 104 T_i at tick T_i. Site 2 repeats
01111011111 starting at tick zero. On equality its first missing
high is at 314 + 209 T_i, followed one tick later by the first
0011 on sites −2 through 1. On every inequality the least period
of site 2 remains eleven forever. The observer needs only the
fixed local loss test. See `correct`, `beat`, `word`, `different`,
`periodic`, `raw`, `history`, `genuine` and `initialized`.

Flipping just the genuine empty cell removes every empty parse
at that contact and restores the rhythm for all time. Even
arbitrary changes farther east cannot restore the alarm while
the pin stays low and the western prefix is retained. See
`one`, `erased`, `veto` and `suppress`.

The alarm is physical. Its setup is still specialized. The
length-dependent dial is calibrated using the whole unequal
family, and the operand-specific factors use matched reference
words. The receiver uses a known candidate exhaustion count
for the first operand. Its lower inverse installation can depend
on the complete upper trajectory. The simulation proof still
uses an external moving reader to identify source launches.
Extending the alarm to an arbitrary cyclic tag program and
discovering the halt time without this calibration remain open.
