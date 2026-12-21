# One moving output for arbitrarily many independent inputs

Choose any finite or infinite binary sequence. Place each bit at its
own initial site, with zeros in between. A single moving ray, ordinary
site t at tick t, now gives the XOR of every input seen so far. A
second independently loaded cell per entry supplies a nonlinear
instruction. One reusable western receiver can turn each report into
a physical M0 or M1 register for another program.

The spacing grows extremely quickly. The proofs apply at every length,
but this schedule cannot give a polynomial-size compiler. Finite words
can use blank exteriors. An arbitrary infinite operand stream generally
requires an infinite nonperiodic initial row.

## How one input reaches the same register

Use coordinates F(t,i) = run(x,t,t+i). In this frame,

```
F(t+1,i) = F(t,i) XOR (F(t,i+1) OR F(t,i+2))
```

For the simplest layout let D₀ = 0. Set T = 2^(2Dₖ), Dₖ₊₁ = Dₖ + T,
and place bit k at site 2Dₖ. The first four positions are 0, 2, 10
and 2058. No cell outside the assigned pins depends on the data.

Imagine temporarily omitting the new pin. The old rightmost bit is
constant in the moving frame. Each additional cell toward the west
can at most double the period, so all previous cells through index
zero have returned by time T. Meanwhile the leading edge of the new
pin reaches the old rightmost site exactly then. It passes through
zeros and XORs into that bit. The rest of the old strip is unchanged.
Subsequent disturbances behind the leading edge cannot catch it.
Repeat the same argument for the shorter layout. The result is

```
F(Dₖ,0) = x(0) XOR x(2D₁) XOR … XOR x(2Dₖ).
```

Taking the XOR of successive reports recovers each input. Thus the
moving output histories distinguish all distinct words, with fully
independent initial pins. The construction uses a sparse code.
Injectivity for consecutive raw input sites remains open.

## The nonlinear instruction

Write two adjacent cells (a,d) starting at each pin. The larger
gap T = 2^(1 + 2Dₖ) gives dates 0, 2, 34, 34 + 2^69, …. An incoming
state (b,c) and a command (a,d) collide to produce

```
(a XOR (!d AND b), d XOR (b OR c)).
```

| a d | New first bit | New second bit |
|---|---|---|
| 0 0 | b | b OR c |
| 1 0 | NOT b | b OR c |
| 0 1 | 0 | NOT (b OR c) |
| 1 1 | 1 | NOT (b OR c) |

For the kth report, entry k starts as the operand. It passes through
commands k−1 down to 0 in that order. The first two rays at date Dₖ
hold the answer. This order matters for the nonlinear instructions.
For example, setting every d to zero gives the running XOR on ray zero
and the running OR across both rays. The same seed computes all
prefixes without edits between them.

## Reusing the output

Reserve W additional sites immediately west of site zero and add W
to the gap exponent. Their arbitrary initial contents return at
every reporting date. In the single-bit version 138 sites suffice
to issue M0 for a high prefix XOR or M1 for a low prefix XOR 85 ticks
after each report. A physical intervention at any report can flip
just that one cell. It flips the response at that contact and every
later one while restoring the reserve at all subsequent reports.

In the paired version a high at site −1 computes the complement of
the two-ray OR in one tick while shielding the remaining receiver.
A total of 139 sites issues M1 exactly for a high OR at that report,
86 ticks after contact. Either layout admits an additional finite
program of arbitrary width by enlarging the reserve. The program's
initial cells are restored at every handoff. These are scheduled
moving reports. No claim is made about silence at other times or
stationary halting.

## Replay

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_sparse 1001
python -m research.general.grid_revisit.grid_revisit_majority_sparse 1001 --flip 1
python -m research.general.grid_revisit.grid_revisit_majority_sparse 101 001
python -m research.general.grid_revisit.grid_revisit_majority_sparse 0 1 --station
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_majority_sparse.py'
```

The tests replay all 16 four-bit words, all 64 three-command paired
programs, a returning reserve and single-site edits. For the long
receiver only the first report is replayed. Even its second gap would
require at least 2^138 ticks. The general repeat claim follows from
the proof.

## Proof map

The Lean namespace is `Rule30.Grid.Revisit.Majority.Trail.Sparse`.

* [Meeting](../../../Rule30/GridRevisitMajorityTrailSparse.lean),
  [stream](../../../Rule30/GridRevisitMajorityTrailSparseStream.lean)
  and [input](../../../Rule30/GridRevisitMajorityTrailSparseInput.lean)
  give `Ready.collapse`, `Ready.report`, `distinct` and `flip`.
* [West](../../../Rule30/GridRevisitMajorityTrailSparseWest.lean),
  [adapter](../../../Rule30/GridRevisitMajorityTrailSparseAdapter.lean),
  [intervention](../../../Rule30/GridRevisitMajorityTrailSparseEdit.lean)
  and [trial](../../../Rule30/GridRevisitMajorityTrailSparseTrial.lean)
  prove `recurring`, `ongoing` and `changed`.
* [Collision](../../../Rule30/GridRevisitMajorityTrailSparsePair.lean),
  [flow](../../../Rule30/GridRevisitMajorityTrailSparsePairFlow.lean)
  and [command pins](../../../Rule30/GridRevisitMajorityTrailSparsePairInput.lean)
  give `collide`, `execute` and `edit`.
* [Two reports](../../../Rule30/GridRevisitMajorityTrailSparsePairAccum.lean)
  and [release](../../../Rule30/GridRevisitMajorityTrailSparsePairRelease.lean)
  give `both` and `triggered`.
