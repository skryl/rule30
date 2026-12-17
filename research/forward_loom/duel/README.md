# A generated Queue bit settles a tie

`Rule30.SparseTag.Duel.exact` covers an infinite nonregular
subfamily of the 14-slot [SparseTag](../../general/sparse_tag/README.md) program.
The alarm is `0011` at sites −2 through 1, checked every ordinary
tick starting at zero. The initial row carries the moving Queue
and two physical signals. It evolves by Rule 30 alone.

## Which inputs

Use the ordinary 14-cell SparseTag frames for U, D and E. Each
contains one high bit at position 7, 1 or 10 respectively, counting
from zero. The chronological input is

```
(E if b else D)  U^(m+1)  D  U^n  E
```

for arbitrary natural numbers m and n and one bit b. The first
pass writes seven cells per frame, with the single one now at
offset 0, 1 or 3 respectively. No initial command marks. If the
first generated token is E, its fourth bit marks immediately.
For D the signed rank of the closed record is m − n. SparseTag
halves the rank during clean passes, so a mark occurs exactly
when it is nonzero. Thus the criterion is **m ≠ n or b**.
The source mark tests for a one at slot 3.

`leftValue` and `rightValue` recover the two lengths by independent
scans from opposite ends. Each scan stops at the middle D.
`alarmNotRegular` uses literal concatenation of the left and right
input blocks with b clear. Any two left lengths can be distinguished
by a common suffix. The one finite-patch encoding `Duel.code` is
defined on every binary tape. The source correspondence here is
for the displayed family.

## Actual Queue and supplied age

Write N = 14(m + n + 4) and i = N + 3. At step i the current
generated tape v consists of b, three zeros, the seven-cell encodings
of `U^(m+1) D U^n E`, and a further D if b is zero.
`generated` proves this identity. The installation computes its
schedule from this explicit formula. With P = 2^28, it selects

```
t = P × (launch(3i, v) − launch(0, w)).
```

Here w is the original input. The age is supplied and may differ
between the two b branches. The beginning of the row contains
the actual raw Queue and header. `moving` and `transit` give all
preceding positive-duration raw transitions, including the initial
writes. `endpoint` identifies the actual parsed Queue state and tap.
The passive reader performs no actions. `observer` equates its
existential report with the physical alarm. `simulation` and
`initialized` provide the positive-duration contract on this family.

## Independent arrivals

Let σ be the fixed Queue polarity at address 3i, read as zero or
one. Use the same conservative time allowance B for every tape of
length N. With d the SparseTag deadline the geometry is

```
B = P × 2^(3N + 24(d(N)+3))
j = 2(B+m) + σ
k = 2(B+n) + σ
```

At tick t the tap is at site 36 + 143j. The **whole** row at this
tick is the join of an upper arm depending only on (N,m,b) and
a lower one depending only on (N,n), by `factor`. Both distances
have been set without a comparison. Changing b changes only this
one cell of the contact row, even though the launch ages can differ.
`exchange` proves equality of the complete rows after a single edit.

The nine fixed cells just below the tap pack to 202, low site
first. After 15 ordinary ticks the bit has selected a packet at
site 21 + 143j. It travels 13 cells in 26 ticks, alternating its
carried value. The western command arrives at site 21 in 15 + 286k
ticks from contact. At coincidence it installs ten cells packing
to 545 on sites 11 through 20. Everything above site 28 is free.

| Eight cells at 21 | Result after the western arrival |
| --- | --- |
| 49, packet A | A protected cycle excludes the alarm forever |
| 97, packet B | First hit after 53 ticks |
| 173, undisturbed plate | First hit after 42 ticks |

An earlier packet reaches the detector before the lower command
can disturb it. The first positive time is therefore

```
t + 15 + 286 min(j,k) + (53 if m = n else 42).
```

For D and unequal counts, `chronology` puts the first marked
moving launch strictly after t and strictly before either arrival.
On equality, flipping the single cell at t suppresses the first
hit forever or turns perpetual silence into a hit. On inequality
the same edit leaves the relative first time unchanged. `tie` and
`off` concern separate diagnostic trajectories. The unedited
construction needs no intervention.

This is a finite but very large layout for a decidable family.
The two counts and contact age come from preparation. The physical
receiver compares the distances and reads one generated bit. It
does not detect arbitrary later Queue marks by itself. General
cyclic tag simulation and universality remain open.

## Checks

```sh
python -m unittest discover -s tests -p 'test_forward_loom_duel.py'
python -m research forward_loom_duel 1 1
python -m research forward_loom_duel 2 1
```

Python checks 72 source schedules against literal iteration.
It tests the physical comparator separately, with both tap values,
small distances and arbitrary example suffixes. It clips the
western row outside the finite observation cone. The enormous
padded source installation and the infinite silence assertions
are verified symbolically in Lean.
