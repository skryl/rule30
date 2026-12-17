# Generated active heads on one unbounded run

Fix a [Spring](../seven_spring/README.md) row and one of the
four commands `g`. A fixed 260,000-phase binary cyclic tag system
(CTS) recomputes the live word one Rule 30 tick at a time. Every
560 ticks, one newly generated probe selects a one head at phase
0 or phase 1. Phase 1 with a one head is the designated mark.

The unedited case uses one initial CTS tape and one initial
Rule 30 row. Neither depends on the number of visits. For the
complement command X, requests and suppressed requests recur
forever. The binary mark sequence is **not ultimately periodic**.
This concerns the set of times in a single run. The moving bit
itself simply alternates by visit number.

**Boundary of the result.** The physical observation moves west.
There is no stationary detector here. One source epoch can take
many binary CTS steps per Rule 30 tick. This family has four fixed
control tables and two seeds per table. It supplies no general
encoding of an arbitrary target CTS.

## What the kernel checks

Write `j(n)` for the chosen binary head time and `s` for the fixed
initial row. On an ordinary run let

```
b(n) = run s (560*n + 28) (-150*n - 1).
```

The namespace is `Rule30.Watched.Control.Seven.Edge.Well`.

* `marks` supplies strictly increasing times `j(n)`. At each
  `j(n)`, the tape head is one and the phase is `b(n)`. At **every**
  binary time `i`, the source is marked iff some `n` has `i=j(n)`
  and `b(n)=1`.
* `generated` shows that the entire initial tape has been consumed
  before the first such head is used. The lead time grows with the
  generated clock. In particular,
  `j(n+1) > j(n) + 2^(560*(n+1))`.
* `requests`, `isolated` and `aperiodic` prove recurrence and
  arbitrarily long gaps for X. The sparsity in binary time comes
  from the growing clock.
* `sync` also allows any external diagnostic sequence. After
  reading a selected head, a diagnostic may replace just its
  appendant by the other phase's appendant. The physical copy flips
  just the measured cell at that instant. All later selected heads
  and all marked times are still accounted for. The observed bit
  before an edit determines the phase of the edited instruction.
* `opposite` changes just one instruction at visit `r` on X.
  Thereafter both copies evolve normally. Every later physical
  reading is the opposite of the unedited one, and the binary CTS
  suffix is marked exactly at its own selected times for those
  later visits where the unedited reading would have been zero.
  The raw binary times can differ between the two copies.

## Where the choice is computed

The alphabet in `CompassBellApertureSevenWellChip.lean` has 32,500
tokens. The eight coarse phases and binary compilation use the
existing `Tag.Table` construction. The prefix scans in `WellRows`,
`WellData` and `WellRounds` adapt the corresponding Seven scanner
lemmas. The frame holds the whole active right word, with blank
padding, and receives the next command every 280 epochs. Two
adjacent tags mark its left boundary. One isolated tag travels
with its 74th site. The region behind the boundary stays in the
tape but cannot corrupt the next update.

The last pass at tick 27 of each period computes the next tagged
digit from the three neighboring digits. It emits an opening
token, one of two ticket tokens and a closing token. Trailing
blanks force the reset pass to start at coarse phase 1. The opening
token moves it to 0 before the ticket. The ticket's one head now
occupies binary phase 0 or 1, and its appendant supplies the actual
new tagged digit for the next frame. The closing token restores
the coarse phase. `instructions` proves the two appendants have
the same length and place their single one at distinct positions.
All other instructions are unmarked. The
`Linked.cycle` proof uses the same whole right word on the source
and the physical side at the start and end of each period.

## Executable checks

```sh
python3 -m research compass_bell_aperture_seven_well 0000
python3 -m research compass_bell_aperture_seven_well 0100
python3 -m research compass_bell_aperture_seven_well 0 --timed
```

The argument is a diagnostic mask. All zeros leave the ordinary
run intact. `--timed` also computes the zero-based raw binary step
indices. The executable first-probe counts are

| Initial bit | Initial binary length | First ticket index |
| --- | ---: | ---: |
| 0 | 214,240,000 | 4,911,290,438,622,212,536,887,580,000 |
| 1 | 206,960,000 | 4,911,290,435,245,071,197,991,840,001 |

These exact integers use the Python acceleration. The kernel
proves the phase equality, growth bound and complete mark
correspondence. The test suite checks a literal sequence of
token passes with all binary zero runs counted, then compares
against accelerated scans on the actual initial frame and on
shorter clocks sufficient for ticket and reload examples. It
also compares generated phases with direct Rule 30 cone replay.

### How the accelerated count works

Let `N=2^(k+1)`, let `m` be the digit count and let `X` be the
frame's digit vector modulo 4. Each epoch has `N−1` rounds of
three passes. Measure cost in units of 32,500 bits.

* The base term is `24*(N+m+2)*(N−1)`.
* A clock digit is 2 precisely when its index and the positive
  round number have disjoint binary supports, by binomial parity.
  Summing its extra width gives `4*(3^(k+1)−N)`.
* For prefix summation `P`, each data pass and subsequent phase
  correction contribute `8*ceil(sum(P^r X)/4)` for
  `0 ≤ r ≤ N−2`. Use the smaller power-of-two period
  `2*2^ceil(log2(m))` and the inverse difference operator on two
  bit planes to sum a full cycle. Omit the last vector `DX`.
* The final adjustment is `12 + 8*(N+growth) + 24*probe`.
  The data grow by 2 plus any 75-site reload. A ticket adds two
  wrapper tokens. To recover its absolute one-head position,
  subtract the remaining token widths from the end of that
  epoch and add its one-hot offset.
