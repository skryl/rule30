# A two-program decision controls arithmetic and returns

Import `Rule30.TwoReachRaceMotionEdit` in namespace
`Rule30.Two.Reach.Race`. Two independent [first-halt streams](../race/README.md)
now feed subtraction and physical motion. The stationary version
also returns its final borrow to the next evaluation.

## The two operands of a decision

Let E mean both machines first halt on the same step through h.
The incoming bit q occupies physical site zero, with a guard at
site one. The first visit takes q from the initial row. Later
visits use the preceding final borrow.

1. The [receiver](../../../Rule30/TwoReachRaceRouter.lean) and one high
   slot produce state 2q after eight turns.
2. The coincidence program adds E. In the resulting packet,
   offset 2 reads NOT q and offset 5 reads E.
3. A ten-turn map selects any of the 16 functions F(q,E).
   Packet 0 represents true and packet 2 represents false.
   The actual value F(q,E) appears at packet offset 2.
4. [Two extra zeros and three ticks](../../../Rule30/TwoReachRacePort.lean)
   complement this site and restore a true guard. The subtraction
   starts from that physical pair.

A turn takes 13 ticks and moves six sites left. Including n
slots in the coincidence program, D = 18 + 3n turns reach the
decision at tick 13D, site 2−6D. Its complemented version reaches
site 1−6D three ticks later. The complete lower tape remains
valid even after a single inversion of that decision site.
Both inputs of F are visible 130 ticks before the decision
([Decision.raw](../../../Rule30/TwoReachRaceDecision.lean)).

## Stationary recurrence

Use [Machine.tuned](../../../Rule30/TwoReachRaceLoop.lean) with the
[velocity loop](../../two/five_velocity/README.md). For operands A, B of
k+1 and l+1 base-four digits, write M = 4^(k+1), N = 4^(l+1).
With z = F(q,E), the physical traces give

```
A′ + z = A + M b
b = z [A=0]
B′ + b = B + N c
c = b [B=0]
A′ + M B′ + z = A + M B + MN c
```

The first borrow b chooses the subsequent spatial magnitudes
i b for every i from 1 to the supplied growth limit. The final
zero cell of this interval goes into the B operation. The new
borrow c returns to site zero and becomes the next q.

[Machine.Round.decrement](../../../Rule30/TwoReachRaceBorrow.lean)
relates the two physically written amounts to z. The compensating
delay is the ordinary velocity padding plus 1−6D. The compiler
increases the second countdown if needed. The resulting period
is the ordinary velocity period plus 7D+4. It depends only on the
shapes, horizon, countdowns, digit widths and growth limit.
The same left exterior works for either starting bit. It is
ultimately periodic with preperiod plus period bounded by
2^(2T) beyond T cells for return time T.

[Decision.recurrent](../../../Rule30/TwoReachRaceFeedback.lean) applies on
every return. For XOR with A=B=0, the site alternates exactly when
E holds. A complete horizon for the left table alone suffices to
remove the time qualification on E, with an explicit cutoff for
one through five labels. [Decision.persistent](../../../Rule30/TwoReachRaceToggle.lean)
shows that changing only the physical decision cell on any one
round reverses the borrow and growth choice on every later round.
Even for arbitrary A, B the immediate written amount changes.

The table tests and multi-digit operands are resupplied on each
return. Only q carries over. This leaves open the reuse of the
altered multi-digit values on later rounds.

## Perpetual motion on one finite input

A second construction takes the same decision and low subtraction
to the perpetual velocity selector. From the same input it reads
m b at **every** positive m. Alternatively, the borrow can serve
as the initial unit of a supplied Compass program.

[Motion.built](../../../Rule30/TwoReachRaceMotion.lean) gives a finite
patch on one fixed period-101 stock with blank right tail. Let
W, U be the total consumed rays and ticks through launch of the
Compass fronts, including the packet program and subtraction.
Set R = W + 101 floor((35U+113)/101) − 11U. The patch starts at
−R and has length R+2, with W+24U+13 ≤ R ≤ W+24U+113.

[Motion.switch](../../../Rule30/TwoReachRaceMotionEdit.lean) proves
exactly when the decision site controls this whole future.
After a one-site change at tick 13D, every positive observation
has the opposite zero flag if A=0. Every flag stays the same if
A is positive. No edits are required in either ordinary run.

## Reproduce

```sh
lake build Rule30.TwoReachRaceMotionEdit
python3 -m unittest discover -s tests -p 'test_two_reach_race*.py' -v
```

Build `orbit_fast` and `preload_fast` for the larger replays.
[The executable](two_reach_race_feedback.py) uses positive
`length` for the growth interval. The corresponding Lean input
m is length−1.

```python
from research.double.live_grid.double_live_grid import Instruction, State
from research.two_reach.race.two_reach_race import Job
from research.two_reach.race_feedback.two_reach_race_feedback import build, replay, growth

x = Job((Instruction("halt"),), State(0, 0, 0), 1)
w = build(x, x, 0, length=2)
assert (w.period, w.date, w.site) == (15232, 1404, -646)
assert [r.counts for r in replay(w, 0, 3)] == [(1, 2), (0, 0), (1, 2)]
assert [r.counts for r in replay(w, 0, 3, flip=0)] == [(0, 0), (1, 2), (0, 0)]
assert growth(w, 0, 12) == tuple(range(1, 13))
assert growth(w, 0, 12, flip=True) == (0,)*12
```
