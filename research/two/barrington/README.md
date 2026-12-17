# Bounded two-counter halting with a stationary detector

[Machine.pulse](../../../Rule30/TwoBarringtonMachine.lean) works for **every
finite two-counter table, every starting label and both natural
registers**. Choose a horizon H before launch. The word at sites
−64 through 72 matches the detector exactly once if the machine
halts within H steps, and never matches otherwise. This covers
the initial state and every intervening and subsequent tick.

Change one initial cell to ask whether the machine is still
running after H steps. No other cell, table entry, register,
timing parameter or detector changes. The two experiments have
complementary answers, including for H=0.

This is a **bounded** result. There is one input row per horizon.
[Machine.family](../../../Rule30/TwoBarringtonMachine.lean) puts the
existential choice of H outside the physical run. A universal
simulation would have to remove that choice. In particular, this
construction gives no detector on one fixed input for the
unbounded question.

## Why the row can answer the question

Use M labels and the graph of V=M(2H+1)² triples (q,dx,dy).
The offsets measure changes from the two unknown initial amounts.
For each possible edge, [Reach.adjacent](../../../Rule30/TwoReachGrid.lean)
asks whether a given instruction at q has the specified exit, and
whether a single X or Y threshold permits that motion. HALT has a
self-loop. An unreachable triple with a negative actual balance
cannot invalidate the construction. Only edges reached from the
start are used in [the endpoint proof](../../../Rule30/TwoReachSegment.lean).

To test n steps from a to b, split n in half and take the OR over
all possible middle vertices c of the two shorter tests joined by
AND. Use a balanced tree for the OR. The [final formula](../../../Rule30/TwoReach.lean)
tests H steps to any vertex with a HALT label. Its structure depends
only on M, the starting label and H. Neither a simulated trajectory
nor the answer to the question enters the construction.

The [compiler](../../../Rule30/TwoBarrington.lean) uses Barrington's
width-five method. Each elementary command takes **39 ticks**
and moves the eight-site register 18 cells left. The command
displaces state i by 3 modulo 5 for a zero or swaps states 2 and
4 for a one. Verified [physical returns](../../../Rule30/TwoFeedbackFive.lean)
restore the unread commands under arbitrary material to the right.
The two variants at the start of a slot differ at one cell.

The compiler uses [three cycles and their inverses](../../../Rule30/TwoBarringtonGate.lean).
If a formula is false, its program fixes all five states. When
true it applies the chosen cycle. To realize a conjunction, choose
two cycles U and V from the same set. Run the left program targeting
U, the right targeting V, then their inverse versions in that order.
When either child is false, the other pair cancels. When both are
true, the resulting permutation is the target. No extra commands
are required between the four subprograms. Negation reverses the
requested polarity. Only a negated conjunction needs extra
constant commands at an internal node.

For the output choose the cycle i ↦ i+1 modulo 5. Start at 2.
The first command, a free query bit, sends it to 4 for a true
request and 0 for a false request. The formula then ends at 0
exactly when it agrees with the query. The [alarm proof](../../../Rule30/TwoFeedbackFiveAlarm.lean)
accepts that register value only. [Machine.one_cell](../../../Rule30/TwoBarringtonMachine.lean)
proves that the request differs at exactly one site of the installed
row. All later commands are literal copies of one table flag, one
operand threshold or a constant **at their launch times**.
The [wire theorem](../../../Rule30/TwoBarringtonWire.lean) does not assert
that each initial tape bit is a literal. The inverse preparation of
the tape can mix several commands.

## Certified size

Let r be the maximum number of binary gates on a root-to-leaf
path. An OR counts once, just like an AND. Negations cost no
rank. Taking log₂(0) as 0, the proofs give

* r ≤ 4 + (⌊log₂ H⌋+2)(⌊log₂ V⌋+2).
* C+2 ≤ 13·4ʳ for the number C of 39-tick commands including
  the query. The alternative bound is C ≤ 10·4ᵈ+1 for ordinary
  formula depth d.
* N = 2049(3C+106). The initial patch has length 72N+8 starting
  at −66N, with an alternating left exterior and blank right
  exterior. The query is site 6N−1. The unique possible alarm
  tick is 13N+4.

Thus the certified time and patch size are quasipolynomial in
H for fixed M. They are uniform over programs and register values
at fixed M, entry label and H. The constants matter. Even two
labels and H=2 generate 27,801,648,795 commands in the direct
implementation. The Python counter computes this number using
shared subformulas without expanding the program.

## A complete small replay

Consider DECJZ X followed on success by DECJZ Y, with a halt
only on the second zero exit. Its simplified formula is
X positive AND NOT Y positive. This example uses the two
threshold literals directly. The general construction above
builds a much larger graph formula.

```sh
lake build Rule30.TwoBarringtonMachine
python3 -m research two_barrington 5 0
python3 -m research two_barrington 5 0 --flip
python3 -m research two_barrington 0 3 --negative
python3 -m unittest discover -s tests -p 'test_two_barrington.py'
```

The formula needs 29 commands. A shorter guard checked on the
actual tape gives a hit at tick 5,529 on (5,0). Flipping the query
after loading cancels that hit. Requesting the negative answer on
(0,3) gives a hit. The longer uniform proof gives tick 5,140,945.
The tests exercise all six cycles, both polarities, all five entry
states and an independent transition-by-transition two-counter
comparison. The repository cross-check compares every command,
the final register and the uniform date with Lean.
