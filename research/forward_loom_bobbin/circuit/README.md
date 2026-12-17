# Arbitrary finite NAND circuits in one Bobbin source run

For any finite input width and finite list of NAND gates, the
[fixed Bobbin tag table](../overview/README.md) can write every input
and gate value, in order. A gate may use any two earlier bits,
including previously generated results. Every value is written by
an actual high command on the unedited tape.

* False appends P = 10000.
* True appends Y = 00100.

All choices for the initial data are X = 01000 and Y records with
one trailing zero. The two ends of each operand slot are Y,X for
false and X,Y for true. The interior of the slot is fixed. Changing
one operand exchanges just these two records. The entire layout,
including its length, otherwise depends only on width and gates.

The main Lean theorems are
[width and compiled](../../../Rule30/ForwardLoomBobbinWiring.lean)
and [sourceCommand and increasing](../../../Rule30/ForwardLoomBobbinCircuit.lean),
all in the namespace `Rule30.ForwardLoom.Bobbin.Fifo.Action`.
The ordinary command dates may depend on input and generated data.
They are specified by generation number, with each generation
consuming its actual starting tape. A raw head read at a scheduled
date is unnecessary for the writes to take place.

The compiler allocates space for a bounded number of gates.
The general construction is extremely large. Use the shorter
search and literal replay below for numerical experiments.

## Where the results appear on a Rule 30 trajectory

Place the compiled tape once in [Queue](../../compass_queue/overview/README.md) on blank
tails. Suppose the command that writes a result leaves y older bits
in the queue. After those y bits pass, the new P or Y is at the
front. The queue behind it can change during that time.
The first bit of P is high and the first bit of Y is low.

[CircuitCell](../../../Rule30/ForwardLoomBobbinCircuitCell.lean) proves the
next observation is the literal result. For command k at that return
and its physical launch s, wait P₀ × 2^(3k) ticks, where P₀ is the
fixed Queue clock scale. At the resulting tick t sample the cell at
tap(3k + 1) + t. Its value is the complement of the head, exactly
the result.

[CircuitOrder](../../../Rule30/ForwardLoomBobbinCircuitOrder.lean) proves
that every input and gate value appears this way on **one orbit
in strictly increasing physical time**. At a given command the
genuine launch date is unique. Finding the launches and selecting
the moving cells still require an external reader. This gives no
general method to re-create circuit space internally or to ring
a stationary alarm on a given final result. See [Chain](../chain/README.md)
for a compact instance where a generated value affects exhaustion.

## A runnable four-gate example

For inputs x,y generate a = NAND(x,y), b = NAND(x,a), c = NAND(y,a)
and d = NAND(b,c). Then d is XOR. The general compiler proves the
last write in `xorOutput`. Independently, the short search finds a
single 58,326-symbol layout. Its two data choices exchange zero-based
record indices 14 and 15 for x, and 11 and 12 for y. The following
table gives actual source command numbers on that shorter layout.

| x,y | x | y | a | b | c | d | Last write |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 0,0 | 197030 | 272650 | 340831 | 403786 | 485946 | 575170 | P |
| 0,1 | 197030 | 272651 | 342421 | 433131 | 533510 | 632566 | Y |
| 1,0 | 197026 | 275410 | 353511 | 420315 | 486691 | 551556 | Y |
| 1,1 | 197026 | 275411 | 377145 | 490151 | 599266 | 708765 | P |

    python -m research forward_loom_bobbin_circuit
    python -m research forward_loom_bobbin_circuit --swap 2
    python -m unittest discover -s tests -p test_forward_loom_bobbin_circuit.py

The default replay generates one common suffix by fitting the
whole four-row table. It then executes every raw source command
using only the fixed five appendants. The suffix search solves
one phase coordinate at a time and retains short words fixing all
coordinates already solved. Its pruning can miss solutions. The
shorter example uses one bit-dependent guard per report. The
separate `--swap 2` diagnostic exchanges P and Y in the first
NAND daughter, once, at creation. The final command slot then has
a low head for all four assignments. This demonstrates sensitivity
to the daughter, without asserting that an arbitrary fault in a
gate has standard Boolean circuit semantics.

## Construction

Keep the [FIFO of high positions](../fifo/README.md).
A word w of residues acts on a vector of k write positions. For
each coordinate, treat it as the entering phase for the current
generation. Process w at that phase, record the ending phase and
use the emitted word at the next coordinate.

Concatenating words composes actions. Each coordinate is translated
modulo five by a function of earlier coordinates. The transformation
is invertible and its order divides 5^k. In particular, varying
the input cannot be reduced to a reset or a two-cycle on just
these finite phase vectors by repeatedly applying one fixed word.
This restriction still allows nonlinear controlled translations.

The central construction is `independent`. For any two finite-depth
actions U,V there is one word preserving an initial binary digit
and applying U on the remaining digits when that digit is zero,
V when it is one. Here is how the construction works.

1. Write a,b,c,d,e for the singleton residues 0,1,2,3,4.
   On the two entering phases 0,1 the available pairs of actions
   include (a,b), (c,d), (d,e), (e,a). The action d increments the
   first coordinate. Conjugating a by d or d² gives c or b. Also
   e is b followed by the conjugate of a by d³.
2. With independent conjugators, (a,b) rotates to (b,a). Dividing
   (e,a) by (b,a) isolates the conjugate of a by d³ on the first
   branch. Rotate it back. This isolates a on the first branch.
   The remaining products and rotations isolate both a and d on
   both branches, hence arbitrary words.
3. Initially these conjugators are only approximations. Commuting
   each approximation with a fixed action improves the error by
   one level of a finite central series. In detail, when two words
   agree on k earlier phases, their difference on the next phase
   is a modulo-five function on k digits. Each commutation takes a
   finite difference of that function. After 5^k differences it
   vanishes, because taking a difference in the last digit commutes
   with all the triangular actions and five such differences cancel.
   Iterating the construction therefore gives exact words at every
   requested finite depth.

Use the selector recursively to translate the next phase by an
arbitrary function on a binary prefix. Each input block shifts
two neighboring coordinates in opposite directions. Each gate
then translates the next coordinate by its Boolean result minus
the preceding value. Consequently the action sends
`0 :: input ++ answers` to `input ++ answers` followed by one
more digit. This shift identity forces the actual successive write
phases of the unedited source run. The circuit does not receive a
stream of externally supplied phases.

To obtain literal writes, precede the action by a zero residue and
an inverse so the phase equations are unchanged. Between data
phases the general compiler sets two guard phases 4,3. At a data
phase x the front residue 0 produces a leading P. The first high
in that generated P has residue x, and therefore writes exactly
the requested P or Y. Phase 4 takes x = 0 or 1 to residue 4 or 1.
Phase 3 takes either result back to 0, ready for the next data
phase. This argument also excludes premature exhaustion.

## Proof map

* [Action](../../../Rule30/ForwardLoomBobbinAction.lean),
  [Difference](../../../Rule30/ForwardLoomBobbinDifference.lean),
  [Center](../../../Rule30/ForwardLoomBobbinCenter.lean) and
  [Nilpotent](../../../Rule30/ForwardLoomBobbinNilpotent.lean) prove the
  action laws, bounded order and finite central series.
* [Pair](../../../Rule30/ForwardLoomBobbinPair.lean),
  [Independent](../../../Rule30/ForwardLoomBobbinIndependent.lean) and
  [Selector](../../../Rule30/ForwardLoomBobbinSelector.lean) construct the
  independent actions and controlled translations.
* [Inputs](../../../Rule30/ForwardLoomBobbinInputs.lean),
  [Program](../../../Rule30/ForwardLoomBobbinProgram.lean) and
  [Evaluation](../../../Rule30/ForwardLoomBobbinEvaluation.lean) prove
  sequential evaluation with the earlier phase bits available.
* [Rearm](../../../Rule30/ForwardLoomBobbinRearm.lean),
  [Report](../../../Rule30/ForwardLoomBobbinReport.lean),
  [Aperture](../../../Rule30/ForwardLoomBobbinAperture.lean),
  [Wiring](../../../Rule30/ForwardLoomBobbinWiring.lean) and
  [Circuit](../../../Rule30/ForwardLoomBobbinCircuit.lean) give the
  regenerated commands and equal-width X/Y operands.
