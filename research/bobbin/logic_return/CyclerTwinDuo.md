# Finite search for a live controller on the five-rule source

The [frame checker](bobbin_logic_return_cycler_twin_duo.py) tests an
entire Turing move in one period. Both register units may change
across the move. The checker recovers the clock from the input and
has no prescribed paths at the interior cuts. A terminal branch
need only announce that the next instruction is undefined. This
avoids the recurrent stopped state of [Twin](CyclerTwin.md).

A successful set of frames would implement an unbounded **first-hit
test for the specified machine**. The [example](CyclerTwinWave.md)
has a genuine cycle and decides between returning and stopping.
Its head only visits two cells. A passing universal controller and
a Rule 30 implementation remain open.
For any table with arbitrarily long finite halting runs,
[a necessary condition](CyclerTwinBounded.md) is that the radix be
a power of five.

## The four inputs

Use the [FIFO of high positions](../../forward_loom_bobbin/fifo/README.md)
of the binary cyclic tag source with appendants
`10000, 00100, 01000, 0, 00110`. A sweep consumes the current queue.
Each digit in the following words is a residue modulo five of a
one in that queue. A frame has five literal words and produces

~~~text
F(x,y) = A U^x B V^y C.
~~~

A live call begins with write phase 4 and labels `2 F(x,y)`.
Choose a positive number h of sweeps. Run the sample x=y=0 and
record the h entering and exiting write phases. Apply the following
checks to x,y in {0,1}.

1. Check that the same phases work on every sample.
2. Follow the descendants of the prefix `2 A` with the recorded
   entering phases. The first surviving label must be 2 for a
   live destination and 1 for a terminal destination. The original
   leading 2 need not survive.
3. For a live destination, the final phase must be 4 and the result
   must match `2 G(x,y)` for the chosen target frame G. Compare
   the profiles of the words. A profile is the exiting phase
   and emitted word obtained by sending the labels once at phase 0.
   For any other initial phase just add that phase modulo five to
   both the exit and each emitted label.

Here is why the tests extend to **all** x and y. With y fixed,
compare x=0 and x=1. The common suffix has an invertible action
on histories of write phases. Cancel it to conclude that U leaves
its entering history unchanged. Thus arbitrary repetitions of U
emit repetitions of a fixed word, with identical phases at the next
cut. To compare the profiles, the difference between exit phases
at x=1 and x=0 first fixes the repeated word's displacement on
both sides. Each further copy has the same effect up to translation
by this displacement. The two word equalities at zero and one copy
extend by concatenation and translation. Apply the same argument
again in y. In particular, normalization is only a way of checking
equivalence. No word on the running queue is rewritten by hand.

## Applying a Turing table

Store each side of a binary tape nearest cell first, in base k ≥ 2,
with blank 0 and high 1. Let r and v be the nearest west and east
bits. A live key is a pair of state and current symbol at which
a move is defined. Give every live key a frame. For a move writing
bit d, use all four choices of r and v.

| Direction | Source populations | New head | Target populations |
|---|---|---|---|
| left | kx+r, ky+v | r | x, k²y+kv+d |
| right | kx+r, ky+v | v | k²x+kr+d, y |

These affine substitutions are still frames. A move into a key with
no instruction uses the terminal test. The table is checked once,
independently of the duration of the computation.

Read the third bit of the binary FIFO one sweep after each checkpoint.
Label 2 generates `01000` and label 1 generates `00100`. Consequently
the existence of a high sample by checkpoint n is equivalent to
halting in at most n moves. No condition is imposed on samples
after the first high. The periodic sampling convention is an
**external reader** of the source.

For a common startup word fix a loader frame, an initial state and
a positive loading time. Its populations are the numeral of the
western stack and the numeral of the head followed by the eastern
stack. Test the two choices of head bit using the same passage
conditions. This keeps the loader independent of the input.
Expanding the two numerals into repeated units can cost exponentially
many commands in tape length. There is no complexity reduction here.

## Finite search without guessing a maximum control length

Given a source frame and a live target of shape G(kx+i, ly+j)
with positive slopes, take the four output profiles after removing
the leading marker. Let Nxy be their label lengths. The lengths of
the two target unit profiles must be

~~~text
u = (N10 − N00) / k
v = (N01 − N00) / l.
~~~

At (1,1) both units occur. Guess the lengths of the front and middle
profiles from 0 through N00, and four displacements modulo five for
the front, west unit, middle and east unit. Slice the (1,1) output
at the implied positions, subtracting the accumulated displacement
at each cut. The remaining length and final displacement determine
the last field. Spell each profile as a literal word and check the
four samples. Every passing target has a representative among at
most **625 (N00+1)²** candidates. The Python search additionally
checks divisibility and the displacement equations before trying cuts.

Starting from the two loader branches, propagate these finite
choices along the finite graph of live keys. The Python function
`layouts` explores the choices depth first and checks a returning
edge against the previously assigned frame. It expects all live
keys to be reachable in the control graph, ignoring the tape.
The procedure can be expensive. Its finite depth covers a state
graph only and places no bound on simulated time. The loader,
period, radix and table still have to be chosen.

~~~sh
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_duo
~~~

## Lean

* [Duo.full](../../../Rule30/BobbinLogicReturnCyclerTwinDuo.lean)
  proves the four-sample equivalence. [Duo.arrives](../../../Rule30/BobbinLogicReturnCyclerTwinFirst.lean)
  lifts a passing transition to the actual FIFO.
* [Duo.unbounded, shared and eventually](../../../Rule30/BobbinLogicReturnCyclerTwinReport.lean)
  relate the binary observations to the partial Turing table,
  conditional on passing frames.
* [Duo.menuLength and complete](../../../Rule30/BobbinLogicReturnCyclerTwinSuccessor.lean)
  give the count and completeness for one successor.
  [Duo.finite](../../../Rule30/BobbinLogicReturnCyclerTwinFinite.lean)
  proves that a finite list search succeeds exactly when a full
  controller exists for the specified parameters and covered graph.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinFinite
~~~
