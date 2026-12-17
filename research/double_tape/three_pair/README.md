# A live label selects the order of two counter instructions

[Machine.sim](../../../Rule30/DoubleTapeThreePairSim.lean) proves `Two.Realizes`
for a family of ordinary two-counter programs on fixed period-101
and blank exteriors. One **427-site detector** reads sites −407 through
19 at all times. Each pair of instructions takes 9292 ticks. Its first
match is exactly at the first halted pair boundary. If the source
never halts the detector stays silent forever.

A phase specifies one operation on X and one on Y. Each is an
increment or a decrement with a zero exit. There are two live labels.
Each label chooses which register goes first. An intermediate source
label retains the first answer, so all four pairs of answers may lead
to independent destinations 0, 1 or halt. Increments always take the
positive exit. Phases repeat in a fixed nonempty cycle.

The input compiler reads **no live labels** when preparing the control
tape. It builds two independent streams of register flags. The Rule 30
controller combines them with the live label. Its own reads always
follow the order X, Y, X. The choice of source order is represented
in the simulation relation at the intermediate checkpoint. Both
instructions run in each completed pair, so the new amounts are
independent of their order. A program whose control can change these
amounts arbitrarily would require a different source argument.

## Factoring all 6561 tables

There are eight entries in a dispatch table, one per pair of flags
and live label. Each has three possible destinations.
[PairTest.correct](../../../Rule30/DoubleTapeThreePairTest.lean) realizes all
3⁸ choices as a composition of three ternary maps.

1. For each value of X's flag, select a live label whose two Y outcomes
   differ, if there is one. The first map sends the selected label
   to 0. It sends the other label to 1 for X low or 2 for X high.
2. The middle map sends 0 to Y's flag. For incoming 1 or 2 the X case
   and the label are already determined. Return the index of the
   requested result in the final map for that X case.
3. The final map sends 0 and 1 to the two results for the selected
   label. If these are distinct use the remaining trit as its third
   output. Otherwise both labels ignore Y and the remaining entry
   can hold the other label's constant result.

Only the first and last maps receive X. Only the middle map receives Y.
The second read of X needs the same flag in another part of the tape.
No command is selected by consulting a pair of flag values.

## Fixed detector and finite row

Two successive keys 1 mark a pair boundary and preserve the incoming
trit. [All 27 maps](../../../Rule30/DoubleTapeThreePairWord.lean) have seven-key
implementations without adjacent 1s and with neither end equal to 1.
Thus the 23 keys in a pair have exactly one delimiter. A temporary trit
2 inside a map cannot trigger the halt word.

[Ready.exact](../../../Rule30/DoubleTapeThreePairPhysical.lean) covers every
tick. At the final boundary the two marker keys are followed by 2,2,
which send all states to 1, and one last key 1 on pure stock. The
departing marker excludes further matches. The physical trace can
continue after the first halt. Its later labels have no source
interpretation once the machine has stopped.

For cycle length L the bound B = L × (max(X,Y)+3) follows from the
[periodic flag argument](../three_schedule/README.md). The patch
has 16662 + 95243B sites. The source checkpoints occur at offsets
0 and 6464 within a pair. At the latter point the controller has
applied the first two maps. The third consumes the remaining 2828 ticks.

## A one-site program change

[Ready.restart and redirect](../../../Rule30/DoubleTapeThreePairEdit.lean)
preserve the entire unread suffix at every pair boundary. If the
label is 1, clearing only site −2 changes it to 0. Both register
streams and all remaining commands survive. At initialization
`legitimate` proves the changed row is a valid simulation of the
same machine on the same counters starting at label 0.

The example tests Y first on label 1 and X first on label 0.
For X = Y = 0, label 1 halts at tick 9292. Clearing site −2 gives
permanent silence. For X = Y = 1 that same change is possible one
pair later, at tick 9292, before a halt at 18584.

```sh
lake build Rule30.DoubleTapeThreePairEdit
make preload_fast
python -m unittest tests.python.double_tape.test_double_tape_three_pair
python -m research double_tape_three_pair 0 0
```

The tests enumerate all 6561 tables and the 27 unmarked words. They
also replay the raw labels, the complete detector at every tick
through shutdown and a late site edit on uninterrupted Rule 30 cones.
