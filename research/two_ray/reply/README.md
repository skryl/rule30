# Changing a single two-counter branch

At any instruction of any [short stored program](../short/README.md),
the tested answer appears after 14 ticks on ray 5, physical site 19
relative to the instruction launch. The observer can begin with
**just this post-test row** and a bound on its finite support.
It recovers the original table and both register values, then uses
the observed bit to choose the next label.

[The main theorem](../../../Rule30/TwoRayCounterfactual.lean) is
`Rule30.Two.Ray.Field.switch`. It applies to every instruction index
and every finite table. Changing just that site changes the next PC
exactly on a DECJZ with distinct exits. Both registers have their
ordinary post-instruction values. An override forces the branch bit
only, so it cannot turn a positive decrement into a zero-preserving
operation. After that single diagnostic edit the modified copy
evolves autonomously forever, with the same external reader. All
future selected records follow the new PC and the original program.

## Reading the answer row

The launch always has a zero at site 5. Reading from the right edge
downwards, suppose every original cell strictly to the right of j
has already been recovered. Temporarily set j low and compute its
14-tick output in the moving frame. XOR that prediction with the
measured output. This recovers the old j, since a rightmost
difference persists on its moving ray. At site 5 use the known
original zero and save the measured value as the answer.
[TwoRayRepair](../../../Rule30/TwoRayRepair.lean) proves exact reconstruction
on the full line, even on the edited copy.

[TwoRayReply](../../../Rule30/TwoRayReply.lean) proves that either choice of
this bit leaves the row calibrated. Matching starts one tick later
using the carry sites of the **resulting** row. Some of those sites
can change after an edit. [TwoRayRespond](../../../Rule30/TwoRayRespond.lean)
proves that with the real answer the date and row are exactly the
ordinary next checkpoint. `Ready.path` covers any finite sequence
of diagnostic choices.

## A two-label example with opposite outcomes

Label 0 tests X. On positive, decrement and jump to 1. On zero,
stay at 0. Label 1 halts. Leave Y arbitrary.

* With X empty, the visits occur at ticks *n*·2^(21+2Y).
  No selected halt bit ever appears. Choose any one *n* and invert
  the observed answer 14 ticks later. The next visit halts and
  every later selected record is halted.
* With X equal to one, the ordinary run halts at the next visit.
  Invert only the first result. Now X is empty at label 0 and all
  future selected records have a low halt bit.

[TwoRayLatch](../../../Rule30/TwoRayLatch.lean) proves both cases.
[TwoRayReturn](../../../Rule30/TwoRayReturn.lean) proves the exact visit times
for this loop and, more generally, a full-record period for every
unchanged source configuration. At Y = 0 the replay gives the
following dates.

| Initial X | Diagnostic change | Result |
| ---: | --- | --- |
| 0 | none | zero loop every 2,097,152 ticks |
| 0 | flip after test 2, counting from 0 | halt at 4,397,240 |
| 1 | none | halt at 1,393,726 |
| 1 | flip after test 0 | zero loop from 1,300,358 |

```
lake build Rule30.TwoRayReturn
python -m unittest discover -s tests -p 'test_two_ray_reply.py'
python -m research two_ray_reply --flip 1
```

The CLI uses the terminating countdown from the short-input example.
The tests cover the two-label loop above, the full launch-row
reconstruction for X and Y, and the timing of both edited and
unmodified copies. The external scan can use unbounded space and
time. In particular the high bit of an arbitrary intervening row
is still insufficient to report halt.
