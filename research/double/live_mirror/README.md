# One Rule 30 column for bounded two-counter runs

[Column.bounded](../../../Rule30/DoubleLiveRouteMirrorColumn.lean) applies to
every finite ordinary two-counter table, both arbitrary inputs and any
finite instruction horizon H. The observer receives only the number of
labels M and the trace of **site 1**. It reconstructs every reached
label, both zero tests, the chosen edge, the halt status and the end of
the installation. The starting label is in the row. The observer uses
the same rule for all H and does not receive instructions or inputs.

The [Grid](../live_grid/README.md) layout needed H to determine its return
delays. This layout pays for in-band timing with extra clock space and
a timer that can count an entire inter-packet interval. Installation
still needs H. The result concerns sampled halting on finite prefixes.
Unselected packets can emit the halt signal too.

## Timing from the trace

Use Grid packets of P = 4+7·bitlength(M) slots, 64 ticks per slot.
In each slot, phases 58, 60 and 61 at site 1 give B, B XOR C and
B AND C. Read the two positivity flags, halt, label and six gated
successor words from AND phases. The physical 67-site halt word at
+187 and the single-site halt bit at +189 agree at visits. Use XOR
and the B reading to recover C for the clock flags.

Write W = 2H+1, L = M·W². A layer lasts 6L packets. With displacement
indices i,j measured from centre (H,H) and label q, let
R = M·(W·i+j)+q. Each data packet appears twice. Its first copy is at
index 2R on even layers and 2(L−1−R) on odd layers. The seed starts
with the specified label at the centre of layer zero. The remaining
4L packets of each layer carry six clock markers, the layer orientation
and the final-layer flag.

* Read the chosen move. Its displacement contribution D is MW, M,
  −MW, 0, −M or 0 according to the six Grid edges. A halt stays put.
* Scan packet boundaries forward to its first marker. This is a
  low B at slot zero and a high B at slot 1 plus the edge number.
  No data packet qualifies. The marker sits at 4L−1−D on even layers
  and 4L−1+D on odd layers. C in slots 0 and 1 says whether this is
  a reversed layer and whether to finish.
* Suppose the marker took k packet intervals to reach and the
  successor label is r. On an even layer wait k+2(q−r) more intervals,
  on an odd layer k+2(r−q). Both are strictly positive at a nonfinal
  visit. Only the measured interval and finite label correction enter
  this rule. Reading the marker itself occupies the first interval
  of this second wait.

[The timing identity](../../../Rule30/DoubleLiveRouteMirrorClock.lean) follows
by substituting R+D+r−q into the next reflected index. The dependence
on R cancels in the midpoint. The [first-hit proof](../../../Rule30/DoubleLiveRouteMirrorFirst.lean)
excludes early markers and establishes strict forward progress.
[Visit.orbit](../../../Rule30/DoubleLiveRouteMirror.lean) places all selected rows
on the same unedited orbit. The installer supplies all possible moves,
raw input thresholds and geometric clock signals independently of the
execution. As in Grid, there are O(M·(H+1)³) packets.

## Checks

```sh
lake build Rule30.DoubleLiveRouteMirrorColumn
python3 -m unittest discover -s tests -p test_double_live_mirror.py
python3 -m research double_live_mirror 0
python3 -m research double_live_mirror 1
```

The example loops on DEC X while positive, then jumps to a halt.
With horizon 1, X = 0 selects the halt packet at tick 124416.
X = 1 selects DEC X again at tick 140544 and reports zero there.
The Python simulator batches the required site-1 trace in one cone.
Its sample limit bounds the simulation work. The observer terminates
on the physical final marker. A separate arithmetic check covers
longer paths through all six moves.
