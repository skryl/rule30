# Split on two changed cells

A binary cyclic tag program deletes one bit for each command. If that
bit is high it appends the command's word. It advances around a ring
of 36 commands. A high head at phase 15 counts as a halt.

Take the [Split table and literal initial tapes](../../compass_bell/crest_split/README.md).
After a variable number of passes through the queue, the program
reports exactly when `m < n`. Otherwise its tail doubles from pass to
pass and the program never reports. The height and operands have
no fixed upper bound.

The [Rule 30 installer](../../../Rule30/WatchHeadCanalSplit.lean) reads three
projections of the raw tape and changes only two cells on an intact
period-533 background. For a displacement K depending only on h the
sites are

    533 (K + n) + 55
    533 (K + m) + 61

Each formula uses just one operand. The installer never tests the
comparison and never runs a tape pass. The
[physical comparator](../compare/README.md) sends a pulse
west or locks. The **first 01 at sites 0 and 1**, monitored at all
ordinary ticks starting at zero, is at A = 206 + 1677 (K + m) on a
positive run. It never happens on a negative run.

## What does a single site tell us?

For every live visit to phase 15, site 2 holds the actual head one
tick before the corresponding observation. Sites 0,1 are then 00.
The next step produces 0 followed by that head. Setting just site 2
in a diagnostic run can produce either next result. The proof makes
no claim about the later source semantics of a diagnostic run.
An ordinary run evolves without edits.

The [command correspondence](../../../Rule30/WatchHeadCanalSplitClock.lean)
uses an external schedule. Let k be the program's candidate command
index, obtained from the lengths of earlier passes. The corresponding
Rule 30 ticks are

    0                       for j = 0
    13 j + 11               for 0 < j < k
    A + 13 (j − k)          for j ≥ k

The positive jump to A gives the physical pulse time to travel.
The schedule certifies which source step a row represents. The
detector runs independently of k and A.

For example, h = 1, m = 0, n = 1 gives K = 3. Five phase-15
visits see zero. At tick 5236 site 2 carries a one for command
195, and the detector fires at 5237. A tie with m = n = 0 uses
the same candidate tick and stays quiet forever.

## Reproduce

```sh
python -m research watch_head_canal_split 1 0 1
python -m research watch_head_canal_split 1 0 0
python -m unittest discover -s tests -p test_watch_head_canal_split.py
lake build Rule30.WatchHeadCanalSplitSimulation
```

The replay evolves Rule 30 and separately runs the literal queue to
cross-check all live monitored heads within the test. Lean proves
[head equality and intervention](../../../Rule30/WatchHeadCanalSplitHead.lean)
and a [positive-duration simulation](../../../Rule30/WatchHeadCanalSplitSimulation.lean)
for every valid tape. Each complete live row determines a unique
source configuration. No finite-window decoder of the full queue
is supplied. The answer language is nonregular on the literal input
family, but its answer reduces to comparing two counts. The proof
does not implement general queue updates in Rule 30 or establish
universality.
