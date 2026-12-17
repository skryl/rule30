# One break with an infinite past

The [question of arbitrary delay](../free_boundary/README.md)
can be turned around. Take a snapshot every eleven ticks.
Call a row ready if the prescribed west through site 20 is
present. Its eastern continuation is unrestricted.

**Every first-break date 32 + 11k is possible if and only if
there is one Rule 30 history that is ready at every snapshot
back to the infinite past and leaves that set at the very next
snapshot.** Neither side has yet been established.

The reverse search requires only two terminal operands, 39 or
125. The preceding snapshots must have one of the nineteen
misses in [Wave](../free_wave/README.md).

## What counts as a history

Number the rows backwards, with r[0] just before departure.
Each r[k+1] must evolve to r[k] after eleven Rule 30 updates.
This equality is on the whole infinite row. Every r[k] has
the ready west. Eleven steps after r[0] that west has changed.

By [return_iff](../../../Rule30/QuickStopFreeSpanExit.lean), a ready row
returns to readiness exactly on an unsuccessful trial. With a
preceding miss the final response can only be fast. The first
report at site 3 therefore comes 32 ticks after r[0]. Starting
instead from r[k] gives a report at 11k+32. The proof cuts each
r[k] to 11k+5 input bits and puts them between the standard
periodic backgrounds. No infinite past has to be installed to
run one of these examples.

## How unrelated finite runs would give a single history

Arbitrarily late breaks supply successful snapshots with
arbitrarily long pasts. They need not even agree on the value at
site 21. Choose a bit there that still permits arbitrarily long
pasts, then choose a bit at site 22 the same way and continue.
The limit gives a successful row that can be approximated to any
precision by rows with arbitrarily long pasts.

Do this again one snapshot back. While increasing the required
past length, require the successor to agree with the chosen row
on a growing prefix. The limit predecessor has exactly the
required successor by the finite speed of Rule 30. It retains
the approximation property, so the procedure continues forever.

This is a compactness proof. It does not give an algorithm for
choosing the infinitely extendible branch. A loop of finitely many
complete ready rows cannot solve the problem. For i < j, the
two rows r[i] and r[j] must already differ among the first
11i+5 adjustable bits, since otherwise their first breaks would
be simultaneous.

* [Depth](../../../Rule30/QuickStopFreeSpanDepth.lean) proves exact predecessor existence.
* [History](../../../Rule30/QuickStopFreeSpanHistory.lean) proves the equivalence
  with a backwards sequence, finite extraction and distinctness.
* [Exit](../../../Rule30/QuickStopFreeSpanExit.lean) removes the need for
  explicit delay tests and restricts the possible operands.

```sh
lake build Rule30.QuickStopFreeSpanExit
```
