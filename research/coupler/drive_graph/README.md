# One-column test for indefinite reload

The [half-line problem](../drive/README.md) can be checked one site
at a time. Each additional site is the same graph operation. This
provides a target for proving an unbounded family or excluding it.

The initial graph has 22 vertices, one per phase. The last known
bit at phase `t` is bit `t` of `0x3dc7fe`. An edge to the next
phase is labelled by the bit at the first unknown site. The label
must be zero at phase zero and is free otherwise. To test a
particular repeated time word instead, require its label at every
phase.

## Adding a column

For every vertex `v` and bit `b`, the new vertex `(v,b)`
has last bit `b`. The following transition is permitted precisely
when the old edge exists and the local Rule 30 equation holds.

```text
old edge       v  --b-->  w
new edge    (v,b) --c--> (w, Rule30(last(v), b, c))
```

A labelled cycle proposes a sequence of bits at the next unverified
eastern site. [Lean proves](../../../Rule30/CouplerDriveRoot.lean) that
a genuine indefinitely reloading row exists exactly when **every**
level admits a walk of infinite length. Each graph is finite,
so this is equivalent to containing a directed cycle. The cycles
at different levels need not agree. A [compactness proof](../../../Rule30/CouplerDriveLimit.lean)
takes a common limit of their surviving initial prefixes.

[Bounds](../../../Rule30/CouplerDriveBound.lean) give a second interpretation.
Level `n` has at most `22 × 2ⁿ` states. If that level fails,
every loaded row produces a high input before sample `2ⁿ`.
A high ends this reload guarantee. It need not report a halt.

## What would settle the test

* A negative certificate can delete edges using a nonincreasing
  rank that strictly decreases on deleted edges. Every infinite
  walk eventually has constant rank.
* A positive certificate can supply a family of graphs with
  infinite walks, each mapping to the one-column extension of
  its predecessor. [Transport](../../../Rule30/CouplerDriveRank.lean)
  only has to preserve edges and last bits after the rank levels off.
* Equivalently, one can supply [finite patches](../../../Rule30/CouplerDriveResult.lean)
  supporting every requested number of consecutive low samples.
  A limit row may have a nonperiodic eastern tail.

[The 198-cell chart](../../../Rule30/CouplerDriveExample.lean) verifies all
levels through 188 for the unrestricted test and for repeated time
word `0x297054`. Ten program cells precede the growing strip.
The remaining task is to establish a certificate for all widths
or exhibit a failed level. A quiet drive alone would still require
a live input from the queue.
