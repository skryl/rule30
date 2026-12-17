# A written command chooses two remote writes

A [ForwardWall](../wall/README.md) controller toggles Z while keeping
Y. The new Z travels across an arbitrarily long blank interval and
chooses which of A and B to toggle. On any later sweep the changed
site chooses which of C and D to toggle. Each choice preserves the
other member of its pair at the write boundary.

These are literal bits on one ordinary Rule 30 orbit with blank
exteriors. Ray j is the physical site t−j at tick t. The read dates
and the assignment of letters to sites depend on the geometry alone.
No operation depends on an external decision during execution.

[Physical theorems](../../../Rule30/ForwardReach.lean) ·
[One-site comparisons](../../../Rule30/ForwardReachEdit.lean) ·
[Initial compiler](../../../Rule30/ForwardReachBank.lean) ·
[Replay](forward_reach.py)

## Direct example

The command is ray 8. A through D occupy rays 12,840 through 12,843
in order. The controller at the right edge starts with YZ = 10.
At tick 2 its selector cell indicates a write to Z.

| Ticks | Input | Before | After |
| --- | --- | --- | --- |
| 0 to 8 | Controller selects Z | YZ = 10 | YZ = 11 |
| 6,411 to 6,799 | Written Z = 1 selects A | AB = 01 | AB = 11 |
| 6,799 to 7,063 | Written A = 1 selects C | CD = 10 | CD = 00 |

Flip just Z at tick 8 in a comparison run. The loaded AB is still
01, and the first write gives 00 instead of 11. In another comparison
flip just the written A at tick 6,799. The second write gives CD = 11.
Flipping just B at that time leaves CD = 00. The computation in the
table contains no flips imposed from outside.

This example runs two writes in the same sweep for a short direct
replay. The proof also allows any number of the much longer epoch
intervals between the two writes.

## The two choices

A link has an old front f, transmitting site f−29, a blank interval
and a marker at ray d, with d−f at least 12,802. The four following
sites are two ordered pairs AB and CD. Order within a pair depends
on d−f modulo 32. For Q at the transmitting site let X denote the
first changed value.

| Q | First write | X |
| --- | --- | --- |
| 1 | A′ = NOT A, B′ = B | A′ |
| 0 | A′ = A, B′ = NOT B | B′ |

| X | Second write |
| --- | --- |
| 1 | C′ = NOT C, D′ = D |
| 0 | C′ = C, D′ = NOT D |

AB is measured at the load. CD is measured at the first write. The
compiler permits arbitrary independent values at these two boundaries.
[Armed.replace](../../../Rule30/ForwardReachEdit.lean) and
[Armed.relay](../../../Rule30/ForwardReachLink.lean) also
allow substitutions directly at the start of either operation.
[Live.sensitive](../../../Rule30/ForwardReachEdit.lean) carries an edit at
the first write through any later epoch. An edit to X exchanges the
two secondary choices. An edit to its partner has no effect on either
secondary output.

## Why a single bit can travel arbitrarily far

In ray coordinates the forward update is

```text
H(x)[j] = x[j] XOR (x[j−1] OR x[j−2]).
```

While the leading one crosses blanks its front moves two rays per
tick. Write z[k] for the bit k places behind the front. Then

```text
z′[k] = z[k−2] XOR (z[k−1] OR z[k]).
```

Negative indices are zero. The first 4,260 bits have a verified
sixteen-phase cycle. The one-cell seed reaches phase zero at tick
6,400. A 38-cell [controller prefix](../../../Rule30/ForwardReachRoot.lean)
reaches phase zero for Q = 1 or phase four for Q = 0 at the same
tick. Both states of Y work. Starting from either of these settled
fronts and flipping only bit 29 also produces the opposite phase
after 6,400 ticks. The [phase proof](../../../Rule30/ForwardReachWave.lean)
checks each finite entry and then uses induction.

Set h = floor((d−f−1)/2). At tick h the leading one is one or two
rays short of d. The marker has remained one throughout. Changing
only Q has had no effect on the four receiver bits yet. The
[front proof](../../../Rule30/ForwardReachFront.lean) handles arbitrary gaps.

A [32-row schedule](../../../Rule30/ForwardReachTable.lean) supplies the load,
write and second write offsets from h. The latest offset is 2,129,
so all influences fit in the [verified cone](../../../Rule30/ForwardReachCone.lean).
Lean checks each of the two incoming phases for each gap class and
all sixteen input words at both stages. This includes a common AB
load for the two commands. The [link proof](../../../Rule30/ForwardReachLink.lean)
connects these finite checks to arbitrary incoming distances.

## A growing schedule on one orbit

Let R be the largest occupied ray at an epoch. Wait P = 2^(2R+12802)
ticks to the next epoch. The largest occupied ray is now R+2P.
Every original bit below 2R+12,802 has returned. Thus the first new
one beyond R provides a marker d with d ≥ 2R+12,802. The old front at
R is also back, with its transmission bit at R−29. This creates a
new link of increasing length. Every preexisting link is restored
through its last target. Its whole passage therefore occurs again.

The [clock theorem](../../../Rule30/ForwardReachClock.lean) proves the distance
bound, disjointness and restoration. All old links are active on
every subsequent epoch. Their individual dates within each epoch
can differ. For each link the earlier first-write row agrees with the
later one on all four receiver bits. A changed site can be used on
any later sweep even if that site has varied in the meantime.

* [transmitted](../../../Rule30/ForwardReach.lean) starts with just 38 cells.
  The last eight ticks before each positive epoch write Z at the
  actual transmitting ray for the first generated link.
* [machine](../../../Rule30/ForwardReach.lean) adds any finite bank of
  independently programmed links. The first uses the same physical Z
  write. Each further prepared link has its own command and four
  independent data bits. Additional links keep appearing.
* [single_cell](../../../Rule30/ForwardReach.lean) proves unboundedly many
  disjoint links of unbounded length from just one 1. The recurring
  command at their transmitting sites is 1.

## Replay and limits

```sh
lake build Rule30.ForwardReach
make orbit_fast
python3 -m research forward_reach 10110 --native
python3 -m research forward_reach 01010 10101 --extra 13 --native
python3 -m unittest discover -s tests -p test_forward_reach.py
g++ -std=c++17 -O3 -march=native tests/native/forward_reach_replay.cpp -o /tmp/reach
/tmp/reach
```

Each five-bit argument is QABCD. The finite demonstration prepares
an eight-tick preimage so the old controller write can be seen
directly before launch. The inverse is used only to prepare a finite
initial patch. The independent C++ replay checks 2,048 direct
passages across all 32 gap classes, both values of Y and Q and
all sixteen raw receiver words. The large growing dates are covered
by the Lean proof.

**Remaining gap.** The same channel replays the same operation on
each epoch. The newly generated fronts share a phase. Although the
just-written value controls another pair, the proof gives no feedback
from that second pair into the command of a subsequent generated
link. Unbounded independent instruction selection and Turing
universality remain open.
