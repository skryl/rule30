# Generated child data reaches two exact Drum input sites

[The train theorem](../../../Rule30/QueueDialBatonResult.lean) places a
live child bit and its complement at the first two sites where
[Drum](../../penta/drum/README.md) uses them. One ordinary Rule 30 orbit
supports arbitrarily many such deliveries. Flip just the
emitted bit in a diagnostic run and **both later readings reverse**.
There are no assignments on the ordinary run or after the flip.

This is a restricted family with one shared five-state register.
The receiving register is displaced four sites, so the two correct
cells do not yet form the input of a working Drum AND gate.
The construction skips the status tests and does not transport
independent arbitrary children, blanks or markers.

## Exact coordinates

Let m be the length of any fixed Penta payload. Each visit takes
W = 254 + 41m blocks. Block k starts at tick 39k with origin
X = −18k. Choose n ≥ 1. Take either digit prefix `0000` or `1100` and
follow it by n copies of digit zero. Including the blank reserved
for Drum's initial marker gives S = n+5 visits in the first sweep. For every
multiple of five j with 5 ≤ j < S the following hold on that orbit.

| Action | Block k | Tick | Site |
|---|---:|---:|---:|
| Emit child 0, wire 0, off | Wj + 123 | 39k + 7 | X |
| Emit child 0, wire 0, on | Wj + 123 | 39k + 8 | X−1 |
| Receive on | W(S + (3+m)j) + 65 | 39k | X−1 |
| Receive off | W(S + (3+m)j) + 67 | 39k | X−1 |

At each receiving visit the first data gate starts at block 62.
[Drum.logic](../../../Rule30/PentaDrumGate.lean) takes its second input
with the pair swapped, so commands 3 and 5 require on and off in
that order. All four addresses above are independent of the prefix
choice. Here is the result for every eligible j.

| Prefix | Whole emitted on frame | Received pair | Pair after flipping only the emitted on cell |
|---|---|---|---|
| `0000` | `10000` | `10` | `01` |
| `1100` | `00001` | `01` | `10` |

The [general statement](../../../Rule30/QueueDialBatonResult.lean) also
works with other prefixes entering phase 0 or 4, arbitrary
phase-preserving suffixes and any parent index with the stated
clock congruence. The selected parent digit is always zero.

## Physical path

The [installer](../../../Rule30/QueueDialBatonDrum.lean) preloads
the initial sweep. Each visit uses 115 idle rotations in place
of the marker and status processing. These preserve the phase.
Then the original Rail script generates the physical children.
[Source](../../../Rule30/QueueDialBatonSource.lean) proves the full
first child frame and the exchange of phases caused by a
single output flip. The intervening commands are real and can
include arbitrarily many more visits.

On the ordinary [Dwell clock](../../../Rule30/QueueDialBatonClock.lean)
the early input pin stays low. The eight-tick late pins already
provide a more general [paired transfer](../../../Rule30/QueueDialBatonArrival.lean)
for any active child followed by a phase-preserving suffix, with
five consecutive receiving blocks permuted according to the clock.
That preliminary version uses the shorter Cord visit width.

For the early pins a [23-cell instruction](../../../Rule30/QueueDialBatonShunt.lean)
with value 152 replaces a 19-cell instruction. In 13 ticks it maps
phases 0 and 1 to 3, and the other phases to 2. Two ordinary
instructions finish the block, then five high commands complete
the transition. The [western support](../../../Rule30/QueueDialBatonTail.lean)
uses a synchronizing strip of the fixed 12,238-period background.
The east is blank outside a finite patch.

The shifted bank now puts packet bit 3 on the original early
input coordinate. Its five-block cycle gives both required values
whenever the receiving visit starts a multiple of five blocks
from the end of the sweep. This holds automatically for every
selected parent, independently of the payload size.
[Transfer](../../../Rule30/QueueDialBatonTransfer.lean) proves both physical
readings and the diagnostic at their absolute coordinates.

The outstanding problem is to let the register accept the
arriving bit as its next real instruction while preserving other
pending children. The sensitivity of many deliveries to the same
phase is a limitation of this medium.

## Checks

```sh
lake build Rule30.QueueDialBatonResult
make orbit_fast preload_fast
python3 -m research queue_dial_baton
python3 -m research queue_dial_baton 3 6 1
python3 -m unittest discover -s tests -p test_queue_dial_baton.py
```

The [native replay](queue_dial_baton.py) builds the entire initial
cone needed by the final use. It evolves the unedited and edited
rows directly, including the complete interval between emission
and reception. The default case emits at block 1393 and receives
at blocks 5399 and 5401. The second command selects parent 10
in a longer train.
