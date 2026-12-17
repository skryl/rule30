# When an extra Bobbin program must become periodic

Can the [counter](../counter/README.md) clock or the
[short Rotor](../rotor/README.md) supply a reusable
controller? One way to preserve the clock is to insert a word of
additional highs, keeping the cursor unchanged at the end of the
insertion. **If each productive high in the insertion also sees its
entry cursor, the complete FIFO must become periodic.** This holds
for every finite inserted word and every cut, including cuts inside
a plate. The cut can move as the program runs.

| Clock in the residue FIFO | Number of sweeps to check | Equal whole states | Period after that |
|---|---:|---|---:|
| Any finite array of counters, including the clock alone | 2,512 | Sweeps 2,508 and 2,512 | Divides 4 sweeps |
| Rotor, starting at the cut from command 136 | 238 | Sweeps 231 and 238 | Divides 7 sweeps |

These are bounds for the actual five-rule residue FIFO. They are
independent of the initial length of the inserted program, the
counter values and the number of counters. Every later sweep repeats
from the same complete state by determinism. At the next binary sweep
boundary both the raw queue and the command phase also agree.

## Exact restriction

On a sweep let p be the write position on entry to the inserted
region. Read the region in order. Residue 3 emits no highs and
advances the cursor by one modulo five. Every other residue emits
one or two highs. The theorem assumes the following on **every
sweep up to the given bound**, following the descendants of the
insertion.

* Each productive digit sees p when it writes.
* The final cursor is p too.

Equivalently, each run of consecutive threes in the region has length
divisible by five. There can be arbitrarily many such runs, including
at the beginning and end. For example a run of five threes between
two data blocks satisfies this condition for that sweep. A single
three followed by a productive digit and four more threes restores
the final position but violates the first condition.

An unbounded controller in this setting must change the outgoing
cursor or use a shifted phase at a productive digit within the stated
window. The theorem leaves both possibilities open. It also leaves
open changes to the clock itself or interactions between regions.
The [scheduled exit](../exit/README.md) uses a changed
phase and spends its program.

## Why length alone does not help

Take a full period of the unmodified carrier, four sweeps in Gear or
seven in Rotor. For each prefix of the carrier follow the length of
its descendants after that period. The resulting map on cut positions
is nondecreasing. The complete carrier returns and earlier input
prefixes remain earlier output prefixes. Iterating the map therefore
reaches a stationary cut. [LocalSettle](../../../Rule30/ForwardLoomBobbinLocalSettle.lean)
proves this in at most as many periods as the carrier has highs.
When returning blocks are joined, each cut stays within its original
block. [LocalBlock](../../../Rule30/ForwardLoomBobbinLocalBlock.lean) keeps
the largest bound of the component blocks. The longest Gear plate
has 624 highs. A pulse bank consists of individual one-high blocks.
The short Rotor has 30 highs.

At a stationary cut the incoming phase sequence repeats each period.
Each productive high writes at this prescribed position. Its
descendants can therefore be computed separately for the entire
window. For an individual lineage the check even allows a different
entering cursor on each sweep, since a run of threes can cross a
lineage boundary. For all five possible starting residues, either
some sweep becomes impossible under the restriction, or the
descendants after three and four periods are identical.

[Local](../../../Rule30/ForwardLoomBobbinLocal.lean) proves the passage from
this individual test to arbitrary words. [LocalCheck](../../../Rule30/ForwardLoomBobbinLocalCheck.lean)
checks every stationary cut in the kernel. [LocalReturn](../../../Rule30/ForwardLoomBobbinLocalReturn.lean)
combines the two arguments. [LocalClocks](../../../Rule30/ForwardLoomBobbinLocalClocks.lean)
identifies the actual counter pages and proves `Local.counter` and
`Local.rotor` in namespace `Rule30.ForwardLoom.Bobbin.Fifo.Gear`.

## A shorter test for small phase changes

Suppose an inserted region restores each entering cursor and contains
fewer than five threes at every sweep. The only possible number of
threes is then zero. Check one high at a time, retaining a digit only
if all its children also pass the remaining sweeps.

* At every cut in every Gear plate, ten sweeps leave at most one
  possible initial residue. The whole word must consist of copies
  of that digit, which is 0, 1 or 2. If the restriction persists,
  the length stays constant forever, even as the cut moves.
* At every cut in any of the seven Rotor stages, eight sweeps force
  the inserted region to be empty.

See [NeutralGear](../../../Rule30/ForwardLoomBobbinNeutralGear.lean) and
[NeutralRotor](../../../Rule30/ForwardLoomBobbinNeutralRotor.lean).

## Replay

```sh
python3 -m research forward_loom_bobbin_neutral
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_neutral.py'
lake build Rule30.ForwardLoomBobbinLocalClocks Rule30.ForwardLoomBobbinNeutralGear
```

The replay examines 2,462 cuts across all Gear plates and 217 across
all Rotor stages, counting both ends of each word. It finds that
the longest actual motion to a stationary cut is 41 periods for a
Gear plate and 3 for Rotor. The formal bounds above use the more
general monotonicity argument.
