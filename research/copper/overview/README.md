# A physical bit at the first Siren write

[The Siren compiler](../../compass/siren/README.md) appends `0110` when it first
reads a one in the marked slot. The same slot on zero appends nothing.
At a common delay **after each respective append completion**, a single
Rule 30 cell distinguishes those outcomes. On the marked branch a
diagnostic change to that cell travels west at speed one for an
arbitrarily long prescribed distance. The location and delay still
depend on the queue. A fixed alarm remains open.

## Where the rows differ

Use the same Queue panel, post-pop rank `j` and survivor `u`. Let
`k = j + 3 length(u)`. The flag and ordinary rows differ at this
rank and agree on every ray strictly to its east.

| Other output | Rank of rightmost difference |
| --- | --- |
| Empty, including zero in the marked slot | k + 2 |
| Ordinary encoded word starting with zero | k + 4 |
| Ordinary encoded word starting with one | k + 1 |

These are the first different binary digits of the respective launch
ages. Rule 30 preserves each rightmost difference at every ordinary
tick, in coordinates moving right at speed one. The last two cases
compare possible ordinary productions across slots. The marked slot
itself offers only the first alternative.

There is also a common rank test for every output. At the first
later clearance of rank `k+4`, the flag touches `k+6`, and every
ordinary output touches `k+4`. The waits can differ. See
[Return](../../../Rule30/CopperReturn.lean) and [Edge](../../../Rule30/CopperEdge.lean).

## A common delay

For any nonnegative `m`, wait this many panel periods after completion.

```text
D = 2^(k+12+m) − launch(j, u ++ 0110)
```

The flag now touches rank `k+12+m`. The ordinary control touches
exactly the rank in the table. At its ray `r` the marked bit is zero
and the ordinary bit is one. Both rows have a one at `q.source` and
only zeros strictly between `r` and that source. Write `d = q.source − r`.
A stationary cell at `q.source − floor(d/2)` relative to this instant
has identical histories through the tick before `ceil(d/2)`. At that
tick it gives one on the marked branch and zero on the control.
A left-moving `01` pair survives to tick `floor(d/2)` exactly on the
marked branch.

On the flag run the interval west of `r` is clear up to a one at
distance `g ≥ m+8`. At time `i` with `2i < g` the cell at `r−i` stays
zero. In a **separate experiment** flipping just the tested bit at
time zero makes every such reading one. The natural ordinary branch
can have other data west of the decision bit, so its whole westbound
trace need not reproduce this intervention.

[Front](../../../Rule30/CopperFront.lean), [Channel](../../../Rule30/CopperChannel.lean)
and [Column](../../../Rule30/CopperColumn.lean) prove the raw propagation laws.
[Sync](../../../Rule30/CopperSync.lean) and [Veto](../../../Rule30/CopperVeto.lean)
specialize them to the two outputs. [Actual](../../../Rule30/CopperActual.lean)
compares both head bits under one fixed program and proves absolute
site and time formulas from a real first marked source read.

## Independent finite replay

```sh
lake build Rule30.CopperActual
make orbit_fast
python3 -m research copper
python3 -m unittest discover -s tests -p test_copper.py
```

The compact storage panel has seed `11` at sites 0 and 1 on zero
backgrounds, period 32, `j=0`, empty survivor and `m=0`. This exercises
the storage equations without a compiled program header. At delay
1,611 strobes the empty and flagged rows occur at ticks 51,585 and
131,073 respectively. At the test tick `t`, read site `t−16`. Seven ticks
later site `t−9` returns the complement. The AVX-512 replay gives
`11000000101100` westbound for the empty output and fourteen zeros
for the flag. After the diagnostic flip at tick 131,073 the next
thirteen westbound readings are ones.

## Gap to a receiver

The delay uses the rank, surviving word and end of the selected
operation. It does not give equal elapsed time since the pop began.
Advancing either head through its own pop yields the same post-pop
deck when the survivor agrees. A physical receiver still needs a way
to qualify the correct writes, suppress all other flights at every
ordinary tick and deliver the result to a fixed site.
