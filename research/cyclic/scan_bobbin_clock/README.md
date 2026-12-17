# A single generated bit controls a perpetual Bobbin orbit

In the fixed five-rule [Bobbin](../../forward_loom_bobbin/fifo/README.md) source,
an arbitrary Boolean formula can choose between two outcomes.

- On true, a queue containing both deletion and double-birth commands keeps
  circulating. Beginning 1,800 commands after the generated queue is
  ready, the entire binary queue repeats every 850 commands.
- On false, the first empty queue occurs exactly 3,620 commands after
  the generated queue is ready.

The 1,800-cell generated words differ at **only index 64**, counting
from zero, and both start at rule phase zero. Changing that one cell in
the generated queue reverses the verdict. Neither evaluation makes any
changes during execution. This is a source-level result. The active
branch recirculates a family of fixed words, with no claim of universal
computation or a Rule 30 implementation.

## Exactly one marked position per computed bit

The [circuit compiler](../scan_bobbin_circuit/README.md) already yields
the right ordered FIFO of one positions. There is a stronger statement
at the same boundary, before any of these outputs are read.

For a generated target of m bits, the raw queue has exactly
15m + (m mod 5) cells. Bit i appears at

```
15i + ((i+2) mod 5) + 3
```

and all other cells are zero. In the last sweep, false consumes fifteen
residue-3 parents, producing fifteen zeros. True consumes ten residue-3
parents and one residue-2 parent. The latter contributes a five-bit word
with just one high. The resulting width is again fifteen. The trailing
zeros advance the cursor to m modulo five. The initial rule phase of
this queue is zero for every assignment, though its arrival time can vary.

[Literal](../../../Rule30/CyclicScanBobbinCircuitLiteral.lean) proves
`Circuit.written` and `Circuit.fromLaunch`.
[Contact](../../../Rule30/CyclicScanBobbinCircuitContact.lean) proves
`Circuit.marked`, isolating a single literal change with an identical
prefix and suffix. It also proves full continuation and exhaustion
equivalence from the marked representation.

## An active return with varying lengths

For any number n of rings, take the following residue strings at q = 0.

```
Ring   434242014013121010342403412123342342133413
Tip    4342420140131210103424034121
```

The queue starts with n copies of Ring and one Tip. Each ring always
contains 42 ones, including ten deletions and ten double births. Each
ring returns the cursor to its entry value. The tip changes it. The
next raw queue has length 170n plus the tip contribution below.

| Sweep modulo 7 | Cursor entering | Tip contribution in cells |
|---:|---:|---:|
| 0 | 0 | 124 |
| 1 | 4 | 123 |
| 2 | 2 | 114 |
| 3 | 1 | 126 |
| 4 | 2 | 126 |
| 5 | 3 | 119 |
| 6 | 2 | 118 |

After seven sweeps every residue is restored. A finite initial binary
seed consists of two zeros followed by the children of the last
phase's rings and tip. From the first complete sweep onward it returns
at **every command** with lag 1190n+850. This follows from the equal
queues and equal rule phases at the two boundaries.

At n = 0, removing the first high, at index 4 in the 120-cell seed,
deletes just the first 4 in Tip. The modified run has no ones after
29 sweeps. In marked form the last remaining cell is a zero at command
3,619. The next command exhausts the queue. The corresponding marked
index is 15×4+4 = 64.

## Raw replay

`python3 -m research cyclic_scan_bobbin_clock` checks the direct input bit,
including the reverse edit. The board has 117,000 input cells and both
assignments reach the marked word at command 172,200. The script also
checks four laps at ring counts 0, 1 and 12.

`python3 -m research cyclic_scan_bobbin_clock --gated` computes AND first. The
same 14,055,400-cell board layout serves all assignments, with copied
input bits and constants alone. The replay reads and writes one command
at a time using the unmodified source table. The last column changes
only the generated marker.

| Inputs | Marked word ready | Cell 64 | Natural result | After toggle |
|---|---:|---:|---|---|
| 00 | 19,762,800 | 0 | Drain +3,620 | Repeat |
| 01 | 19,762,900 | 0 | Drain +3,620 | Repeat |
| 10 | 19,762,600 | 0 | Drain +3,620 | Repeat |
| 11 | 19,762,800 | 1 | Repeat | Drain +3,620 |

`python3 -B -m unittest discover -s tests -p test_cyclic_scan_bobbin_clock.py`
also checks every marked binary target through length seven.

## Proofs

All names below are under `Rule30.ForwardLoom.Bobbin.Fifo.Clock42`.

- [Core](../../../Rule30/CyclicScanBobbinClockCore.lean) and
  [Orbit](../../../Rule30/CyclicScanBobbinClockOrbit.lean) prove `moves`,
  `complete`, `advanced`, `lap` and `forever` for arbitrary n.
- [Cut](../../../Rule30/CyclicScanBobbinClockCut.lean) proves `empty` and
  `exhaustion` for the one-bit variant.
- [Logic](../../../Rule30/CyclicScanBobbinClockLogic.lean) proves `active`,
  `gone`, `verdict` and `intervention` for any input formula.
- [Exact](../../../Rule30/CyclicScanBobbinClockExact.lean) proves
  `rawPeriod`, `live`, `timed` and `generated`.
  [Timing](../../../Rule30/CyclicScanBobbinCircuitTiming.lean) gives the
  general `Circuit.consumed` command-count identity.
