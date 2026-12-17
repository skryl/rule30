# A single turn at the first HALT

`Rule30.TwoReachFirstGlobalMachine` gives **one command schedule and
one observation schedule for all ordinary two-counter tables, starts
and inputs**. The initial row depends on the instance, with a computable
infinite left ray and a blank right exterior. No horizon is supplied
to the row. After initialization Rule 30 runs without resets. At each
scheduled sample the packet is 4 until a single turn to 0 if HALT is
reached. The sampled bit is low exactly from then on.

This is a moving observation with an infinite input ray. It leaves
open a finite intervention on a fixed periodic background and a
stationary all-tick detector for an unbounded computation. A separate
stationary theorem handles every finite cut.

## First-HALT batches

Start from the [compatible prefix pool](../pool/README.md). At depth h,
exclude waits and require the proposed final label to admit HALT
consistently with its prior edge checks. This is a local test of
syntactic compatibility. The actual terminal instruction remains a
live input. The generator only knows the label count, initial label
and depth. Each candidate still checks its table flags, the strongest
upper and lower thresholds for each register, and the terminal flag.

* `First.batch_eval` proves a batch passes iff the first halt is
  exactly at h. Distinct depths cannot both pass.
* `First.cumulative` bounds the **sum** of the batch sizes from 0
  through H by the size of the single original pool at H. Extend a
  candidate by WAITs at its terminal label, then recover the prefix
  by stopping at the first WAIT. This injects into the original pool.
* `First.script_ok` compiles each compact conjunction into a five-cycle
  on success and identity on failure. The disjoint sum is concatenation,
  with no inverse script between batches. `First.absorbing` proves
  every later complete clause acts by identity after a success.

Two high commands form an identity marker at each stage. Even an empty
stage therefore has a later physical observation. Intermediate pin
states are free to vary. The persistence statements concern clause
and stage boundaries.

## Dense row and a physical polarity switch

`First.Dense.row` accepts any infinite command stream. The band at
sites −57(k+1) through −57k−1 uses only the first k+1 commands through
the inverse tape loader. Extending a prefix never changes its previous
bands. The construction can mix those commands in an initial cell.
At tick 39k, the individual command is present at site −18k−1.
`Dense.visit` recovers the complete unread ray as well as the packet.
`Dense.changed` proves the exact effect of toggling that one cell
on every subsequent packet.

Let N be the number of commands through a stage. Read bit 5 at
tick 39N, site 5−18N. In packet 4 this bit is 1 and in packet 0 it
is 0. Flip the second high command of the marker, 39 ticks before
the read. The two-high identity becomes a high followed by a low.

| Condition | Normal packet | Edited packet | Normal / edited bit 5 |
|---|---:|---:|---:|
| No successful clause yet | 4 | 0 | 1 / 0 |
| Success was before the edit | 0 | 3 | 0 / 1 |
| First success occurs later | 0 | 1 | 0 / 1 |

`Flow.persistent_flip` proves one such intervention reverses every
answer starting at the chosen stage, on the original schedule. This
also works when HALT occurs strictly later. It changes the reported
polarity while preserving the future command stream.

## Cost and global schedule

For M labels put `m=M−1`, `P=(2M²+2M+1)^M` and
`U=13·4^(floor(log₂(2M+5))+1)`. With entry label and dimension fixed,
`First.Machine.resources` bounds the number of physical ticks to
observe time H by

    39 (P (H+1)(H+2) U / 2 + 2(H+1)).

For the common schedule let

    C(m)      = M P 4U
    stride(m) = 2^(m+1) (C(m)+1)
    release(m,h) = (h+1) stride(m).

Global stage t processes release D=t+1. For every dimension due at
D it includes all entry labels at the appropriate depth. One extra
literal gates each clause by the actual dimension and entry. For a
fixed instance at most one clause in the entire sequence turns the
packet. A larger table dimension gets less frequent releases.

`Global.bill_bound` proves that dimension m contributes at most
D²/2^(m+1) pins through D. Summing gives `Global.size`, at most
D²+2D commands including the markers. `Global.time` bounds the raw
dense observation by 39(D²+2D) ticks. This is quadratic in source
horizon for each fixed table size, with a large size-dependent
coefficient. The bounds count the physical execution after
initialization. They do not bound the host cost of expanding a cell
of the infinite row.

`Global.bounded` gives the exact answer through h at global stage
`release(m,h)−1`. `Global.halts` and `Global.stable` characterize
source halting by any low observation and by eventual permanent low
observations. `Global.intervened` reverses all later answers with
one physical edit.

Two variants make the tradeoffs explicit.

* `Flow.projected`, `Flow.literal`, `Global.separated` use the
  separated clock. Each initial site is a constant or a signed copy
  of a single pin, at the cost of much larger physical intervals.
* `Global.pulse` and `Global.finite_time` close a chosen prefix on
  the fixed 137-site detector. It fires exactly at its unique date
  for a positive answer and stays silent otherwise. The installation
  in this variant depends on the chosen cut.

## Verification

```sh
lake build Rule30.TwoReachFirstGlobalMachine
python3 -m unittest discover -s tests -p test_two_reach_first.py
```

The physical replay uses only the finite light cone of the dense
infinite row. For DECJZ X with positive exit to itself and zero exit
to HALT, starting at X=0, all 796 raw command cells through H=2 were
recovered. An intervention at tick 429 and site −199 precedes the
source HALT and flips all three observed answers.

```python
from research.double.live_grid.double_live_grid import Instruction
from research.two_reach.first.two_reach_first import schedule, issue, replay

p = Instruction("decX", 0, 1), Instruction("halt")
pins, stops = schedule(2, 0, 2)
assert stops == (12, 364, 796)
w = issue(pins, p, 0, 99)
for switch, packets in ((None, (4, 0, 0)), (0, (0, 1, 1)), (1, (4, 3, 3))):
    trace = replay(w, stops, switch)
    assert trace.commands == w
    assert tuple(trace.states[i] for i in stops) == packets
```
