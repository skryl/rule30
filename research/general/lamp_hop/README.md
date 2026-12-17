# Three returns from newly occupied storage

Start the [Quick clock](../../quick/clock/README.md) with its empty
input. Sites 1 and 2 are one. Every site farther east is zero. On
one unedited orbit a command at site 5 reaches a new site. What is
written there controls another command back at site 5. The returning
command launches the next trip.

The [chain theorem](../../../Rule30/LampHopResult.lean) covers three
successive trips. Each destination was **beyond the rightmost one**
when its command left the receiver. The dates below identify events
in the proof and replay. They supply no input to the automaton.

| Command tick | Rightmost one | Distant site | Distant write tick | Return tick at site 5 | Returned bit |
| --- | --- | --- | --- | --- | --- |
| 9 | 11 | 53 | 57 | 277 | 1 |
| 277 | 279 | 394 | 666 | 2,289 | 1 |
| 2,289 | 2,291 | 2,293 | 4,577 | 14,769 | 0 |

Each launch changes site 5 from zero to one. Each distant site changes
from zero to one at the indicated tick. The final return changes site
5 from one to zero. All four command rows satisfy the same
[stationary enable test](../lamp_miss/README.md), which reads fourteen
other cells. During the full run the clock also accepts many other
commands.

## Is the distant write necessary?

Two separate choices on each comparison copy distinguish a transmitted
bit from a coincident reading.

1. Keep the real one at launch or put back the preceding zero at
   site 5. At every intervening tick, the rightmost difference
   between these two histories advances exactly one site east.
   It reaches the distant site at the listed write tick. The distant
   cell then holds the launch bit.
2. On that row keep the received bit or change only that distant
   site. Let Rule 30 run again. In **all four cases** the receiver
   accepts on the listed return tick. The command depends only on
   the bit left at the distant site. For the first two trips the
   value returns unchanged. For the third it returns complemented.

The [outward path](../../../Rule30/LampHopFront.lean) follows from
the XOR with the western neighbor in Rule 30. The
[return proof](../../../Rule30/LampHopPath.lean) verifies the
interventions on full rows. It makes no assumption about a single
unbranched signal on the way back.

## A distant write prevents an alarm

In the third trip, the receiver takes the new command at 14,769.
The next gate is high at 14,775 and both register copies are one
at 14,776 for all four choices. The instruction starts at 14,777.
Watch the fixed output at sites 0 through 2.

| Site 5 at 2,289 | Site 2,293 receives | Value left there at 4,577 | Site 5 at 14,769 | Gate at 14,783 | Next instruction |
| --- | --- | --- | --- | --- | --- |
| 1 | 1 | 1 | 0 | `001` | 14,785 |
| 1 | 1 | 0 | 1 | `000` | 14,793 |
| 0 | 0 | 0 | 1 | `000` | 14,793 |
| 0 | 0 | 1 | 0 | `001` | 14,785 |

The first row is the unedited computation. Restoring only the old
zero at the remote site causes an alarm and delays the next start.
Changing just the launch has the same effect. Keeping the changed
launch and restoring the real distant one cancels it.

The three trips join on the unedited orbit. Each comparison starts
from that orbit at its own launch. The comparisons of different
trips need not compose. For example, changing only the launch at
tick 9 still yields an accepted command at 277, but the resulting
history fails the enable test at 2,289. This warning is a replay
result. No theorem here guarantees an unbounded sequence of returns,
an independently addressed memory or a selective halting alarm.

## Verify

```sh
python -m research.general.lamp_hop.lamp_hop --backend python
python -m unittest tests.python.general.test_lamp_hop -v
lake build Rule30.LampHopResult
```

The replay follows ordinary cells, including the western clock,
on the complete finite cones of the observations. The separate
[Lean certificate](../../../Rule30/LampHopData.lean) checks the
packed dynamics in the kernel and uses the boundary invariant to
justify the physical tests.
