# Two alarms on the same Rule 30 orbit

On the [QueueVeto input family](../veto_fixed/README.md), one fixed
pattern reports the earlier phase-four mark. A second fixed pattern
reports true queue exhaustion. Both are read at **site −850**, at
every tick, without a supplied phase. On a live branch, changing a
single generated one at an arbitrarily late renewal causes the empty
alarm to fire four returns later.

## Inputs and outcomes

Use appendants **1, 0, 00100, ε, ε**. The initial tape is

```text
01000 01000 01000 (00000)^r a1000 (00000)^s b0100
```

Write N = 5(r+s+5), D = N+5 and P = 69,537. At fixed r,s the four
assignments differ only at x = 36 and x = 38 in the entire initial
row. They share the complete western script. After the 78-tick
startup, the stationary register returns every P ticks. At tick
Pk + 67,065, site 1184 is the actual head of turn k, with zero on
an empty queue.

| a,b | Tape at D | First empty turn | Mark alarm turns | Empty alarm turns |
| --- | --- | --- | --- | --- |
| 00 | 0100 | D+5 | None | D+6+5j |
| 01 | 00100 | Never | D+5j | None |
| 10 | 00100 | Never | None | None |
| 11 | 100100 | D+8 | None | D+11+5j |

Here j ranges over all nonnegative integers. The physical alarm
starts for a turn k occur at **Pk + 1043**. Each pattern is a
67,719-sample temporal word, or equivalently a 68,086-cell spatial
pattern at sites −68,568 through −483. Exactness includes startup,
all interleaving ticks, and all later renewals. In particular 10
gives genuine infinite silence on both tests.

[Two simulations](../../../Rule30/TagRelayTwinRun.lean) include the literal
startup in their respective relations to this same row. The true
empty detector starts no later than four turns after the source
halts. The marked detector first starts one turn after the mark.

## Why two changed controls matter

The [previous installation](../veto/README.md) gives identical
entire histories at −850 on 00 and 10, despite different halting
outcomes. [Twin.obstruction](../../../Rule30/TagRelayTwinSource.lean)
establishes this for all gaps.

The [two new controls](../../../Rule30/TagRelayTwin.lean) change the
register name i to 7−i just for turn D+1 of each five-turn lap.
The control leading into this turn and the one leaving it have
new 189-command post-maps. Their 1184 pins still carry the true
head. Incoming label 4 at lap phase zero now certifies a mark.
At phase one it certifies an empty queue. The respective control
signatures distinguish the two fixed patterns and rule out false
reports. Neither program depends on the two data bits.

## The single-cell experiment

For either live assignment, at k = D+2+5j the queue is 100. Its
natural high head appends 00100. Changing just x = 1184 at the
sampling tick to zero leaves 00 instead. Both subsequent zero
heads and all later empty reads are correct. The short remainder
empties on turn k+3. The empty detector then starts at k+4, k+9,
and every five turns thereafter. Earlier mark reports through k
remain intact, and later mark reports cease. The experiment
changes one cell only. Ordinary Rule 30 runs again immediately.

For r=s=0, changing turn 32 at tick **2,292,249** on 10 produces
the first empty report at **2,504,375**. Without the change this
orbit never reports. On 01 changing turn 37 instead gives the two
marked starts 2,087,153 and 2,434,838 followed by the first empty
start 2,852,060. [Twin.Ready.veto](../../../Rule30/TagRelayTwinVeto.lean)
proves the general statement, including both temporal and spatial
tests on the edited trajectory.

## Exterior and scope

[The indefinite encoding](../../../Rule30/TagRelayTwinInput.lean) has
periodic exteriors common to all four assignments at fixed r,s.
Its western period can depend on the gaps. The [finite encoding](../../../Rule30/TagRelayTwinFixed.lean)
instead gives a common period-101 west and blank east for **every**
gap pair and every chosen extension q. It runs D+12+q active
turns followed by one release contact. Both patterns remain
exact for all time, with the table truncated to active turns.
A [finite veto](../../../Rule30/TagRelayTwinFixedVeto.lean) reports when
at least four further active turns are available.

The register retains the live choices required for true heads and
alarms. Some distinct remaining queues still share a label,
particularly while consuming trailing zeros. The older symbols
and gap positions are known to the western program. This is
restricted cyclic tag feedback with bounded pending data.

## Replay

```sh
lake build Rule30.TagRelayTwinFixedVeto
python3 -m unittest discover -s tests -p test_tag_relay_twin.py -v
TAG_TWIN_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_twin.py -v
python3 -m research tag_relay_twin 0100001000010001100000100 --flip 32
```

The raw tests require `orbit_fast` and `preload_fast`. The extended
test checks all four assignments and two vetoes on 43-return
observation cones. It scans every candidate start in 3,059,055
samples of each column and compares both alarms against independent
source iterations. Pass `--full` to include the full exterior padding.
