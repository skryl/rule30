# A continuously listening three-pulse receiver

Every occurrence of `11001` at sites 1 through 5 produces `000` at
sites 0 through 2 exactly seven ticks later. Every such `000` is a
receipt. Both tests run on **all ordinary ticks**, indefinitely. The
receiver recovers after every hit. Its initial eastern half beyond site
5 is unrestricted.

An unclocked report consists of `000` at sites 0 through 2 on ticks
t, t+80 and t+160. It is a fixed local test spanning 161 ticks.
If each [ordinary tag command](../../double_relay_bobbin_track/three/README.md)
supplies one bit to the receiver every eight Rule 30 ticks, this report
is equivalent to halting for the fixed universal eight-rule table.
The [Lean interface](../../../Rule30/ForwardLoomB75PulseThree.lean) requires
nothing after exhaustion.

**That serializer is still missing.** The existing moving Queue reads
its command bits at unequal and unbounded intervals. No mechanism here
converts those samples to the receiver's cadence. The receiver does not
make Rule 30 universality a proved result.

## A real terminal trace

[Warning](../../../Rule30/ForwardLoomB75PulseWarning.lean) verifies that one
25-bit eastern patch produces exactly the **final 30 command bits** of
every halting compiled tape, aligned to the warning configuration.
The first of the three high commands in that configuration writes the
second, and the second writes the third. The Rule 30 patch plays that
suffix on its own. It is not reached by a simulation of the preceding
program.

| Source command | Head high on the terminal tape | Packet tick | Receipt tick |
| --- | --- | --- | --- |
| H − 30 | phase 2 | 0 | 7 |
| H − 20 | phase 4 | 80 | 87 |
| H − 10 | phase 6 | 160 | 167 |

Here H is the source's first empty date. The all-tick report starts at
7 and is complete at 167. Clearing site 5 at tick 160 removes the third
receipt and cancels this report. The [proof](../../../Rule30/ForwardLoomB75PulseWarning.lean)
works on the third packet of **any** report, however late. An edit is a
separate diagnostic. The ordinary run has no edits.

```sh
python -m research forward_loom_b75_pulse
python -m research forward_loom_b75_pulse --cancel 20
python -m research forward_loom_b75_pulse --value 0 --rounds 112
```

The completely blank eastern example also produces a report, beginning
at tick 735. Thus unconditioned traffic can cause false positives.
Matching to a live source through all its deletions is essential.

## Install and inspect

At sites 0, −1, …, −8 write `101010111`. From −9 toward the west
repeat `0111111`. At positive sites write 17,391,347 in binary, least
significant bit first, then zeros. For arbitrary traffic replace this
number by any nonnegative integer congruent modulo 32 to
0, 3, 7, 11, 16, 19, 23, 24, 27 or 31.

* [Wall](../../../Rule30/ForwardLoomB75PulseWall.lean) gives the fixed western
  background. The **spatial** period is seven. Site 0 repeats
  `11111110` with **temporal** period eight.
* [Maps](../../../Rule30/ForwardLoomB75PulseMaps.lean) tracks the five-bit
  interface using two sets per phase, depending on whether a packet
  arrived. At every update it admits either fresh eastern bit. A
  packet can occur only in phase zero, and only the packet branch
  produces the receipt seven ticks later.
* [Station](../../../Rule30/ForwardLoomB75PulseStation.lean) proves permanent
  readiness and the all-tick equivalence. No polling schedule or
  stored register is required to recognize either pattern.
* [Seed](../../../Rule30/ForwardLoomB75PulseSeed.lean) checks the 30 input
  windows on the unmodified Rule 30 orbit in the Lean kernel.
