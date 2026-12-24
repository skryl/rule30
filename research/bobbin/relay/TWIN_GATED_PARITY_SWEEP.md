# One local walk finds the next set digit

After the [two-count receiver](TWIN_GATED_PARITY_BANK.md) reports
and repairs its switch, the same observer can find an **unbounded
variable address** and see its associated [local write](TWIN_GATED_PARITY_WRITE.md).
Every movement is at most four sites in one tick. The search has no
width, count, date, coordinate, stored rank or stopping distance as
an input.

[Main theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMachine.lean) ·
[First match](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepFirst.lean) ·
[Local write](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepFlash.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_sweep.py)

## What it finds

Give the bank n+1 bits of capacity for n-bit counts i,j. Double the
loaded front to 2i. The rear is j. Write `p = [j ≠ 0]` and assume
`i ≥ p`. The ordinary debit gives

```
2i − p = 2(i − p) + p
```

The [first local alert](TWIN_GATED_PARITY_HEAD.md) now reports the
rear test p and the guard bit c. Let k = i−p be the changed logical
front. When k is positive and m is the position of its least set
bit, the next event occurs at **bank tap Jₘ₊₁**. If k is zero,
the event occurs at Jₙ₊₁ or farther west. This last comparison
needs a width reference. The single walk on this page finds the
event unconditionally and does not decide that comparison.

## Walk west and turn

1. Start the ordinary 14-cell edge probe at −951. At the first
   alert, walk west for 21 ticks. Use three sites per tick, except
   that for p=1 the first seven steps are two sites each.
2. Inspect the current site and its four western neighbors, starting
   at the current site. Use the table below, low bit first. If
   all five agree, move four sites west and advance one column.
   Stay in the last column once there.
3. At the first mismatch, select that site. Follow its ray east
   at one site per tick until the immediate eastern neighbor is
   low, including the current tick. This takes at most five
   further ticks. Observe the next update at the selected site.
   It is the western neighbor XOR the selected cell.

| p | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 onward |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 18 | 27 | 20 | 0 | 22 | 4 | 31 | 21 | 21 | 21 | 21 |
| 1 | 30 | 11 | 21 | 6 | 17 | 4 | 18 | 30 | 19 | 10 | 10 |

The mismatch test uses five cells. Including the possible neighbors
of all five candidates takes seven. The observer never changes an
input to Rule 30.

## Why the first difference survives

Ray q is site `t−908−q` at tick t. Write R for the number of 15-tick
pulses, and T for the first alert. Conceptually compare the receiver
just after R pulses with its state after p pulses. The two agree
through every ray before Jₛ, where s is the least set bit of R−p.
At Jₛ the bits differ. Under the same subsequent evolution a
difference at the first unequal ray persists, since the local
update XORs that ray with a function of lower rays.

The w-th scan at T+21+w checks rays 123+5w through 127+5w. By then
the end of the original pulse stream has had 49+w ticks to affect
the bank. It can change at most two additional rays per tick, so it
cannot have reached even the neighbor needed for the later write.
The [table proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepTable.lean)
checks the short transient and then proves permanent checkerboard
agreement along the reference path. No orbit comparison is needed
by the probe itself.

The bank displacement makes R congruent to `2k+p` modulo 2ⁿ⁺¹.
Thus s=m+1 for positive k and s≥n+1 for zero k. R−p is always
positive, so a first difference always exists. The proof supplies
its rank, while the walk sees the physical location.

## Checks

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_sweep --full
```

The six-bit compact example uses three stages of each kind, phase
169−j, even j from 0 to 62, i=32−j/2 and displacement 1,602.
The two guards give 64 ordinary orbits. The finite test records
forward samples and checks the detected site separately against
the rank formula. It also checks the write. No reference data or
timing from that formula is used to steer the walk.

An unbounded address remains distinct from a complete random-access
memory. There is no feedback of the selected site to another debit,
and a first mismatch by itself occurs on both zero and nonzero
inputs.
