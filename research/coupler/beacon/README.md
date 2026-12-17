# A literal halt bit on every active Track sweep

For the [eight-appendant two-counter compiler](../../double_relay_bobbin_track/overview/README.md),
look at **every binary sweep starting in phase 4**. Count a fixed number
of ordinary cyclic tag commands from that boundary. The same phase-5
head is high on every live controller pass and low on the halt pass.
Even the halt pass reaches it with a nonempty tape.

At this command the first physical clearance produces the complementary
bit on one moving Rule 30 ray. Every nonhalting run has unboundedly many
eligible sweeps, all quiet at these samples. Every halting run has a
genuine phase-5 command with a high physical sample before the final
empty queue. This works for arbitrary finite two-counter programs,
including the [fixed Twin table](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean).

**The sampling clock remains external.** The results identify a wire
inside recurring computation. A reader must still find sweep starts,
track ranks and observe selected ticks. A stationary receiver that
recognizes these events autonomously remains open.

## One slot across all lanes

Let `B` be the compiler scale. On every live lane each nonpadding
symbol first generates a short shadow or guard. Both have length
`16B+1`. They are followed by **at least one** high padding slot.
Even if the symbol already requests the maximum possible payload, the
two margins together supply at least one extra slot. This follows
because the original width outside P is at least the stride. Pure
padding has enough high slots too. On both stop lanes every selected
bit is zero, and the slots extend beyond this same index.

Consequently bit `I=16B+1` of the selected stream is present and high
exactly on live passes. The last binary sweep selects its odd positions.
Hence its incoming word has the bit at zero-based index `2I+1`.
The second bit of its eight-bit letter reaches the cyclic head at

    offset = 8·(2I+1)+1 = 256B+25

The high case appends the entire intermediate program plus its four
trailing zeros. The low case skips that append. Only a later drain
empties the tape. The bit is independent of the previous symbol, the
lane and whether the sweep uses a short or long return. This statement
refers to a command relative to a sweep start. The same phase occurs
many other times within each sweep.

For the one fixed Twin program, `B=65536` and the offset is
**16,777,241** commands for every simulated program and input.

## Physical signal and diagnostic

Let `j` be the absolute cyclic command number including the offset.
Use the ordinary blank-tail Queue encoding without extra spacers.
The rank is `r=3j`. Starting at that actual command launch, wait for
the first positive clearance of rank `r`, exactly `2^r` strobes later.
At absolute time `t`, read site `t + tap(r+1)`. A low command head
makes this site high. A high command head makes it low.

The same ray repeats this value after every additional `2^(r+2)`
strobes. The equivalence holds for **any** chosen echo number, and the
same halting command produces all its echoes. In a separate diagnostic
run, flipping just that first site reverses every later copy on the ray.
This supplies no guarantee that the echoes reach any fixed column.

## Verification

* [Slot and margin](../../../Rule30/CouplerBeacon.lean) and [all legal symbols](../../../Rule30/CouplerBeaconSlot.lean)
* [One pass](../../../Rule30/CouplerBeaconPass.lean), [actual cyclic command](../../../Rule30/CouplerBeaconCommand.lean) and [all true-half sweeps](../../../Rule30/CouplerBeaconSweep.lean)
* [Physical tap](../../../Rule30/CouplerBeaconTap.lean), [two-counter equivalence](../../../Rule30/CouplerBeaconResult.lean), [unbounded quiet and veto](../../../Rule30/CouplerBeaconOrbit.lean), [fixed universal source](../../../Rule30/CouplerBeaconFixed.lean)

```sh
lake build Rule30.CouplerBeaconFixed
python3 -m unittest discover -s tests -p test_coupler_beacon.py
```

[Python](coupler_beacon.py) reads the symbolic binary tape by random
access. Its small literal checks include every legal lane and symbol
in a four-letter example. In the Twin transfer example with input
`(pc=0, X=2, Y=0)`, ten passes are quiet and the eleventh reports,
on binary sweep 119 counting from zero. This replay checks the
source commands. Lean connects the sampled bit to ordinary Rule 30.
