# A decisive moving head with no rank search

The [Strike](../strike/README.md) construction tests the exact head
at the command boundary. Sweep removes the rank search by testing
two adjacent sites at once. On every positive trajectory the decisive
sample occurs **strictly inside the final live command**. Its rank
and its sample date are used only to prove that this happened.

## One installation for each width

The cyclic tag program is (10, 0). For a nonempty binary label with
n+1 digits use the same source tape as Strike. Put

    K = 14n+12        M = 16n+16      A = 2^M
    Q = 2^(K+1)       T = 7A−Q        F = 8A

The [installer](../../../Rule30/QueueDialSweepInstall.lean) has fixed geometry,
a fixed gate drive and a fixed receiver for the width. Its only
input-dependent ingredients are individual label digits on the physical
XOR train. It uses neither a source simulation nor a rank computation.
The lower stock includes a fixed two-tick gate. Its two boundary
values are 2 then 1, counting the western bit as least significant.
All backward drives are specified in advance. Inverse preparation
can spread a change in a label over many initial cells.

The [clock](../../../Rule30/QueueDialSweepClock.lean) validates each individual
command with epoch Q. Both branches have already appended at least
n+2 words and generated the first full replacement by T, by
[Strike.both](../../../Rule30/QueueDialStrikeWrites.lean). The next generation
begins at command M. Even labels have singleton 0 at tick T and empty
at T+3A. Odd labels have 10 at T+6A and stay live forever.

## Why two cells suffice

Use coordinates moving right one site per tick. At time T the XOR
train places its first high at 0 for odd labels or 2 for even labels.
The [blank corridor](../../../Rule30/QueueDialSweepWave.lean) extends west to
−2F. The OR of sites −2u and −2u+1 at time T+u is the same for every
0 ≤ u ≤ F. At u=F the three cells 011 immediately west of the pair
[transfer its OR](../../../Rule30/QueueDialSweepGate.lean) to one output in
two ticks. All lower cells remain independent of this result.

Write D=T+F+2 and L=D+1. On even labels the stationary word 01 at
sites 0,1 first appears at D+72+129L. A heartbeat at site 0 first
breaks one tick later. On odd labels neither event ever occurs.
[Station](../../../Rule30/QueueDialSweepStation.lean) covers every tick from
the finite initial patch on the same two periodic exteriors.

## Which physical sample matters

On an even label let r be the actual tap for rank M+1. It is negative,
and u=⌈−r/2⌉ lies between 1 and 2A. The true head bit stays low on
this moving ray from the authenticated read at T through T+u.
At T+u it is one of the two cells above. In a separate diagnostic
trajectory, changing this one cell alone at that time does both of
the following.

* It suppresses all reports forever. This holds for either of the
  pair's two cells at every point in the corridor.
* At the ordinary exhaustion date the changed row no longer parses
  as **any** tape at the exhaustion address M+1.

[Result](../../../Rule30/QueueDialSweepResult.lean) proves both claims. The
unedited trajectories use Rule 30 alone. This is still a scheduled
test with a parallel XOR train. The rank is not the only possible
veto site. Nothing here detects an unknown last command of an
arbitrary program.

## Replay

    lake build Rule30.QueueDialSweepResult
    python3 -m research queue_dial_sweep
    python3 -m unittest discover -s tests -p test_queue_dial_sweep.py

The independent finite replay shortens the initialization, flight
and receiver. It checks all six labels of widths one and two and,
on each even label, all 64 single-site vetoes along a 31-tick
flight. AVX-512 gave first reports 6051 and 7221 on the two widths.
This replay checks the physical relay with short delays. The full
command alignment and infinite silence are Lean results.
