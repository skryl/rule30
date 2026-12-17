# Frontier · the fastest first contact

Take the [Canal](../overview/README.md) medium at phase 11 through a
site b. Put **any** continuation to its east. For each n ≥ 0 read
the two cells starting at b − 41n at every tick, starting at zero.

* The word `01` cannot appear there before tick 129n.
* A single launch attains equality at every station. Write
  `1101101101010000` at b+1 through b+16 in increasing site order.
  Every cell farther east is free, even on nonperiodic rows.

[Frontier.sharp](../../../Rule30/WatchHeadCanalFrontierLimit.lean) proves
both claims. Thus 41/129 is the fastest sustainable first-contact
speed on these stations. This is specific to the western background
and the chosen detector. The ordinary Rule 30 light cone still
grows one cell per tick. Qualifying an autonomous launch from an
arbitrarily late cyclic tag mark remains open.

## Why the bound survives every eastern disturbance

One station west, the initial phase is 12. Its next 41 cells are
fixed. At time t track possible prefixes just east of this station.
Each transition lets an adversary supply the next bit freely, even
when a physical continuation would restrict it. Forgetting high bits
can enlarge this set. It preserves all realizable rows.

[The verifier](../../../Rule30/WatchHeadCanalFrontier.lean) checks that the
pair is dark in every listed state before the final tick, that the
medium stays intact through the station and that **both** possible
successors lie in the following band. The Lean kernel checks
[130 bands with 1,437 entries](../../../Rule30/WatchHeadCanalFrontierTable.lean)
including the final band. The generator keeps up to seven bits beyond
the common low prefix. Keeping six gives a possible contact at 116,
which the tighter check excludes.

At tick 129 the station has phase 11 again. The entire half-line
through that station is intact. The next application of the bound
can therefore start on the actual orbit. More distant stations were
also dark throughout. For sharpness, the independent
[packet proof](../../../Rule30/WatchHeadCanalPacket.lean) regenerates the
sixteen bits at each first contact.

## Reproduce

```sh
make orbit_fast
python -m research watch_head_canal_frontier --stations 1000
python -m research watch_head_canal_frontier --stations 1000 --east ''
python -m research watch_head_canal_frontier --lean | diff - Rule30/WatchHeadCanalFrontierTable.lean
lake build Rule30.WatchHeadCanalFrontierLimit
```

The replay locates b at 41n and checks sites 0 and 1 on every
ordinary tick. Its finite horizon comes from the theorem. A missed
contact at that horizon does not imply permanent silence.

## All thirteen starting phases

Let p be 1 through 13, using 13 for phase zero. At station n ≥ 1
the earliest possible tick is **129n + 11 − p**. On the ordinary
phase-zero wall this gives 127, 256, 385 and so on. Only the first
hop depends on the launch phase.

| p | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First hop | 139 | 138 | 137 | 136 | 135 | 134 | 133 | 132 | 131 | 130 | 129 | 128 | 127 |
| Eastern seed | 37 | 9 | 14 | 19 | 7 | 9 | 28 | 7 | 0 | 1 | 16 | 8 | 29 |

Write the integer in little-endian order starting at b+1 and
fill the east with zeros. Each example needs at most six bits.
The free continuation guarantee for the longer sixteen-bit packet
above applies at phase 11. The shorter examples use the specified
zero continuation.

[The phase bound](../../../Rule30/WatchHeadCanalFrontierWindow.lean) enters
one certificate at thirteen different bands, sharing the last 120
entries with the phase-11 check. [The construction](../../../Rule30/WatchHeadCanalFrontierFast.lean)
checks each seed, including the complete transition to a regenerated
packet at the first station. Use `--phase 0 --stations 1000` for the
standard wall and `--phase-table` to regenerate the extra entries.
