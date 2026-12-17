# A five-state physical listener that survives a blackout

The [Diagonal](../../forward_loom/b75_diagonal/README.md) has three live data choices and two bypasses. This listener uses **both bypasses** to count two appearances of a pair of phases, on the same register and at the same speed as the [seven-phase wheel](../seven_wheel/README.md). Each turn still takes 1,048,576 ticks.

There are two results, with different hypotheses.

* `Spare.own` proves on every armed Rule 30 row that the fixed detector reports iff the row's own data highs contain two occurrences of the target phase pair. The eastern continuation is arbitrary. `Spare.sensor` characterizes every possible start of a report, including those spanning a turn boundary.
* `Spare.local_script` relates those reports to a two-counter computation. It assumes the local contacts deliver the [Edge](../latch_edge/README.md) high stream with the tolerances below. A physical connection from the unbounded source to the receiver remains open.

The Lean namespace is `Rule30.TrackChime.Seven.Spare`.

## Physical register

Let L and R be distinct residues modulo seven. The phase of turn n is its starting time `1048576*n` modulo seven. Ignore lows and look for two adjacent highs of roles L,R. Count two occurrences anywhere in the stream, allowing intervening highs of any role. The first pair remains credited through resets.

| State | Meaning | Label on L | Label otherwise | High at L | High at R | Other high |
|---|---|---|---|---|---|---|
| 0 | No pair yet | 5 | 8 | 1 | 0 | 0 |
| 1 | Waiting for first R | 8 | 5 | 1 | 2 | 0 |
| 2 | First pair credited | 6 | 6 | 3 | 2 | 2 |
| 3 | Waiting for second R | 9 | 9 | 3 | 4 | 2 |
| 4 | Latched | 4 | 4 | 4 | 4 | 4 |

A low preserves the logical state even when the label changes. In an L turn state 1 ignores the input. In any other turn state 0 ignores it. Assigning the insensitive state to label 8 frees all three active choices. The western program writes the label for the **next** phase and repeats its schedule after seven turns. `Spare.exterior` proves the western exterior is ultimately periodic. More generally, `Spare.Program` can designate any one of states 0 through 3 as insensitive at each phase, provided that its two transitions agree.

At offsets 13,577 and 13,578, site 17 reports data and enable. The active choices give 01 for low and 11 for high. Both bypasses give 00. The quiet bypass returns 8→11. The alarm bypass returns 4→5. The [fixed pulse test](../../track_chime/beat/README.md) at x = −884 can start exactly at offset 15,679 of a turn starting in state 4, for either the 379-probe or dense version. Thus 00 alone cannot serve as an alarm. `Spare.bypass` and `Spare.bypass_alarm` cover both cases. Every turn after latching produces another report.

## Delivery and faults

`Spare.script` uses ordered courier delivery with prepared phases (1,6) or literal phases (4,0). `Spare.universal` uses the shared phases (0,4), with the [wheel's clock conversion](../seven_wheel/README.md) on both source types. Either admits a missed prefix followed by at most one deleted high.

`Spare.local_script` further permits all the following together for the direct tables.

1. Stretch or compress runs of one phase role to any positive length, preserving order. The reset role comprises every residue other than L and R. The proposed high dates must fall on turn boundaries.
2. Miss an arbitrary initial prefix. During this prefix all enabled contacts must read low.
3. Disturb one finite interval of local turns. It may have any length and lose every high. Even spurious highs are allowed as long as no R high precedes an L high within this interval. This permits one arbitrary erroneous contact, or insertion of a whole run of the same role.
4. Outside the prefix and the disturbed interval, agree with the proposed signal whenever enabled. Bypassed slots impose no delivery requirement.

The proof uses the fact that each false pair must intersect the damaged interval. If two false pairs occur, their middle two endpoints lie inside that interval, in R,L order. This violates its fault condition. Conversely the terminal source emits arbitrarily late matching pairs. They survive run compression because the two endpoints have distinct roles. Two further pairs can therefore be found after every finite disturbance. Two separate bad intervals can fool the listener. For the live demonstration below, losing only high indices 1 and 8 produces a false alarm.

## Raw orbit checks

With shared phases (0,4), start at turn zero in state 2, representing one earlier credited pair. Two initial rows differ at site 40 alone. Each runs without edits. The replay checks the input contact, returning packet, bridge label, data and enable samples, and the detector probes.

| Initial x=40 | Logical states | Labels | Site 17 | First report in the replay |
|---|---|---|---|---|
| 1 | 2→3→4 | 6→9→4 | 11, 11, 00 | 2,112,831 |
| 0 | 2→2→2 | 6→6→6 | 01, 11, 11 | None |

A second replay starts cold in state 0. The low setting produces labels 5→8 and data/enable 01→00, with both alarm tests negative. Starting in state 1 gives 8→5 and 00→01. Starting latched gives 4→4 with both tests positive. These short experiments verify the hardware and the handoff. They do not demonstrate delivery from the cyclic tag source.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackSevenSpareLocal
python3 -m research double_relay_bobbin_track_seven_spare
python3 -m research double_relay_bobbin_track_seven_spare --literal
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_seven_spare.py
make orbit_fast preload_fast
python3 -m research double_relay_bobbin_track_seven_spare --raw
TRACK_SPARE_FULL=1 python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_seven_spare.py
```

The timing examples use the small payload `001` with seed `0` and live word `00000000001`. The default omitted high has index 1. All indices are zero-based. The full replay runs million-tick cones and can take several minutes.
