# Reel Twin

Two independent input choices now control a stationary one- or two-pair tail in an **autonomous** Rule 30 run. The same local decoder reads the whole tape from four fixed columns over three ticks. A separate fixed detector at site 2 sounds exactly on exhaustion. This is a four-input simulation of the cyclic tag program (00,01). It is a bounded family.

## What changes

[Reel Latch](../flare_reel_latch/README.md) starts its stationary decoder on a promise of exactly two surviving pairs. Twin gets both the one-pair and two-pair cases from raw input bits. Neither an initial survivor count nor a later intervention is supplied. The [general Reel Full](../flare_reel_full/README.md) observer still needs its width and count on larger inputs.

A pair choice a gives the source pair (!a,a). Two choices a,b therefore give four original symbols. The program consumes a zero silently. A one appends 00 in phase zero or 01 in phase one. After four commands the generated word is 0a0b. After four more it contains one copy of 01 per surviving high. Every such copy regenerates indefinitely.

| Choices | Original | Generated at tick 11 | After command eight at tick 17 | Site 2 |
| --- | --- | --- | --- | --- |
| 00 | 1010 | 0000 | empty | first 00 ends at 17 |
| 01 | 1001 | 0001 | 01 | clock forever |
| 10 | 0110 | 0100 | 01 | clock forever |
| 11 | 0101 | 0101 | 0101 | clock forever |

## The physical row

Sites 6 through 15 contain the following literal patch, surrounded by the same period-143 background on both sides.

```text
site    6   7   8   9  10  11  12  13  14  15
value   b  !b   0  !a  !b  !b   1   a   1   a
```

The input choices drive disjoint sites. Taking sites 9, 13, 7, 6 in order gives the original source tape. If both choices are high the patch coincides with the pure background. Either low choice alone installs the fourteen-bit one-pair boundary by tick 17. Both low choices together launch the alarm. No loader circuit computes their count or the source's halt decision.

## The four-column decoder

The opening contacts end on ticks 2, 4, 5, 7, 11, 12, 14 and 15. At each contact sample sites 2, 7, 9 and 21 on that row and the two preceding rows. Pack each row as a hexadecimal digit with site 2 in the least significant bit and site 21 in the highest. The newest digit comes first. One finite table covers the opening states. In addition, the actual generated letters a,b appear at site 21 on ticks 12 and 15.

After the opening, low contacts occur every 22 ticks beginning at tick 17. At a nonempty low contact site 7 selects the delay to the following high, one tick for a zero and three ticks for a one. The decoder itself needs neither a command number nor stored data. The active tail ignores site 21 and recognizes 165 and 516 as the two-pair low and high states, or 703 and 777 as their one-pair counterparts. Those are hexadecimal keys after removing the site-21 bits.

The timing convention still matters. The decoder is meaningful at these contacts. The finite opening table re-labels a fixed set of observed patterns and by itself does not establish that independent queue rewrites have occurred. The separate alarm uses no timing convention. Watch for a vertical 00 at site 2, or a horizontal 000 at sites 1 through 3 one tick earlier.

## Verification

```sh
python -m research compass_queue_flare_reel_twin 10 --pairs 5
python -m research compass_queue_flare_reel_twin 00
python -m unittest discover -s tests -p test_compass_queue_flare_reel_twin.py
```

The [Lean result](../../../Rule30/CompassQueueFlareReelTwinResult.lean) constructs a positive-duration `Simulation`. Each represented state begins at the first row of its three-row window. The eighth state begins at tick 15, the horizontal alarm fires at 16, and the empty window and the first vertical 00 both complete at 17. The `physical` theorem verifies all reachable commands, including indefinitely many regeneration laps. The `gate` theorem verifies the one-pair boundary for either single high. The opening and both input sites for each pair are kernel checked.

The four input choices bound the amount of information. This example supplies no autonomous way to consume an already circulating 01 without replacing it and no unbounded queue. Universality remains open.
