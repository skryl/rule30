# A stationary report from an eight-phase command

The detector watches four consecutive ticks at site zero, oldest first.
It fires on **0100**. On one ordinary Rule 30 orbit it reports precisely
whether a selected next controller letter was produced by one supplied
live command. It does not need a sampling date. The inactive case has
no match at any time, including after the scheduled contact.

**Universality remains open.** One board executes the existing projected
command through its next write. The board for the following command is
still supplied separately. The construction does not cause that board to
appear in the same orbit.

## Replay

Build the usual runner with `make orbit_fast`, then run

```sh
python -m research.track.spool.spindle_axle 00100 101
python -m research.track.spool.spindle_axle 00100 101 --edit
python -m unittest tests.python.track.test_track_spool_spindle_axle
```

This small row has the same handoff as the general construction. Its
payload is a toy example. Both runs start with the same finite patch on
an alternating west and zero east.

| Quantity | Ordinary orbit | Trial |
|---|---:|---:|
| Generated bit at tick 55, site 19928 | 1 | 1 before intervention |
| Change immediately after sampling | none | flip that one cell |
| Trit at tick 480 | 0x9d36 | 0x8710 |
| First 0100 ending at site 0 | tick 29998 | never |

The runner checks a finite interval. The Lean proof covers the infinite
future. The optional `--ordinal` selects a compressed input address,
`--pos` selects a one within the payload for the intervention, and
`--margin` adds time and distance before the report. The replay reads
the actual column and every marked command aperture. No alarm trace
is written into the starting row.

## How the signal gets there

The selected lane is moved to the left end of the existing
[Reel and Tap board](spindle_watch_fifo_tap.md). Its old input is
cleared. Changing just its source bit changes precisely the two rails
of that one input byte. The receiver depends on lane geometry, payload
and chosen margin. It is independent of the bit.

```text
         same ordinary Rule 30 orbit, elapsed time increasing
                           |
  input X byte → thinning passes → selected high Z cell b
                           |
             remaining payload and next write
                           |
                recovered X byte for !b
                           |
         up to 11 keep passes for phase alignment
                           |
        30 sites, 16 ticks, adapter code 0x0e3c2047
                           |
          trit 0 if b = 0, trit 1 if b = 1
                           |
        326 sites, 216 ticks, trit instruction 2
                           |
          trit 1 if b = 0, trit 2 if b = 1
                           |
        repeated 20-site stock, 12 ticks per tile
                           |
              site 0 observes the contact
```

The adapter proof checks all 1024 possible eastern completions for
each input. In the moving frame a tick sends the packed integer
`v` to `v XOR ((v >> 1) OR (v >> 2))`. Bit zero is the western end.
The launch proof also recovers the **whole** western periodic stock.
Keeping that stock intact is needed for unbounded propagation.

At depth `r` the number of added keep passes is the residue of
`4 − r` modulo 12. This makes the launch tick `T` a positive multiple
of 24. In coordinates where the launch ray is zero, the initial
western tail is exactly the repeating 20-bit word `0xfc710` below
`−22T`. Every one of its twelve moving phases contains a synchronizing
010. This bounds how far west a finite change can affect the preimage.

For margin `n`, place the detector at initial coordinate
`7 − 40(T+n)` and translate that site to zero. Write

```text
s = 123(T / 24) + 5n − 1
R = T + 12s + 10
```

Only positions strictly west of `−R` in the translated row are used
to prepare the cap. The initial cap is an inverse evolution of a fixed
alternating half-line driven by the idle clock. The far western tail
is the same alternating pattern for every input.

* **Inactive** — Trit 1 agrees with the idle stock on its first fourteen
  sites. The station follows its normal clock through tick R. This clock
  never displays 0100. The prepared half-line then ends in a high at
  site zero, which stays high forever whatever arrives from the east.
* **Active** — Trit 2 produces 0100 at ticks R−3 through R. The cap
  cannot affect any of these observations because of the light cone.
  Later behavior need not be silent.

This is a timed receiver with a fixed local report. A single receiver
does not wait for an arbitrarily late additional command. In particular,
the silent branch deliberately closes at R.

## What the same signal does to memory

Removing the cap gives an ordinary board with a period-20 left tail.
It launches an infinite Ruler engine. Every moving tile `s` has a
common repeating read date. Its bit 5 is the selected input and one
tick later its western neighbor holds the inverse. A one-cell change
there changes that subsequent output.

The engine also has an unbounded sequence of different register sites
obtained from the first change at each doubled return. These addresses
are defined by the orbit, so they are not a fixed output decoder.
At each visit, the raw source bit XOR a fixed phase mask controls
whether the next register bit toggles. This is a carry chain. The
current construction does not implement arbitrary operations on it.

With the cap installed, any prescribed finite depth of those same
registers can be preserved **for all visits**. For eastern support width
`L` and target depth `k`, the conservative margin `20 × 2^L × 2^k`
suffices. This bound is generally enormous. A deeper chosen prefix
can require a different initial row. The default replay uses margin
zero and makes no such depth request.

## Checked scope

All names below are in `Rule30.TrackSpool.Spindle.Axle` or its
subnamespace `Station`.

| Result | Lean file |
|---|---|
| Adapter and trit polarity | [Axle](../../../Rule30/TrackSpoolSpindleAxle.lean) |
| Launch after one generated-cell edit | [Cause](../../../Rule30/TrackSpoolSpindleAxleCause.lean) |
| Period-20 support uniform over width | [Background](../../../Rule30/TrackSpoolSpindleAxleBackground.lean) |
| Uncapped gate and carry chain | [Loop](../../../Rule30/TrackSpoolSpindleAxleLoop.lean) |
| Idle clock, contact and all-time cap | [Trace](../../../Rule30/TrackSpoolSpindleAxleStationTrace.lean), [Cap](../../../Rule30/TrackSpoolSpindleAxleStationCap.lean) |
| Full command projection and selected next letter | [Source](../../../Rule30/TrackSpoolSpindleAxleStationSource.lean) |
| Fixed program, ordinal 162321 | [Fixed](../../../Rule30/TrackSpoolSpindleAxleStationFixed.lean) |
| One physical changed cell controls the all-time report | [Impact](../../../Rule30/TrackSpoolSpindleAxleStationImpact.lean) |
| Simultaneous finite-depth memory and report | [Memory](../../../Rule30/TrackSpoolSpindleAxleStationMemory.lean) |

`Station.Fixed.observed` establishes that each report in the fixed
family comes from a live command with the actual final letter next.
`Station.Fixed.external` quantifies over separately initialized rows
indexed by command number. It is an external reduction. Closing that
quantifier on one physical run is the essential remaining step.
