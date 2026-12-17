# One pair of backgrounds for every generated return

The [three-cell loop](../loop/README.md) starts with the same
period-9,346 western field and zero eastern field for every five-letter
input and every finite list of mode choices. After the list, it uses
command 4190583 forever.

The period in [Fabric](../../../Rule30/MovingReelFabric.lean) is stored as a
little-endian integer. At site i the original western field has bit
`(i+444) mod 9346` of `weft`. For an instruction list of length n
including the opening default command, the initial row agrees with
that field at every site up to and including

```text
−50003 − 8n − 132(103081 + 14n).
```

An empty list gives the uninterrupted default command. At and beyond
site 57 every initial cell is zero. These bounds cover all future
visits, however long the computation runs.

## Why the preparation can differ while the backgrounds stay fixed

The periodic field alternates between two forms, `fabric` and `weft`.
Over two ticks it translates 1,334 sites east. Over fourteen ticks it
therefore shifts 9,338 sites east, exactly equivalent to the next
register position eight sites west. [Bolts](../../../Rule30/MovingReelBolts.lean)
checks the 2,430-site region connecting this period to the data and
proves its complete western return.

In each temporal phase, every one of 128 consecutive 73-site blocks
contains a synchronizing 010 near its start. The last two sites of
the period lie between the last block and the next first block.
[Shuttle](../../../Rule30/MovingReelShuttle.lean) uses those marks to invert
a common half-line through one earlier tick at a cost of at most
132 sites. [Exterior](../../../Rule30/MovingReelExterior.lean) applies the
bound through all initial preparation and the whole mode list.
Its theorem `Rule30.MovingReel.commonField` gives the same original
period and phase for every input and list.

The retained register still has four recurrent states. A common
periodic exterior removes dependence on the selected mode program
at infinity. It gives no increase in the number of live data bits.

## Verification

```sh
lake build Rule30.MovingReelExterior
make orbit_fast preload_fast
python3 -m research moving_reel_exterior 10101 --modes 01001111
python3 -m unittest discover -s tests -p 'test_moving_reel_exterior.py'
```

This replay constructs the complete finite region out to the
conservative inverse bound. It checks an additional full period,
then compares 100 commands, stations and results on the unedited
orbit. For shorter checks `moving_reel_loop.py` uses a finite cone.
