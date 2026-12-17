# An indefinitely regenerated bit

A single site in the initial row selects the bit read at every
subsequent command, for one fixed pair of periodic tails.
[Loop.input and reads](../../../Rule30/HiddenTileLoopWrite.lean) give the
exact sites. For any i starting at zero define

~~~text
t = 830(i + 1)
z = −136 − 141i
~~~

At tick t site z holds the bit. At tick t + 48 site z − 17 also
holds it. These are ordinary cells of one Rule 30 orbit. The two
possible initial rows differ **only at site 5**. There is no
bound on i and no need to choose a number of copies in advance.

At any such t, take the run started with 1 and make a separate
diagnostic run setting just site z to zero in the reached row.
[Loop.written](../../../Rule30/HiddenTileLoopWrite.lean) proves that every
subsequent output and every later candidate bit in this run is zero.
The original run still reads 1 forever.

## An active cycle

The [same physical machine](../../../Rule30/HiddenTileLoopCycle.lean) can
also generate a 1, propagate it and kill it, over and over.
[Loop.cycles](../../../Rule30/HiddenTileLoopCycle.lean) gives the output
sequence 110110… from an initial zero. Clear the sole candidate
cell after observing any chosen Generate. The next two outputs,
including the Propagate, are then zero. The next Generate restores
a 1 at its usual tick. [Loop.regrowth](../../../Rule30/HiddenTileLoopCycle.lean)
proves this for every round.

The general [Loop.cells and restart](../../../Rule30/HiddenTileLoopWrite.lean)
theorems allow an arbitrary ultimately periodic stream of the
[carry commands](../buffer/README.md). They give both live cells
at every stage and the exact recovery after clearing a candidate
at any non-resetting stage.

## Installation and exact previews

The [initial 65-site transfer](../../../Rule30/HiddenTileLoopLaunch.lean)
uses the [one-cell sensitivity](../buffer_clear/README.md) at
offset 5. After 48 ticks the ordinary carry interface is at −17.
Each command consumes 830 ticks and moves it 141 sites west.
Recovering the same remaining program twice gives a translated
return on a whole western half-row.

[Loop.determined](../../../Rule30/HiddenTileLoopPeriod.lean) and
[spatial closure](../../../Rule30/PacketSpatial.lean) turn this return into
a computable periodic western tail. Its period and preperiod can
be very large. For the pure Propagate supply the window search
bound is 2^1756. The eastern tail is all zero. The two tails
are independent of the initial bit for any fixed supply.

The replay avoids this large search. For m commands the interval
[−65 − 971m, 40) contains all needed initial cells, including every
command packet and every candidate and output cone. The replay
builds that interval from the given prefix and uses zeros beyond
it. [Loop.samples](../../../Rule30/HiddenTileLoopPreview.lean) verifies
these finite observations for **any** continuation of the commands.
[Loop.diagnostic](../../../Rule30/HiddenTileLoopReplay.lean) proves agreement
also for the cones after a one-cell intervention.

~~~sh
python3 -m research hidden_tile_loop PPPPPPPP --clear 3
python3 -m research hidden_tile_loop GPKGPKGPK --initial 0 --clear 3
python3 -m unittest discover -s tests -p test_hidden_tile_loop.py
~~~

The first command reads 11111111. The separate intervention reads
11100000. The second command reads 110110110 and the altered run
reads 110000110.

The probes here travel west. The stationary 193-site detector is
available for the [finite version](../buffer/README.md). The
infinite construction still supplies its commands in advance.
It does not append new commands to a queue.
