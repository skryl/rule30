# Bell110 at a fixed port

The [moving Bell110 gate](../bell110/README.md) now feeds a stationary
one-bit memory. Put a bit **D** at site −1. Give both values the same western
program, eight zeros at sites −9 through −2 and any common eastern continuation.
At every tick **69,936 k**, including tick zero, the eight zeros and D are back in
the same nine cells. Starting at each of these ticks, watch just site −6.

| D | Six successive values at site −6 | D at the next contact |
|---|---|---|
| 0 | 000001 | 0 |
| 1 | 000000 | 1 |

The sixth sample is the heartbeat. It recurs forever for D = 0 and stays low
at every scheduled reading for D = 1. The two starting rows differ at one site.
Changing that one site at **any** later contact also selects the new trajectory
for all future laps. This intervention tests causality. The two ordinary runs
require no intervention. Off-schedule six-zero words during the return journey
have no assigned meaning.

## How one lap works

Coordinates below are physical and relative to one contact. Three-digit labels
are the actual bits at offsets 7, 5 and 4 of an eight-cell packet. D is the live
enable of the Bell110 receiver. Each arrow in the table follows by Rule 30 alone.

| Tick | Origin | D = 0 | D = 1 |
|---|---|---|---|
| 0 | −9 | 000 and D = 0 | 000 and D = 1 |
| 22 | −18 | 010 | 001 |
| 40 | −28 | Holly value 4 | Holly value 7 |
| 69,907 | 5 | Holly value 6 | Holly value 2 |
| 69,919 | 0 | 001 | 111 |
| 69,936 | −9 | 000 and D = 0 | 000 and D = 1 |

The outward converter uses command 105007999 over 28 cells. A
[Holly flight](../../../Rule30/HiddenTileHollyReturn.lean) with parameter 5785 gains
33 sites in 69,867 ticks, exactly compensating for the four westbound steps.
The inward converter uses command 85066 over 17 cells. Finally the ordinary
Bell110 sender **regenerates D** from the new three-bit packet. Both converters
also carry the remaining two Bell110 states. Command integers have their low
bit at the western end.

[Board](../../../Rule30/ForwardLoomBraidBell110DockBoard.lean) proves the one-cell
difference, the common ultimately periodic western background and the samples
for every lap. [Pin](../../../Rule30/ForwardLoomBraidBell110DockPin.lean) proves the
permanent effect of a diagnostic overwrite. The stronger programmable version
starts 17 ticks before the contact. [Stream](../../../Rule30/ForwardLoomBraidBell110DockStream.lean)
proves that the fixed vertical sample is six zeros exactly on state 111.
[Latch](../../../Rule30/ForwardLoomBraidBell110DockLatch.lean) implements an arbitrary
four-state transition on each lap by undoing the Bell permutation in the
return table. A repeating program after a finite prefix gives a common
[ultimately periodic west](../../../Rule30/ForwardLoomBraidBell110DockPeriod.lean).

This is a finite register and a clocked alarm. A cyclic tag proof still needs
an unbounded queue whose **own halt event** drives the bit. A prescribed stream
of transitions or a diagnostic edit supplies no such event.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_braid_bell110_dock 3 --bit 0
python3 -m research forward_loom_braid_bell110_dock 3 --bit 1
python3 -m research forward_loom_braid_bell110_dock 4 --bit 0 --flip 1
python3 -m unittest discover -s tests -p 'test_forward_loom_braid_bell110_dock.py'
```

The finite generator compiles the required western prefix once. The simulator
runs one light cone through all requested laps and checks both converter ports
and the six vertical samples directly. In the last run a diagnostic flip after
sampling tick 69,936 suppresses the high on that lap and every subsequent lap.
