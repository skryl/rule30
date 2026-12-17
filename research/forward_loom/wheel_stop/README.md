# One fixed pair of backgrounds for finite Wheel programs

All inputs, initial states, instructions and program lengths share
the same **101-cell west and blank east**. A finite patch between
them programs the [two-slot station](../wheel/README.md).
On every ordinary tick a fixed six-sample test of site 0 detects
state 00 at the end of the program. An earlier visit to 00
does not trigger it.

The [filter theorem](../../../Rule30/ForwardLoomBendWheelFilter.lean)
applies this to any deterministic automaton with four states and
binary input. Each input letter selects just its own transition map.
After the input, one map converts accepting states to 00 and
rejecting states to 01. A final identity turn lets the detector
inspect that result. The initial installation never uses the
sequence of visited states. The head, waiting cell and child
record every intermediate result on one ordinary orbit.

## Live admissions

For the [XOR experiment](../../../Rule30/ForwardLoomBendWheelWords.lean)
the input is two bits q and b, then any mask word. The initial
packet at 16856 uses q as head and b as waiting item. Every mask
d transforms (H,W) into (W,H XOR d) over P = 206750 ticks.
One final rotation uses d = 0. A last child read two turns after
the last instruction sees the item that instruction appended.

Consider q = 1, b = 0 and one mask 1. The first pin at 16868
reads high on tick 206739, so the new bit is zero. The packet
becomes 00. The last rotation keeps it 00. This gives the unique
match starting at tick 231366 and reported at 591122. The child
at 1733 reads 1, 0 and 0.

* On a diagnostic run invert the pin after its first sample.
  The packets become 01 then 10. The child reads 1, 0 and 1.
  There is no match.
* Start in 00 with the same mask. The packets become 01 then 10.
  The initial 00 causes no match either.

Changing q or b leaves every initial site below 16856 intact.
The compiler rewinds the instruction strip, so changing a mask
may change many initial cells.

## Why only the last 00 is visible

Write E(t) for a mismatch at site 0 between ticks t and t+101.
Use this fixed test at every possible start t.

~~~python
E(t) and E(t + 152905) and not E(t + 359655)
~~~

The first two comparisons match exactly the full turns in state
00 at t = Pk + 24616. The second one sees the end of the quiet
interval in the clock. Every following full turn has the same
break there, P ticks later. After the last full turn the
[terminal release](../../../Rule30/ForwardLoomBendWheelTerminal.lean)
sends its pulse east on an uninterrupted Compass plate. The
site-zero clock then repeats every 101 ticks forever, so the
third comparison sees no break. The
[proof of uniqueness](../../../Rule30/ForwardLoomBendWheelFinal.lean)
covers startup, the gaps between turns and all future ticks.

## Where the common exterior comes from

With N full turns the terminal release is at D = NP + 24452.
At D all sites j ≤ 1 are bit 17+j modulo 101 of the stock
863665196630573900275863889223, low bit first. A spatial
010 forces the preceding row on its western side. Every
25-cell stock interval contains one, so each step of the
[inverse proof](../../../Rule30/ForwardLoomBendWheelExterior.lean)
loses at most 26 sites. The compiler chooses a cut between
26D and 26D+101 sites west of zero, aligning the same period
outwards from that cut for every input. The
[patch bound](../../../Rule30/ForwardLoomBendWheelPatch.lean) is
26D+16965 cells. Only the rightmost eight cells of this
patch depend on the initial state.

## Replay

~~~sh
make preload_fast orbit_fast
python3 -m research forward_loom_wheel_stop 1 0 --masks 1
python3 -m research forward_loom_wheel_stop 1 0 --masks 1 --flip 0
WHEEL_STOP_FULL=1 python3 -m unittest discover -s tests -p test_forward_loom_wheel_stop.py
lake build Rule30.ForwardLoomBendWheelFilter
~~~

The [compiler](forward_loom_wheel_stop.py) uses a fixed auxiliary
00 packet to reconstruct the long western prefix by bit-parallel
temporal columns. It replaces that packet with the requested
input before the replay starts. The replay samples the entire
stationary column through the last possible report. The one-mask
patch has 11403646 cells. The optional test can take a minute.

Program length can grow without bound. At any turn only two
runtime bits occupy the queue. All mask locations and the final
release are installed initially. This gives a final-state test
for a finite computation. It does not recognize an unknown
halting time for an unrestricted cyclic tag system.
