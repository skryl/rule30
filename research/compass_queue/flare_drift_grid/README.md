# A swapped pair, a generated zero and a stationary clock

Run the cyclic tag program **(0, 01)** on m+1 copies of 01. Exchange
one pair at zero-based index i for **10**, or leave all pairs alone.
The [long 11 case](../flare_drift_scan/README.md) writes 001.
Here the short 10 writes **one zero**.

On the ordinary Rule 30 orbit, watch **site 2** for two consecutive
zeros from startup. With no swap the clock repeats `01111011111`
forever. With a swap the first double zero ends at

    1194 + 858 L     where L = 5m + 3 + 2i.

L is exactly the first empty command. On the firing branch the grid
also gives the number of commands remaining and the current phase,
including the empty row.

## One example

`python3 -m research compass_queue_flare_drift_grid 011001` uses m=2, i=1.
Every nominal pair rotates to the back until the swap. At command 6
all original bits are gone. At command 8 the generated singleton zero
has reached the head. Consuming it puts all ordinary pairs in phase
one. Each yields one zero. The remaining zeros drain.

| Command j | Tick | Tape | Station q |
| ---: | ---: | --- | ---: |
| 0 | 1194 | 011001 | 15 |
| 6 | 6342 | 01001 | 9 |
| 8 | 8058 | 00101 | 7 |
| 9 | 8916 | 0101 | 6 |
| 13 | 12348 | 00 | 2 |
| 15 | 14064 | ε | 0 |

The installer uses a common period-143 field. For **each** pair i
copy its second bit to site 597+429(5m+3+2i). The whole installation
changes at just one cell when a nominal pair is swapped. All other
sites, the exteriors and the observation rule are shared at a given
width. No simulation is used in the installer.

## How to read a row

At tick 1194+858j, start at station q=0 and walk east. The first low
at site 2+429q has q=L−j. On this same row, site 6+429q gives j modulo
two. On the live input all these first sites are high. A finite reader
can stop at q=7m+3. Only the optional grid reader uses those probes.
The halt detector checks a single column at every tick.

The [wave proof](../../../Rule30/CompassQueueFlareDriftGridMask.lean) tracks
eight-bit prefixes for seventeen ticks, including both possible
continuations at each step. [Route](../../../Rule30/CompassQueueFlareDriftGridRoute.lean)
and [Date](../../../Rule30/CompassQueueFlareDriftGridDate.lean) establish the
station values and first alarm. The [installation](../../../Rule30/CompassQueueFlareDriftGridWrite.lean)
permits later input requests. The first one wins. [Source](../../../Rule30/CompassQueueFlareDriftGridSwapRun.lean)
and [alignment](../../../Rule30/CompassQueueFlareDriftGridHalt.lean) match
the first empty command to the actual orbit. [Tests](../../../tests/python/compass_queue/test_compass_queue_flare_drift_grid.py)
compare the raw grid against an independent cyclic tag simulation.

This is a compressed signal for a single exceptional pair, with
placement tuned to the closed form for this family. The evolving
medium does not hold independently variable bits for all tape positions.

The [earlier Drift crossing](../flare_drift_meet/README.md) also
has a [four-bit proof](../../../Rule30/CompassQueueFlareDriftMeetPair.lean)
of the [15 then 8 keys](../../../Rule30/CompassQueueFlareDriftMeetCross.lean)
and permanent veto with a single moving contact.
