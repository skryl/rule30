# A marked child and a marked grandchild at one detector

Read **1010001110011100 at sites 2578 through 2593**, increasing
site order, on every ordinary Rule 30 tick. Install 79 cells at the
same location on all seven input tapes of length at most two. Each
positive input has exactly one report. Four distinct dates arise
from the same installation rule.

Use cyclic appendants **1, ε**, starting at slot 0 and marking a
one at slot 1. The first successful command reads an original
letter on 01 and 11, a generated letter on 1, and a second-generation
letter on 10.

| Tape | First marked command | Its physical tick | Its physical site | Only detector hit |
| --- | ---: | ---: | ---: | ---: |
| Empty | none | | | never |
| 0 | none | | | never |
| 1 | 1 | 98 | 164 | 3190 |
| 00 | none | | | never |
| 01 | 1 | 6 | 69 | 2779 |
| 10 | 3 | 7090 | 7140 | 27326 |
| 11 | 1 | 770 | 836 | 5118 |

The report at 27326 comes more than 20000 ticks after the
successful trial, over 4500 sites to its west. The physical
detector has no timing input and uses no reference rows. An
external [Queue](../overview/README.md) reader, with period 2, header
site 77 and age `launch(0,w)`, verifies the raw commands on the
same orbit. It does no work for the detector.

## What happens on 10

| Command | Tape | Tick | Site | Physical bit | Operation |
| ---: | --- | ---: | ---: | ---: | --- |
| 0 | 10 | 0 | 74 | 1 | Write a one |
| 1 | 01 | 770 | 836 | 1 | Test zero and miss |
| 2 | 1 | 818 | 878 | 0 | Read the previous write and append another one |
| 3 | 1 | 7090 | 7140 | 0 | Read the second-generation one and mark |

At tick 770 site 830 carries the first generated letter. It is
already present while site 836 supplies the missed trial. The
moving reader consumes it 48 ticks later at site 878. The two
successive generated letters have distinct roles. The physical
polarity of a head depends on its address and clock.

## Nine independent checks of causal dependence

In each separate diagnostic, flip only one indicated cell on its
specified tick. The altered orbit has **no stationary hit at any
time**. The original Queue reader also has no marked parse at the
time of the original successful command, even if it tries other
addresses or tapes. Each ordinary simulation runs unchanged.

| Tape | Individual (tick, site) flips |
| --- | --- |
| 1 | (0, 74), (98, 164) |
| 01 | (6, 69) |
| 11 | (770, 836) |
| 10 | (0, 74), (770, 836), (770, 830), (818, 878), (7090, 7140) |

On 10 the change to site 836 at tick 770 leaves the later site
7140 at tick 7090 **unchanged at zero**. The changed upper band
rules out a valid launch. In general a rightmost difference at
tap k with k below the new command address permits a parse only
at address k. Here k is 4. A separate comparison at ray 64 rules
out that last possibility. This example separates the observed
outcome from a test of the child cell alone.

Also, changing site 74 initially on 11 gives exactly the 01 row.
The detector date changes from 5118 to 2779. Changing just site 66
on 10 gives 11 and replaces the second-generation success with
a direct one. These two input substitutions are outside the nine
suppression tests.

## Direct placement

Use the same [steering background](../../quick_library/steer/README.md) as
[Duet](../flare_retry_duet/README.md). For i below zero take
bit i mod 137 of `0x616731d99ced277392fc8e7f03e9c0c217`. Use the
32 low-bit-first cells of `0xaa9c7f2a` at 0 through 31, followed
by ten zeros. Put the following 37-bit word z at sites 42 through
78, lowest bit first. Set every higher cell to zero.

~~~python
def pair(a, b):
    return 0x1e5f68ec78 ^ (a << 32) ^ ((1-b) << (24 if a else 21))
~~~

| Tape | z |
| --- | --- |
| ab | `pair(a,b)` |
| a | `pair(a,1) ^ 512` |
| Empty | `pair(0,1) ^ 512 ^ 1024` |

Site 74 is the first bit on every nonempty input. The second bit
on a two-letter input occupies site 63 when a is zero and site 66
when a is one. Those addresses are the actual moving tap origins.
The singleton and empty encodings use the additional length cells
at sites 51 and 52. The encoder never simulates the input or
prepares a western inverse strip.

## Proof and scope

The steering marker advances one cell every eleven ticks. It
fixes the boundary at site −11 and eventually leaves only the
periodic plate over the whole detector window. The proof scans
every tick before 28644 with packed Rule 30 arithmetic. A Lean
elaborator proposes packed intermediate rows every 1024 ticks.
The kernel verifies each block, including every intermediate
detector result and its ending row. The same method covers edits.
At all ticks from 28644 onward, none of the 137 plate phases has
the alarm word there.

This is a bounded family with a physical cutoff. A finite search
selected the window and word. The simulation relates all actual
Queue commands through the first mark or exhaustion. Exhaustion
then gives one-tick idle steps. It does not assert a report for
each later mark on the continued source. In particular 11 has a
later mark in its continuation. All three negative inputs here
exhaust. Handling arbitrary lengths, unbounded arrival times and
productive silent inputs together remains open.

Import `Rule30.CompassQueueFlareRunwayResult` for the
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway`
namespace. The main results are as follows.

* `exact`, `firstReport`, `commands` and `alarmRaw` give the detector
  history and the independent raw Queue interpretation.
* `initialized`, `single` and `correct` certify the single-valued
  simulation for every tape of length at most two. `unique` separates
  full snapshots across all seven inputs and all elapsed ticks.
* `singletonSites`, `directSites`, `descentSites` and `intermediate`
  locate the physical command cells.
* `singleReject`, `directReject` and `descentReject` certify the nine
  diagnostics. `onlyAddress` and `retained` cover the upper-band
  obstruction and the unchanged child cell.

~~~sh
lake build Rule30.CompassQueueFlareRunwayResult
make orbit_fast
python -m research compass_queue_flare_runway
python -m unittest discover -s tests -p 'test_compass_queue_flare_runway.py'
~~~

The independent Python replay checks the exact finite light cones
through one additional steering period. The eternal claims use
the Lean proofs.
