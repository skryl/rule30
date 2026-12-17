# One fixed detector, two programs and a productive silent run

Use the [Runway](../flare_runway/README.md) installation and
sensor. To switch from appendants **1, ε** to **10, ε**, toggle
sites **42, 46, 47 and 53** on every input. Equivalently, replace
the 37-bit word z by `z ^ 0x831`. The marker, tape cells, length
cells, blank eastern tail and the 16-cell detector at 2578 through
2593 all stay in place. A one in slot 1 remains the mark.

On input **10**, the switch changes a reported grandchild to a
permanently silent orbit with infinitely many generated writes.
The queue follows the repeating pattern

~~~text
slot 0, 10   →   slot 1, 010   →   slot 0, 10   →   ...
~~~

At slot 0 it removes the one and appends 10. Slot 1 removes a
zero. From the second visit to slot 0 onward, each pair was
written by the previous visit. The motion proof covers every
command at its actual Queue date. The first five dates are
0, 4866, 4914, 316338 and 319410. At every later date the
detector continues to stay silent.

| Input | Initial program reports | Switched program reports | Switched marked tick and site |
| --- | ---: | ---: | --- |
| Empty | never | never | exhausted |
| 0 | never | never | exhausted |
| 1 | 3190 | 5394 | 610 at 676, generated |
| 00 | never | never | exhausted |
| 01 | 2779 | 12251 | 6 at 69, original |
| 10 | 27326 | never | productive forever |
| 11 | 5118 | 19825 | 4866 at 4932, original |

Each finite entry gives the sole tick of the stationary pattern
**1010001110011100**. In the second program, each of the three
successful physical heads can be separately flipped at the
listed tick and site. Each altered history loses every detector
report and every marked parse at the corresponding command time.
On input 1 the same two conclusions hold after flipping the
writer at tick 0, site 74.

## What the reader uses

At initialization, site 42 selects the appendant lengths.
Site 52 low means empty. Otherwise site 51 high means a singleton.
Site 74 gives the first bit, and the second is at site 63 or 66
according to the first bit. These six sites suffice to recover
the input, program and initial age. The external moving reader
uses period 2 and header site 77 in both cases. It reads the
appendant bits from the moving header. Because the two raw words
differ by a trailing zero, their lengths matter. The stationary
detector has no reader or timing input.

The switch is a finite choice of two programs. A search selected
the four physical selector cells. The simulation covers both
programs on all seven input tapes of length at most two, with
disjoint full histories. The steering cutoff at 28644 bounds
every positive report. Persistent writes on 10 continue beyond
that date. This construction leaves arbitrary input lengths and
unbounded positive arrival times open.

## Verification

Import `Rule30.CompassQueueFlareRunwayLiveResult`. In the
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway`
namespace, the main additions are as follows.

* `Programs.header`, `Programs.raw` and `Live.programCells` certify
  the six-site readout, raw Queue reports and exact switch.
* `Programs.simulation`, `Programs.single`, `Programs.initialized`
  and `Programs.correct` combine the two programs as a disjoint
  sum of configurations. `Programs.unique` separates all fourteen
  histories and all elapsed times.
* `Programs.contrast`, `Live.productive`, `Live.unbounded`,
  `Live.silent` and `Live.liveVisit` cover the unbounded run.
* `Live.exact`, `Live.commands`, `Live.singleReject` and
  `Live.directReject` cover all dates, moves and four vetoes.

~~~sh
lake build Rule30.CompassQueueFlareRunwayLiveResult
make orbit_fast
python -m research compass_queue_flare_runway_live
python -m unittest discover -s tests -p 'test_compass_queue_flare_runway_live.py'
~~~

The Python replay checks finite windows and an additional plate
period. The unbounded claims use the Lean proofs.
