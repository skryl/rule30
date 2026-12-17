# A stationary alarm after a generated Queue read

A modified [Queue](../overview/README.md) board can pass a physical tap
to the fixed **01 at sites 0 and 1** detector. Its rule appends 1 when
it reads a one. The original tape has $a$ zeros, one variable bit $v$,
then $b$ zeros. The board uses two fixed backgrounds, a period of 155
on the left and zeros on the right. All execution is ordinary Rule 30.

On $v=1$ a one is appended, reaches the head and can be appended again
any prescribed number $r$ of times. The detector stays silent forever.
On $v=0$ the tape empties and the detector fires. The selected address,
read time and possible first alarm time depend on $a,b,r$ alone.

## A contact with a generated symbol

Take $a=b=r=0$. The ordinary Queue period is 64 ticks per strobe.
Its tap 5 is ray −21 in the original board and begins at absolute site
45,502 in the modified board. The ray moves right one cell per tick.

| Tick | Observation |
|---|---|
| 1,600 | On input 1 the append command finds the old empty marker. Tap 5 is one. |
| 3,648 | The pop test reads the newly generated one. Tap 5 is now zero. |
| 5,696 | Tap 5 is one again. |
| 5,824 | The stationary reader's moving head captures the tap at site 51,326. It reads zero for input 1 and one for input 0. |
| 134,155 | The first stationary 01 appears for input 0. It never appears for input 1. |

At capture the two rows are identical at **every cell strictly to
the left** of the contact. The distinction enters the common returning
controller through the sampled cell. A separate comparison flips only
that cell at capture, leaving every other cell intact. It reverses the
future detector verdict for either input. This comparison is diagnostic.
The ordinary runs require no changes to the evolving rows.

## What is preserved

Choose slot $j=3(a+b+1+r)$ and tap $k=j+2$. Keep the entire initial
Queue half-line at and to the right of this tap. Translate it and replace
the cells on the left with the [moving reader](../../watch/ray/README.md) rail.
For **every tick** the retained rays match the original Queue orbit
exactly. This follows from the triangular recurrence in the moving
frame. In particular the active header and every required band for
the designated commands are still present.

The proof supplies witnesses for Queue events on the modified board
itself. On the one branch these go through the append that generates
the selected head and the pop test that reads it. On the zero branch
they go through the positive terminal event. The proof does not extend
the simulation beyond its selected cut. Deeper taps can change.

## Why the common time works

Put $H=2^k$ and $D=2^{3a+1}$. The two initial clocks differ by $D$.
On the bare board find the first positive multiple $e$ of $D$ at
which tap $k$ is one. Such a multiple exists by time $H$, since the
initial zero complements after $H$ and $D$ divides $H$. Thus the tap
is zero at $e-D$ and one at $e$.

Let $s$ be the initial clock of the tape with $v=1$. Set the capture
strobe to $3H+e-s$ on **both** boards. Their clocks then read
$3H+e$ and $3H+e-D$. Three more half-periods complement both tap
values, giving precisely zero and one. On the branch with the
generated symbol, the three earlier observations occur at clocks
$H$, $2H$, $3H$. The first belongs to the command's search for the
old terminal. The second belongs to the actual pop of the generated
head.

The left patch depends on the input. The inverse reader construction
uses the earlier physical boundary history to reach a common controller
at capture. The delay and read depth are programmed in advance.
This is a stationary output for a restricted family with a preselected
read. Recognizing arbitrary halts after an unknown number of commands
remains open.

## Verification

Import [StationCode](../../../Rule30/CompassQueueStationCode.lean). The main
namespace is `Rule30.Rotor.Front.Pair.Compass.Queue.Station`.

* [Station](../../../Rule30/CompassQueueStation.lean) proves the preserved
  half-line and alarm. [Gate](../../../Rule30/CompassQueueStationGate.lean)
  proves the common controller and the single-cell comparison.
* [Band](../../../Rule30/CompassQueueStationBand.lean) and
  [Event](../../../Rule30/CompassQueueStationEvent.lean) transfer the original
  physical Queue command witnesses down to the cut.
* [Clock](../../../Rule30/CompassQueueStationClock.lean) and
  [Choice](../../../Rule30/CompassQueueStationChoice.lean) construct the common
  capture time. [Travel](../../../Rule30/CompassQueueStationTravel.lean),
  [Write](../../../Rule30/CompassQueueStationWrite.lean) and
  [Read](../../../Rule30/CompassQueueStationRead.lean) track the new symbol and
  prove the later reading. `Choice.detects` and `Choice.unbounded`
  cover the single fixed encoding and all requested delays.

~~~sh
make orbit_fast
python3 -m research compass_queue_station --replay --diagnostic
python3 -m research compass_queue_station --before 1 --after 1
python3 -m unittest discover -s tests -p test_compass_queue_station.py
~~~

The full replay checks the preserved strip through capture, the common
left part inside the detector's remaining light cone and every stationary
sample through 65 ticks past the possible first alarm. The diagnostic
option runs the one-cell change separately. The default arithmetic
check avoids building the long return rail. Time and space grow rapidly
with the chosen depth. Infinite silence follows from the Lean proof.
