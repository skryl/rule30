# The same detector through infinitely many growing transfers

One 51-label two-counter machine uses the same binary launch and
stationary 0011 detector as the [halving program](../counter_rates/README.md).
If its terminal bit is high, the machine now increments X and
starts a second loop. It transfers X into Y at rate one, then Y
back into X at rate three, repeating forever on the same trajectory.
The successive X amounts are 1,3,9,27,… with no second input,
fresh installation or stopping horizon.

At each direction change a Rule 30 write selects the next payment
rate. The high-to-low write also controls the stationary detector
under a one-cell intervention. After **any number of growth rounds**,
change only that just-written cell. This selects the high payment
with the same two source registers and releases the original 0011
at a proved delay. No other cell needs to be adjusted.

The unedited growing continuation is always silent. An ordinary
halt occurs only if the preliminary program stops. The late release
is a causal test of the physical interface, with no claim of a
correct growing continuation after pressing it.

## The recurring marker

Write L for the number of preliminary instructions and n = 8L.
The original socket survives every tick after a high terminal date L.
Let E = 8 + 13n. At the following phases, measured from L modulo
eleven, the periodic material at E is replaced by a known bit.

| Current rate | Phase | Ordinary bit at E−143d for d positive | Bit at E | Output one tick later |
|---|---|---|---|---|
| One | 5 | 1 | 0 | complement of the bit at the probe, written one site right |
| Three | 9 | 0 | 1 | complement of the bit at the probe, written at the probe |

For the first phase the right neighbor is 1. For the second the
left neighbor is 1 and the right neighbor is a second copy of the
probe. These three physical sites implement both rows of the table
by the ordinary local rule. They work for arbitrary upper data
beyond the high terminal.

An incoming rate bit b is low for one and high for three. A probe
at E−143d reads b exactly at d = 0. The written bit therefore
preserves b at positive distance and reverses it at contact. After
the high return the output at E is zero. This is the leftmost
difference from the periodic reference at phase ten. Changing it
to one places the trajectory directly into the returning wave at
phase two. Its first 0011 at sites −2 through 1 follows exactly
26n + 16 ticks later.

## The moving observer

The later source has two directions, two rates and four instruction
phases. A phase is either DECJZ on the sender or a count of one
through three pending INCs on the other register. At a successful
test, the written bit chooses how many INCs to issue. The zero
exit reverses the direction and uses the written bit to set the
next rate.

The observer retains that finite control and three integer
positions. For sender S, receiver R, rate k and p pending INCs,
their interpretation is

```text
active = E − 143 ((k + 1) S + p)
slow   = E − 286 R
quick  = E − 572 R
```

The registers are recoverable from the positions. A normal step
takes 572 ticks. Move the active probe right 143 sites. On an INC
also move the two candidates left by 286 and 572 sites. At zero
the fresh output selects one of the candidates as the next active
probe. The previous active probe is already at E. Return the unused
candidate by 143 sites every 143 ticks until it reads the same
marker. Allow four further ticks for a high selection or seven for
a low one. These delays align the next read with its correct phase.

All three positions admit speed at most one after exchanging roles.
The return test sees the edge exactly when the unused position
arrives. The observer still coordinates three possibly distant
positions, with receiver counts represented by their separation.
It reads the orbit and writes no cells. The stationary detector
itself needs none of these measurements.

## Replay

```sh
lake build Rule30.CompassGrowthCounterRatesJointLate
python3 -m research compass_growth_counter_joint 0 0 --rounds 2 --backend python
python3 -m research compass_growth_counter_joint 0 0 --rounds 2 --press --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_joint.py'
```

Start with X = Y = 0 and the initial high label. The five preliminary
ticks give a continuing decision. The first growth instruction is
sampled at tick 10. The first four zero tests are at 1154, 3732,
8887 and 16613. The unedited run is silent forever. The second
high-to-low write occurs at tick 16614 at site 528. That site
normally chooses the one-unit rate with X = 9 and Y = 0.
Changing only it selects three and gives the first stationary
hit at 17670.

Python reserves observation windows on the exact light cone, then
replays the observer from actual measurements. It checks every
return probe, every source instruction and every detector tick
through the requested interval. The horizon affects only the replay.

## Proofs and scope

The arithmetic loop is infinite and its transfer amounts grow.
The initial decision still settles the entire unedited halting
problem. All high continuations are protected by the same socket.
The alternating rates are forced in the growing phase. A controller
that allows a later unedited zero test to choose between continuing
and reporting a halt is still needed.

The following names are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates`.

| Results | What they prove |
|---|---|
| [Beacon.Armed.recurs and Marker.signal](../../../Rule30/CompassGrowthCounterRatesBeacon.lean), [Armed.scan](../../../Rule30/CompassGrowthCounterRatesProbe.lean) | Repeated discrepancy, fresh raw gate and stationary wave |
| [Task.step](../../../Rule30/CompassGrowthCounterRatesOrbit.lean), [recovered](../../../Rule30/CompassGrowthCounterRatesCursor.lean), [VisitAt.stream](../../../Rule30/CompassGrowthCounterRatesObserver.lean) | Explicit table and three-position readout |
| [Beacon.rounds](../../../Rule30/CompassGrowthCounterRatesGrowth.lean), [VisitAt.release](../../../Rule30/CompassGrowthCounterRatesRelease.lean), [speed and resetScan](../../../Rule30/CompassGrowthCounterRatesSpeed.lean) | Triple growth, recurring one-site sensitivity and motion bounds |
| [Joint.program](../../../Rule30/CompassGrowthCounterRatesJoint.lean), [continued](../../../Rule30/CompassGrowthCounterRatesJoin.lean), [simulation and correct](../../../Rule30/CompassGrowthCounterRatesJointSim.lean) | One combined machine, launch and fixed detector |
| [Joint.late_return and release](../../../Rule30/CompassGrowthCounterRatesJointLate.lean) | Arbitrarily late actual return instructions and the detector edit |
