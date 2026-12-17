# One fixed Station background and one fixed line

[Station.coupled](../../../Rule30/PentaTollStationCoupled.lean) takes any
film with the [Station](../station/README.md) update, one common
starting row, and the specified extra input at site −1. For every
two-counter program and initial state the alarm fires precisely
on termination. It then fires arbitrarily late. The stationary
spatial and sparse detectors agree at every start tick.

The result still assumes assistance at site −1. The whole Rule 30
row, all sites of both tails, the dilation and its delay are now
independent of the instance. **Only a finite set of highs on the
return line changes.** The [row](../../../Rule30/PentaTollStationStock.lean)
comes from programming every entry low. It has a finite encoding
with one eventually periodic western tail and an eastern zero tail.
The [update](../../../Rule30/PentaTollStationDriven.lean) uses the OR of

* the raw bit at site −1 on tick Pk + 8, delivered at PD(k + R)
  for each k starting at zero,
* a finite preload on the same return channel, with bit j delivered
  at PDj.

Here P = 69,537, D = 20R and R is the interpreter's fixed label
period. The first preload bit is always zero, so tick zero needs
no external write. At each high arrival the ordinary update at
site −1 would have written a low. [Driven.changed](../../../Rule30/PentaTollStationVisit.lean)
proves that precisely the high arrivals change a cell.

## Why a fixed delay works

In [Pitch](../../penta/pitch/README.md) the initial string occupies N slots,
with N a positive multiple of R. Move every initial high from
slot j to slot N+j. All other preload slots stay low. The first
possible generated high now arrives at slot R+DN or later, well
past the final preload slot 2N−1.

For the proof define an embedding E of *all* original slots by

    E(j)          = N + j                         for j < N
    E(N + Dj + h) = R + D E(j) + h               for 0 ≤ h < D

[Driver.separation](../../../Rule30/PentaTollStationLift.lean) proves E
strictly increasing. As D and N are multiples of R, the residue
modulo R is unchanged. Consequently every original slot keeps its
label and all potential child offsets. Every gap stays low and has
no effect on the carry register. [Driver.preserved](../../../Rule30/PentaTollStationPad.lean)
proves the exact equality of phases at all embedded positions.
[Driver.either](../../../Rule30/PentaTollStationSpread.lean) then accounts
for every high in both directions. There is no test for membership
in the image of E during execution.

The [detector proof](../../../Rule30/PentaTollStationCommon.lean) gives the
exact start ticks PD E(j) + 11,235 for original reporting slots j.
The detector itself runs every tick without these dates.

## Replay

```sh
lake build Rule30.PentaTollStationCoupled
python3 -B -m research penta_toll_station_coupled --x 1
python3 -B -m unittest discover -s tests -p test_penta_toll_station_coupled.py -v
```

The [sparse replay](penta_toll_station_coupled.py) uses the transfer
program with R = 2,076 for all inputs. It evolves the eight-tick
contact at each relevant card and skips the silent gaps. It uses
symbolic card transitions between those contacts. The tests compare
against the original Pitch dates and independent Triad execution.
For X = 1, Y = 0 the first nine sweeps are silent and the next
three each report ten times. The [five-card test](../station/penta_toll_station.py)
checks full raw evolution on a small stationary line circuit.
