# Out and back to one raw cell

Site 149 holds a data bit. The entire initial control lies strictly
to its left. Every site to its right is free. For each instruction
choose a nonnegative distance parameter n and an operation S (copy),
I (flip), 0 or 1. After 6,940 + 2,020n ticks, the updated bit is
back at site 149 and the next instruction is ready there.

    python3 -m research compass_trip 0I 1S --bit 1
    python3 -m research compass_trip 3S --bit 0 --right 123456789
    python3 -m research compass_trip 0S --bit 0 --full

In the first run, site 149 starts at one, becomes zero at tick
6,940 and returns zero at tick 15,900. During the second instruction
the live data reaches a gate at site 214, outside the station.

## Where to look

All times in this table start at the current instruction. Let b be
the current value at site 149, choose n as above and put D = 6,940 + 2,020n.

| Time | Location | Observation |
|---|---|---|
| 838 | Base 0 | Count b |
| 1,769 | Base −321 | Count 2 if b = 0, count 1 if b = 1 |
| 1,769 + 820n | Base −321 − 120n | Count n+2 or n+1, respectively |
| 1,769 + 820n | Site −121 + 82n | Complement of b |
| 1,769 + 1,050n | Base −321 + 105n | Count 2 or 1 after subtraction of n |
| 4,079 + 1,050n | Three sites centered at 109 + 105n | 1, 0, complement of b |
| 4,080 + 1,050n | Site 109 + 105n | b |
| D − 1 | Sites 148 through 150 | d XOR m, m, b |
| D | Site 149 | d if m is one, otherwise b XOR d |

The last command fields (m,d) are (0,0), (0,1), (1,0) and (1,1)
for S, I, 0 and 1. Changing only site 149 of the input selects
the other path. The control and every other initial site can stay fixed.

## How the trip works

The [Compass](../overview/README.md) count ordinarily uses a westward signal for
zero and an eastward signal for every positive count. A perturbation
of 16 stock sites, XOR mask 12,487, turns both cases into eastward
signals, with exactly 202 sites of separation. With the same supply
on the left, zero produces two and every positive count produces one.

From a count c, a segment of 5n stock cells followed by a prepared
continuation gives c − n whenever n < c. This takes 230n ticks and
moves the base 225n sites to the right. The n increments and n
subtractions track the same freely moving eastward signal. The count
is its distance from the current base. The comparison gate uses the
actual difference in position to produce an ordinary Rule 30 bit.

A second perturbation, at sites −7, −6 and −5, transports the nonzero
flag to any site k − 6 for k ≥ 0. Two prepared cells apply any unary
operation there. The next register is then ready at k − 155. Taking
k = 195 + 15n after the earlier steps returns to the initial base.

## Composing reads

A finite sequence has the same left 101-cell stock, in the same
phase, for every program. With zeros on the right this needs a finite
patch. A repeated itinerary admits a fixed periodic left exterior that
can depend on the itinerary. Every use restores the station.

The [stationary scanner](../write/README.md) can insert an entire
itinerary between its write and reset. Its physical answer, originally
at site 296 on tick 953, reappears at site 296 after the sum of the
trip durations, with exactly the specified operations applied. After
another 1,681 ticks the same station can scan the evolving right
word again. A fixed periodic exterior supports this process forever.

These proofs transport one logical bit across an arbitrarily large
distance. The distance is programmed in advance. Simultaneously
retaining and actively addressing an unbounded number of independent
bits remains open.

## Proofs and replay

Under the namespace `Rule30.Rotor.Front.Pair.Compass.Port`,

* [CompassRelay](../../../Rule30/CompassRelay.lean) proves variable transport
  and [CompassRaise](../../../Rule30/CompassRaise.lean) proves the two-distance
  encoding and subtraction.
* [CompassDistance](../../../Rule30/CompassDistance.lean), [CompassReceipt](../../../Rule30/CompassReceipt.lean)
  and [CompassTrip](../../../Rule30/CompassTrip.lean) give the position, gate
  and return. [CompassStation](../../../Rule30/CompassStation.lean) proves
  `Trip.Station.signal` and `Trip.Station.step` on arbitrary input rows.
* [CompassJourney](../../../Rule30/CompassJourney.lean) proves `Trip.see`,
  `Trip.left`, `Trip.repeats` and `Trip.exterior`.
  [CompassRescan](../../../Rule30/CompassRescan.lean) proves the scanner
  interface, reset and repeated `Trip.signals`.
* [Python](compass_trip.py) and [JavaScript](../../../docs/compass_trip.mjs)
  prepare the same row. The browser entry point is
  `compassTripSeed(bit, [[n,op], ...], right, full)`.
  The default crop suffices for all table entries.
