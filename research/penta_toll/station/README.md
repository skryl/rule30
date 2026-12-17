# A stationary one-cell feedback line and a fixed halt detector

[Station.stationary](../../../Rule30/PentaTollStationUniversal.lean)
gives the full reduction from two-counter programs with a single
external delayed OR. The sending and receiving cell is **site −1**
on the same movie that carries the continuously tested halt alarm.
The line receives no labels, mask, direction bit, source state, or
halt information. Each high on a send tick is copied once.

This is an **assisted** machine. The unbounded memory and scheduling
of the line are additional resources. The reduction does not construct
them in ordinary Rule 30.

## Exact update

Let P = 69,537 and let D = 20R, where R is the fixed interpreter's
slot count in [Pitch](../../penta/pitch/README.md). N is the positive multiple
of R giving the length of the initial slot string. Turn k starts at
tick Pk. Read site −1 eight ticks later.

    send time s(k) = Pk + 8
    delivery a(k)  = PD(k + N)
    voltage(t)     = 0 unless t = a(k), then movie(s(k), −1)
    movie(t+1, i)  = Rule30(movie(t), i) OR (i = −1 AND voltage(t+1))

The [line](../../../Rule30/PentaTollStationTime.lean) is strictly causal.
[Driver.changed](../../../Rule30/PentaTollStationCopy.lean) proves both
directions of the stronger statement that exactly the high deliveries
change a cell. At each arrival the ordinary update would give zero,
so the receiving cell equals the earlier sample exactly.

The initial row is computed from the control table and the finite
input alone. The [seed proof](../../../Rule30/PentaTollStationSeed.lean)
uses a disconnected trajectory to certify an eventually periodic
western half and a blank eastern tail beyond the eight packet bits.
The bound on the finite encoding is enormous. No terminal time, list
of future pulses, or future computation appears in the construction.

## Where the mask went

A [Toll](../overview/README.md) turn always returns a packet to sites 0
through 7. Use D such turns per Pitch slot. In the following table
q is the incoming phase and b is the slot bit. Columns are in order
00, 01, 10, 11 for the pair (q,b).

| Mode | Four packet states | Cell −1 at tick 0 | Cell −1 at tick 8 |
|---|---|---|---|
| Entry | 0,0,1,1 | b | 0 |
| Report | 0,2,1,3 | 0 | 0 |
| Low | 0,4,1,3 | 0 | b AND NOT q |
| High | 0,3,1,4 | 0 | b AND q |
| Quiet | 0,3,1,4 | 0 | 0 |

For Quiet, [key 148921](../../../Rule30/PentaTollStationMute.lean)
followed by three clocks suppresses the state-4 high without
merging any of the four operands. Each mode has a nine-command
header that leaves four distinct states, followed by a map from
those states to the four labels of the next mode. The maps, the
header type and the label assignments are periodic control data.
Only an Entry may take a high at tick zero.

[Selection](../../../Rule30/PentaTollStationSelect.lean) uses Entry at
offset zero and Report at offset one on a halt-eligible slot.
Low and High occupy the possible child offsets for phases zero
and one, respectively. Their residues modulo five are 4 and 2.
Quiet fills all remaining positions. At slot end the map returns
q XOR (b AND toggle). The [induction](../../../Rule30/PentaTollStationRun.lean)
matches the complete raw sequence of 8-tick pulses to the actual
admissions. In particular the k-th pulse is exactly the bit of
Pitch slot k+N, including blank slots.

## Continuous alarm

At every tick test the 18,447-cell Toll plate starting at site
−23,669. Equivalently test its 18,080-tick word or the 39 sparse
taps at site −5,590. All three detectors on this same movie agree
on every start tick. None needs the turn numbers or input length.
[Driver.reading](../../../Rule30/PentaTollStationRead.lean) proves that
a match starts exactly at PDj + 11,235 for a genuine reporting
Pitch slot j. Such a match exists if and only if the given machine
terminates, in which case matches recur arbitrarily late.

For the spatial detector an intervening delivery can change a
later row used to check a vertical word. To rule out a false alarm,
[localMatch](../../../Rule30/PentaTollStationPlate.lean) continues the
candidate row with the next delivery suppressed, recovers the
current launch from that legal two-turn window, and transfers the
conclusion back to the original start tick.

## Reproduction

```sh
lake build Rule30.PentaTollStationUniversal
make preload_fast orbit_fast
python3 -B -m unittest discover -s tests -p test_penta_toll_station.py -v
python3 -B -m research penta_toll_station 1
python3 -B -m research penta_toll_station 1 --disconnect
```

The [raw replay](penta_toll_station.py) is a five-card circuit
test with D = 2 and N = 1. It exercises the same physical cards
and line at reduced scale. The universal instance is covered by
Lean. The two sampled line bits precede the first possible arrival.
For input one the high at tick 69,545 changes only cell −1 at
tick 278,148. The first alarm starts at tick 289,383. Disconnecting
the line preserves the outgoing high and suppresses the alarm
in this test. The replay checks all complete available windows of
both temporal detectors and the spatial plate at each launch.
