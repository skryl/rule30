# Two counts drive a NAND at a fixed station

Place two independently chosen nonnegative counts a and b on opposite
sides of site zero. Place a separate bit V beyond the second count.
The counts decrease together. Their order decides whether Rule 30
uses V at a later gate.

* Physical site **0 becomes one** exactly when a and b differ.
* Sites **−1 and 0 show 01** exactly when a is greater than b.
  The same comparison is reported by **two consecutive ones at site 0**.
* At tick 4b+2, sites 0 and 1 hold complementary comparison bits.
  The next update overwrites site 1 with **NAND(a > b, V)**.

Both alarms are continuously enabled from the initial row. No extra
logic checks the time, contact order or count values. Only the NAND
readout uses a specified tick. The initial exteriors have periods two
and one. Changing anything farther east than the data field leaves
all these claims intact.

## Inputs and replay

~~~bash
make orbit_fast
python3 -m research transit_gauge 9 6 1
python3 -m research transit_gauge 6 6 1
python3 -m research transit_gauge 3 6 1
python3 -m unittest discover -s tests -p test_transit_gauge.py
lake build Rule30.TransitGaugeRelay
~~~

With increasing site numbers from left to right the finite patch is

~~~text
        west gap     site 0    east gap      data
... 10  1 0^(4a)       0       0^(4b) 1      1 V 0   00 ...
~~~

The first displayed one in the patch is at −1−4a. The last three
data sites are 4b+2, 4b+3 and 4b+4. Optional binary input after
them uses the replay argument `--tail`. Neither side needs the other
count to place any of its bits.

| a | b | V | First high at 0 | First 01 | Sites 0,1 at tick 26 | Site 1 at tick 27 |
| ---: | ---: | ---: | ---: | ---: | --- | ---: |
| 3 | 6 | 1 | 13 | Never | 01 | 1 |
| 6 | 6 | 1 | Never | Never | 01 | 1 |
| 9 | 6 | 1 | 25 | 25 | 10 | 0 |
| 9 | 6 | 0 | 25 | 25 | 10 | 1 |

“Never” follows from the proofs. The [replay](transit_gauge.py)
checks the indicated finite intervals. The [tests](../../../tests/python/transit/test_transit_gauge.py)
also run a separate diagnostic that flips site 2 on the gate input
row. This reverses the answer exactly when a > b. No ordinary run uses
a flip.

## Why the first two tests stay exact

Use single-cell counts m and n for the proof. At negative sites
place m zeros next to the station, then a one at −1−m. At every
position farther left set precisely the odd sites high. Place n
zeros to the right of site zero, followed by a one at 1+n. The
remaining eastern cells are arbitrary.

A direct local calculation gives the [decrement law](../../../Rule30/TransitGaugeSide.lean).
As long as both counts are positive their full representations
decrease by one each tick. At simultaneous arrival, the three
central bits are 101. The station and these two neighbors then
remain unchanged forever. At unequal arrival exactly one neighbor
is high. The first high at zero occurs one tick later, at
min(m,n)+1. This is an [exact simulation](../../../Rule30/TransitGaugeAlarm.lean)
of saturating decrements with a halt on asynchronous expiry.

If n+2 ≤ m, at tick n+1 the center is high and its left neighbor is
still low. Thus 01 appears for the first time. If m ≤ n+1 the entire
negative half has settled into an alternating row by the first
possible center high. Site −1 remains high permanently. This
[excludes every later 01](../../../Rule30/TransitGaugeOrder.lean). At a
high center, the next center bit is the complement of the left
neighbor. This proves the equivalent one-site temporal test.

## From unbounded comparison to local control

Take m = 4a and n = 4b. At tick n+2, a later west arrival gives
10 at sites 0 and 1. On a tie they give 01. If the west arrival
was earlier by at least three ticks, its first transient has
already settled into 01 by then.

Immediately following the east count's final one let the next
three bits be A, B and C. One decrement transforms the selector
A AND (B OR C) into its complement. On the active branch, after
the even number n of decrements and two more ticks, this original
selector appears as the raw bit at site 2. Choosing 1,V,0 makes it V.
Site 1 now has the neighborhood 10V, giving NOT V on the next tick.
In the inactive branch the neighborhood is 01 followed by anything,
giving one. See the [payload proof](../../../Rule30/TransitGaugeWord.lean),
[gate](../../../Rule30/TransitGaugeGate.lean) and [complete operation](../../../Rule30/TransitGaugeBoard.lean).

## Gates in series on one trajectory

There is another station at every site 4d for d between 0 and b.
It sees counts a+d and b−d, with the same data bit farther east.
The [station formula](../../../Rule30/TransitGaugeLine.lean) gives the physical
NAND at site 4d+1 and tick 4(b−d)+3. Consecutive gates are four
cells and four ticks apart. The comparison now tests a+2d > b.

The [relay proof](../../../Rule30/TransitGaugeRelay.lean) establishes a
dependency between these results. Suppose a value Q was written at
an earlier station. At any later station with a true comparison,
the arriving data cell holds NOT Q. The gate computes NAND of one
and that cell, reproducing Q. A false comparison instead forces
one, independently of Q.

This claim includes a diagnostic where **all cells from the earlier
output eastward may be replaced arbitrarily** at its write tick.
Only the replacement value of Q can affect the later gate. In the
open case changing it always changes the answer. The physical cause
is a front with the first three cells 110. Its fourth cell is Q.
Every step in the clear interval complements that fourth bit. The
earlier result reaches the next data cell after three such steps.

~~~bash
python3 -m research transit_gauge 9 6 1 --chain
python3 -m research transit_gauge 9 6 1 --change 5
~~~

The ordinary gates read `0000000` from east to west. The diagnostic
shows `0011111`. It samples station 5 before flipping its output.
The remaining five gates all change. Taking a>b and b arbitrarily
large gives arbitrarily long chains. The gates all face west and
their comparisons have a single threshold. The construction does
not give independently programmable decisions at each station.

## Limitation of the one-bit alarm

The [converse](../../../Rule30/TransitGaugeClass.lean) holds on **any** row.
Site zero stays low forever precisely on the all-zero row and the
equal-count rows just described, with arbitrary eastern suffix.
Indeed the first one to the east determines the matching western
half. Any different western half has a rightmost disagreement. That
disagreement advances one cell per tick and necessarily reaches
the station. With no one to the east the same argument uses the
all-zero row.

This characterization decides the one-bit alarm on finite patches
between arbitrary periodic backgrounds. It also explains why the
simple unbounded delay here cannot encode a general halting problem.
The comparison consumes the counts. Replacing them and branching
again on newly computed amounts remains open.

Lean names are in `Rule30.Transit.Gauge`. The main statements are
`Holds.first`, `classify`, `Holds.first_order`, `threshold`,
`physical`, `control`, `board.line`, `Copy.arrive` and `linked`.
