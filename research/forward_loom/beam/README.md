# A delayed stream between fixed sites

One stationary site can deliver **every bit it issues for w ordinary
ticks** to a second fixed site after a delay of 2^w ticks. All the
writes finish before the first read. Even arbitrary changes at and
west of the writer on every tick are allowed. The region east of
the writer starts blank and follows Rule 30.

[Delay](../../../Rule30/ForwardLoomBeamDelay.lean) proves this simultaneously
for every receiving site at distance m · 2^w, m ≥ 1. A write is the
actual value present at the writer on the given tick, including any
diagnostic change. Its receipt is that same value at the new site
exactly one flight time later. Later writes cannot spoil it.
[Packet](../../../Rule30/ForwardLoomBeamPacket.lean) gives a fully autonomous
example on a blank background. A width-w patch ending at −2^w sends
any w-bit word. Site 0 stays low until tick 2^w, then reads the word.

This is a fixed-delay first-in first-out channel of arbitrary finite
capacity. It has no pause, random access or independent read control.
The physical implementation uses the right-moving triangular frame.
A bit on the jth ray behind a blank front depends only on itself and
the two rays ahead. Its period divides 2^(j+1) by [Cascade](../../../Rule30/Cascade.lean).
The moving front brings the actual value back to each chosen site,
even though its intermediate cells need not equal that value.

## An entire stream of generated answers

For [Selvedge](../selvedge/README.md) computations, fix a width
parameter w and a number p of flights. Write

    D = 101 · 2^(w+11)
    station r at site −rD, starting at tick (p−r)D,   p ≥ r ≥ 0.

Thus station p starts immediately and station 0 receives the final
stream. Each station has a stationary register. No bits are supplied
after initialization. The two exteriors are the same period-101
stock on the west and zero on the east, for every size and input.

[Beam](../../../Rule30/ForwardLoomBeam.lean) pulls back the intended initial
Selvedge row y over pD ticks, with the right edge initially at most
10−pD. Site j relative to station r at local tick t then equals y's
ordinary evolution at site j and tick t whenever j ≥ t−w. At the
last station the **entire** row is y at tick pD. The installer uses
the input and instructions, without generating the answers.
[Station](../../../Rule30/ForwardLoomBeamStation.lean) proves both standard
Nine detectors quiet during the approach and exact on the exposed
region. At the final station the proof covers every tick forever,
including windows straddling arrival.

For any m adjacent cells of the second Rule 110 update, choose

    w ≥ 356323(m+4) + 4964.

[Sweep](../../../Rule30/ForwardLoomBeamSweep.lean) takes only the m+4 input
cells in the needed interval. At each station, for k < m and
t = 356323(k+4), relative to its own start, it gives the following
ordinary contacts. Position j is the first requested output.

| Local tick | Site | Value |
| --- | ---: | --- |
| t | 7 | first update at j+k−1 |
| t | 4 | complement of first update at j+k |
| t+147444 | 7 | first update at j+k+1 |
| t+184305 | 4 | complement of second update at j+k |

The entire stream of new first-layer values at site 7 is on its way
before any later station starts. One can vary arbitrarily many of
these results independently, by spacing independent input pairs
three sites apart. The proof also preserves the actual alarm for
each positive second-layer result. The whole exposed computation
recurs alongside its data. The update depth is still two.

## One generated bit changes a later head and its alarm

Use the fixed [Bobbin](../../forward_loom_bobbin/overview/README.md) cyclic tag program,
n = 5d+8, H = n+1, K = 5H+d+1. Choose any finite m blocks and
let B(k) = 24574 + 86009k. To cover all blocks take w ≥ B(m)+4964.
These parameters specify the extent of the computation and its
delay. They do not choose a pulse time or distinguish live and
exhausting inputs.

[Input](../../../Rule30/ForwardLoomBeamInput.lean) needs just one common
initial field. X has a high at site 5−pD. W clears **only that
site**. At every station [Tap](../../../Rule30/ForwardLoomBeamTap.lean)
identifies the five timed head, append-enable and padded payload
contacts per block with the actual source commands. These contacts
are external readings. The following alarms are physical.

* On X neither detector at the final head ever fires.
* On the one-cell W variant, through any t with t+4964 ≤ pD+w,
  both detector starts are exactly pD+B(k)+952 for k < m with
  the actual tape empty after 5k commands. In particular if m > K
  the **first start** is exactly pD+B(K)+952. These are the fixed
  4,580-site word on −4964 through −385 and the fixed 4,096-tick
  word at −869, with a missing high at offset 486.
* With a separate full inverse installation for W the same detector
  description holds forever, by [Tag.finish](../../../Rule30/ForwardLoomBeamTag.lean).
  That comparison allows different western patches.

A further experiment starts with the unchanged live X run. At
any station r choose any age l from 0 through n with H+l < m.
Invert the single value at site 7−rD at tick (p−r)D+B(H+l).
The source queue there is P^(n−l) Y P^l. The changed fourth bit
turns Y into Z. [Trigger](../../../Rule30/ForwardLoomBeamTrigger.lean)
proves the new register represents that branch. The final head
actually receives the change rD ticks later. Site 7 holds it at
every remaining return through age n. When that record reaches
service, both the head and the append-enable cells for its fourth
digit at the final station change from zero to one. The detector
starts obey the same criterion and first date as the one-cell W
variant above. [Opening](../../../Rule30/ForwardLoomBeamOpening.lean)
excludes earlier starts even when the detector window straddles
the diagnostic edit or its delayed arrival.

These statements distinguish an ordinary input choice from a
diagnostic edit. There is no assertion about arbitrarily late
extra alarms outside the chosen window for the one-cell W variant
or the edit. The older P records in this particular program still
share their payload. The station spacing grows exponentially, the
finite control length is set at installation, and no autonomous
unbounded work queue or universality follows.

## Compact raw replay

    python -m research forward_loom_beam 11101101 --passes 3 --spare 1101101101110011
    python -m research forward_loom_beam 11101101 --passes 3 --flip 1 5
    python -m unittest discover -s tests -p test_forward_loom_beam.py

The first example reads 11101101 at sites −768, −512, −256, 0
starting at ticks 0, 256, 512, 768. The second changes site −512
at tick 261. All three stations from that one onward read
11101011. The tests include independent earlier writes on
consecutive ticks, a western preimage, and every one-site edit
of the short example. The compact replay uses the simple 2^w
spacing with a blank eastern tail. The much larger Selvedge
cases above are symbolic Lean proofs.
