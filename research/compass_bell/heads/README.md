# A three-head Bell receiver

Three read-only heads on the ordinary [Bell](../overview/README.md)
space-time diagram can find every marked instruction for any fixed
table and terminal payload. Each head can move one cell left or right
on its row, hold, or move one tick and one cell to the right together.
The only input to the finite control is the bit under a head.

The receiver starts all three heads at ray −2. It never tests a
coordinate, copies a position, measures a distance or moves a head
backwards in time. Every marked sample is a single cell on ray 9.

This is an **external receiver**. Heads can be arbitrarily far apart
in time and can make arbitrarily long horizontal scans. Their time
positions store unbounded information. The fixed control knows the
table. The gate can pulse between the selected samples. A direct
local halt signal and Rule 30 universality remain open.

## Reading one record

Use the [Duet](../duet/README.md) strobe of 32 ticks. At a strobe
the source on ray −2 reads one. Below it the first one lies at a tap
determined by the exponent of two in the absolute strobe index.

Move heads X and Y left together. Compare them while Y sees zeros.
At its first one save X's bit as well. Move both right together until
Y sees another one. They are now back at the source. The equality
flag tells whether X's blank run reaches Y's. If the flag is set
and the saved bit is zero, X strictly beats Y.

Hold a reference head at the current record. Advance a trial head
one strobe at a time until it strictly beats the reference. Pin it
and move the reference forward until its blank run reaches the
trial's. All intervening runs were shorter. The first reach therefore
puts both heads at the winning record without testing their positions.

Take successive record pairs until the colour on rays 7 through 11
changes by +1 or −1 modulo 13. The second record of the pair is the
delayed row of the next tape suffix. Its colour already determines
emptiness, given the slot parity. The trial head can sample the
original head bit and then the physical NOR during the first strobe
of its next movement. The sample is 21 ticks into the strobe on even
instructions and 7 on odd ones.

## Reusing the spare

Before the first actual write the third head follows the reference.
At that first write leave one head on the surviving suffix. The other
two now read to the end without appending, ending at the auxiliary
power of two $H$ from Duet. Both heads arrive there together. Later
writes already have the third head at $H$. The spare simply moves
from the survivor at $s$ to the first row reaching the third head's
blank run. Since $0<s\le H$, this first reach is exactly $H$.

Hold the spare at $H$. Advance the auxiliary one strobe at a time to
the 63rd new reach of the spare. These reaches are exactly the
multiples of $H$, so it arrives at $64H$. The main advances in the
[fixed Duet cadence](../duet/README.md#writing-an-appendant) on
those steps. Its new position $y$ satisfies $H\le y\le64H$.

The last operation uses all three heads. Compare the spare with the
main while the auxiliary sees zeros. This tests agreement in a band
of period $64H$. The first agreement while advancing the spare from
$H$ is exactly at $y$. Both main heads are ready to read the updated
tape, and the auxiliary is in place for a later write. Repeat for
each remaining bit of the appendant.

## A limit for two clocks

Consider the exact transfer on the entire range of positions
$1\le x\le H$. The requested return moves the first clock to $x+a$
for one fixed $a<63H$ and the second from $H$ to $64H$. Suppose
two monotone clocks have $n$ control states and can observe only
their colours modulo 13 and the ordering of their blank depths.

Changing the initial auxiliary time from $H$ to $4096H$ leaves
all those observations unchanged until **both** clocks reach multiples
of $H$ simultaneously. Before that event, either the auxiliary
valuation stays unchanged or the other one is strictly smaller than
both possible auxiliary valuations. The colours agree because
$13$ divides $4095$.

The two transfers require different auxiliary advances, so each
smaller run must reach such a simultaneous event. Both coordinates
are then at most $64H$. There are at most $65^2 n$ combinations of
coordinates and state at these events. If $H>65^2 n$, two starting
values of $x$ must share one combination. Determinism forces them to
end at the same position, contradicting the required $x+a$.

This obstruction concerns a fixed starting control state, this exact
full-range transfer, and this limited two-clock interface. A different
transfer, additional raw observations or a smaller set of input
positions could change the conclusion.

## Replay and proof

Run the tests and the full compact physical replay with

```sh
python3 -m unittest discover -s tests -p test_compass_bell_heads.py
python3 -m research compass_bell_heads
```

For rules `1`, empty, empty, empty, mark 1 and tape `1`, the original
one causes a new one to be appended. The new one activates the gate.

| Main strobe | Third head strobe | Gate tick | Gate site | Bit | Gate |
|---:|---:|---:|---:|---|---:|
| 1 | 1 | 53 | 62 | 1 | 0 |
| 52,313 | 64,729 | 1,674,023 | 1,674,032 | 1 | 1 |
| 56,537 | 64,729 | 1,809,205 | 1,809,214 | Empty | 0 |

Across these three visits the reader made 13,953,027 bit reads
and reached 52 cells below the source. The native AVX-512 runner
independently replayed the moving strips at every observed tick.

[Scan](../../../Rule30/CompassBellHeadsScan.lean) and
[Walk](../../../Rule30/CompassBellHeadsWalk.lean) prove the local comparisons
and the meeting of the heads.
[Read](../../../Rule30/CompassBellHeadsRead.lean),
[Pace](../../../Rule30/CompassBellHeadsPace.lean) and
[Transfer](../../../Rule30/CompassBellHeadsTransfer.lean) prove the pop and
timed bit transfer, including realignment.
[Write](../../../Rule30/CompassBellHeadsWrite.lean),
[Run](../../../Rule30/CompassBellHeadsRun.lean) and
[Visit](../../../Rule30/CompassBellHeadsVisit.lean) establish the simulation
invariant and exact sampled alarm on one orbit for every table,
payload and input. The finite control is described by operational
relations with time indices used in the proof. [Pair](../../../Rule30/CompassBellHeadsPair.lean)
and [Limit](../../../Rule30/CompassBellHeadsLimit.lean) prove the two-clock
obstruction independently.
