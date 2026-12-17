# Following the next free Queue digit

A moving pair of adjacent cells now tracks **the first variable bit
of the next free digit** on the original [Queue](../../compass_queue/overview/README.md)
orbit. A pop with no output leaves the pair on the same two rays.
Each written bit moves it three ranks deeper. The pair reads the
old position twice during the write and uses the measured change
to choose when to move.

[Lean proof](../../../Rule30/ForwardEdge.lean) ·
[Marker invariant](../../../Rule30/ForwardEdgeState.lean) ·
[Readback](../../../Rule30/ForwardEdgePhysical.lean) ·
[Replay](forward_edge.py)

This is an external reader. Rule 30 evolves without interventions.
The reader chooses which stages of that evolution to interpret as
writes. Its choices change the times and sites it visits. A physical
halt signal produced by the automaton alone remains open.

## What edge is being followed?

After n commands with remaining word w, the first unused block
starts at rank k = 3(n + |w|). In increasing order of rank a
digit has bits 0, b, 1. The marker selects ray tap(k+1). This is
a logical address inside the pattern. Both exterior edges of the
finite initial patch have separate motion.

A ray r is physical site t+r at ordinary tick t. The tap positions
are strictly decreasing with rank and may have unequal spacing.
The marker knows neither k nor the tap positions. It either follows
its current rays to the right, or moves left at one cell per tick
until a local contact. At [every opening](../../../Rule30/ForwardEdgeState.lean)
it is already back on the required pair. On any infinite source run,
[arbitrarily deep ranks](../../../Rule30/ForwardEdgeTrail.lean) are reached.

The controller uses the same zero-run test and header as
[ForwardLocal](../local/README.md). There are three pairs during
setup. The survey pair retires after its first empty report. Two
active pairs remain, one for the front and one for the write marker.
Each keeps a count h of left steps and a consecutive-zero count
capped at h. The walker recognizes its origin. These unbounded
resources and the shared controller are external.

## Using a parked pair as a clock

The strobe period P is fixed by the program dimensions. Count
master ages in strobes, including the initial encoded offset
O = launch(0, input). At contact at age E the selected ray is
tap(j), where E is an odd multiple of 2ʲ. Its [local clearance
pulses](../../../Rule30/ForwardEdgePulse.lean) occur at physical ticks

~~~
P · (E + (2i+1) · 2ʲ − O) + h     for i = 0, 1, 2, …
~~~

The test reads the current adjacent pair and the capped zero count.
The marker follows its rays through earlier pulses. At the chosen
pulse it moves left while the pair is `01`. Its [first departure
from 01](../../../Rule30/ForwardEdgeTurn.lean) selects the left site on
`11` and the right site otherwise. All pulse indices in this note
start at zero. The largest used index is 18.

The marker starts on rays −3, −2 at tick zero. The other two pairs
run the usual header and survey. For input letter i write U = 8ⁱ
and S = launch(3i, remaining input). Initially the marker contacts
at S. For later letters it contacts at S + 2U. The survey report
selects its next pulse from this table.

| Report | First contact | Later contacts |
| --- | ---: | ---: |
| One | 8 | 7 |
| Zero | 9 | 8 |
| Empty | 6 | 5 |

The [survey proof](../../../Rule30/ForwardEdgeGuide.lean) puts every report
strictly between the contact and its requested pulse. At empty,
the next contact parks on the first write marker at age 14Q,
where Q = 2ᵏ. The original startup walker places the first command
at age 16Q + launch(0, input) + 1.

## A write and its readback

At an opening, or after a pop and before a write, the master age
is 16Q + A with A = launch(3n, w) + 8ⁿ and 0 < A ≤ 2Q. The front
adds its own delay of less than 2QP ordinary ticks. The marker
also has a delay less than 2QP. Its pulse interval is 4QP.

| Last contact | Age | Pulse index for the first rise at age 24Q |
| --- | ---: | ---: |
| Setup | 14Q | 2 |
| Previously wrote zero | 6Q | 4 |
| Previously wrote one | 10Q | 3 |

[Two trips](../../../Rule30/ForwardEdgeTrip.lean) start and end at the
walker origin. Speeds are in 128ths of a site per ordinary tick.

1. Save the current literal at the marker. Move at +2 until the
   first rise at 24Q, then at −8−b until 28Q. Forget b and return
   at +2. This takes exactly (20+2b)QP ticks.
2. Read the same ray again. XOR these two readings to obtain c.
   Start the second trip at +1, switch to −23 at 44Q and back to
   +1 at 48Q. This trip takes exactly 96QP ticks.

The two steering pulses for each trip come from the same parked
pair, so their equal physical delays cancel. The first actual
change, scanning from the right in moving coordinates, is at
tap(k+2) for b = 0 and tap(k+1) for b = 1. Hence **c = b**,
including the front delay at both samples. The second trip
changes nothing above tap(k+5), preserving the new digit and
all older payload ranks.

At pulse age 48Q if c = 0, or 80Q if c = 1, the marker starts its
next [contact search](../../../Rule30/ForwardEdgeWrite.lean). Both ages
are odd multiples of 16Q, so it selects tap(k+4). It arrives
before the second return. With the new Q equal to eight times
the old Q these are precisely the two later contact modes in the
table. The chosen release time uses only c.

The two trips together take (116+2b)QP ticks. This is the exact
change of opening time when appending b. The next written bit can
start on the same tick as the return, even within a single
[long production](../../../Rule30/ForwardEdgeEmit.lean).

## Replay

~~~bash
make orbit_fast
python3 -m unittest discover -s tests -p 'test_forward_edge.py'
python3 -m research forward_edge --rules 1,0 --word 1 --events 4 --verify
python3 -m research forward_edge --rules 01 --word 1 --events 1 --verify
~~~

For the two-rule example, the first command writes a one. The
next command reads that generated one and writes a zero.

| Output | Old ray | Literal and tick | Readback and tick | Release tick | New ray | Arrival tick |
| --- | ---: | --- | --- | ---: | ---: | ---: |
| One | −24 | 1 at 35,081 | 0 at 80,137 | 162,059 | −35 | 162,064 |
| Zero | −35 | 1 at 293,135 | 1 at 620,815 | 784,656 | −41 | 784,659 |

The final read of zero and the empty report at tick 3,143,956
keep the same marker. A separate native light-cone replay checks
6,302,014 sampled pairs. The second example checks consecutive
zero and one writes from the same production. Event bounds apply
only to the numerical replays. The [empty and marked report
equivalences](../../../Rule30/ForwardEdge.lean) have no deadline.
