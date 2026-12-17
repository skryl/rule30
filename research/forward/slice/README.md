# Reading Queue in one pass

A single sensor can follow the entire [Queue](../../compass_queue/overview/README.md)
computation on one unedited Rule 30 orbit. It steps right or waits.
It reads the program first, then takes **at most three raw bits per
depth**. The first differing pair signals when to change its timing.
It needs no table of tap positions, no reference signs, no initial
tape length and no return to earlier observations.

The sensor has an external controller. Its arithmetic on growing
integers selects which bits to inspect. This is a substantial part
of the computation. A fixed local halt signal remains open.

[Short visits](../../../Rule30/ForwardPace.lean) ·
[Prescribed path](../../../Rule30/ForwardSlice.lean) ·
[Stationary recovery](../../../Rule30/ForwardSliceQueue.lean) ·
[Replay](forward_slice.py)

## A one, a newly appended one and a newly appended zero

Use appendants 1 and 0 on the one-bit tape 1. The sensor reads the
table in its first four samples and takes 94 more to recognize all
four events. Each pair in the table consists of the two raw bits
selected for the active launch. The third column gives the first
tick after the second contact block.

| Step | Contact depths | Walk block ends | Raw pair | Head |
| ---: | --- | ---: | --- | --- |
| 0 | 22, 24 | 23,808 | 01 | 1 |
| 1 | 29, 35 | 163,072 | 00 | 1 |
| 2 | 40, 41 | 621,824 | 10 | 0 |
| 3 | 46, 48 | 5,340,416 | 11 | Empty |

At step 1 the original tape has run out. The primary probe reads
empty. The additional sample at each contact instead gives the
head of the active queue, a one. Only the active reading can report.
The second generated symbol is then read from the same orbit.

These times describe the sensor. The original command boundaries
are at ticks 12,544, 80,128 and 129,280. The two sets of times can
differ in either direction.

## Finding a tap by disagreement

Let *a* be the right edge of the initial patch. At depth k the
sensor visits physical site a−k+t at tick t. Let P be the strobe
period found from the program dimensions. At a launch let e be the
elapsed strobe count and let J = 2^j at head address j. The
three strobe indices of interest are

```
A = e + J       B = e + 3J       D = e + 7J.
```

Compare the A and B readings on each successive ray until they
differ. The first difference occurs at tap j+1 because B−A is
exactly two to the power j+1. The first reading there is the raw
A bit. At the next depth start comparing B and D. Their difference
is twice the preceding separation, so the first disagreement is
at tap j+2. The raw B bit there completes the pair.

An A bit of zero means head 1. Otherwise B distinguishes head 0
from empty. The next launch increases j by three. Its first
disagreement is strictly deeper than both just visited. The proof
uses tap coordinates to establish these facts. The reader discovers
the contacts by inequality alone.

## Fitting real samples into successive visits

Every ray through the first contact has period dividing 4PJ ticks.
Through the second contact a period of 8PJ suffices. These periods
apply between strobes as well. In a visit starting at tick S for
duration W, read phase t at the ordinary physical tick

```
S + ((t − S) mod W).
```

All requested dates are known before the visit starts, so the
sensor takes them in time order. Between consecutive visits it
stays put for one tick, entering the next ray. The first unequal
pair doubles the next duration. The second quadruples it if the
run continues. [Window](../../../Rule30/ForwardPaceWindow.lean),
[Walk](../../../Rule30/ForwardPaceWalk.lean), [Scan](../../../Rule30/ForwardPaceScan.lean)
and [Cost](../../../Rule30/ForwardPaceCost.lean) prove these claims.

A completely prescribed path also works. Stay on depth k from
tick 2^(k+1) through tick 2^(k+2)−1. The two earlier ticks are
spent on the leading ray. Each visit contains an entire period
because the right exterior is blank. The lag grows logarithmically
and the average speed approaches one. The prescribed schedule can
take much longer. On the single appendant 1 and tape 1, it ends
the second visit pair at tick 67,108,864. The changing durations
reduce that to tick 19,904.

The sensor reads periodic copies of the original launch samples.
[Limit](../../../Rule30/ForwardSliceLimit.lean) proves that any prescribed
path whose lag tends to infinity eventually misses
the original second-launch tap on sufficiently long tapes in the
one-rule example. Even an additional fixed sensor width cannot
fix that. The copy can precede the original by arbitrarily many
ticks.

## Starting without the tape length

First use only the pop waits to advance e. Save each append as a
relative offset in a reserve. If the original tape ends at address
N, the total deferred wait is the reserve times 2^N strobes.
While j is below N, the deferred wait is a multiple of 2^(j+3).
It changes neither pop reading.

In each block also take the first member of the pair at the
hypothetical phase for N = j. This is the third sample. When the
primary readings say empty, the hypothesis is exact. Switch to
the two saved candidate bits, include the accumulated wait and
discard the reserve. From then on each block requires just two
samples. Track the end address by adding three times the selected
appendant length, using the table recovered on the opening rays.

The reserve can encode the entire sequence of pending appendants.
The elapsed strobe count can also carry unbounded information about
the tape. This is why the recovered exact halt events still depend
on an external computation.

[Control](../../../Rule30/ForwardSliceControl.lean) and
[Advance](../../../Rule30/ForwardSliceAdvance.lean) verify the launch
invariant. [Pulse](../../../Rule30/ForwardSlicePulse.lean),
[Step](../../../Rule30/ForwardSliceStep.lean) and
[Trial](../../../Rule30/ForwardSliceTrial.lean) prove the finite reading
procedure through every source step. In both namespaces
`Rule30.ForwardSlice` and `Rule30.ForwardPace`, the theorems
`empty` and `marked` establish both halting conventions.

## A stationary alternative without calibration signs

A pair of consecutive temporal traces determines the next ray
up to one bit. Let C(k,t) be the moving ray at depth k at tick t.
Then

```
C(k,t+1) = C(k,t) XOR (C(k−1,t) OR C(k−2,t)).
```

A sensor at a observes C(k,k). Integrate the same Boolean recurrence
forwards and backwards from that bit. Only the two previous
temporal traces need to be kept when extending the diagram.
Starting at the right edge, the two exterior traces are all zero.
At site zero, initialize the positive part with the finite program
header evolved for one tick. Neither construction needs a lookup
table of signs. The temporal traces can grow without bound.

[Path](../../../Rule30/ForwardSlicePath.lean) proves the more general result.
On any path from a taking steps −1, 0 or 1, observe the current site
and its right neighbor. After lag k the observations contain exactly
the information of the initial suffix starting at a−k. The second
sensor covers skipped rays on left steps. Without such steps, one
sensor suffices.

For the example above, the first 44 bits of the site-zero column
give all four events. The [sharp lower bound](../queue/README.md)
still applies. In particular `stationaryAt` reaches the earliest
possible all-zero decision for the one-rule program appending 1.

## Independent replay

```sh
make orbit_fast
python3 -m research forward_slice --verify
python3 -m research forward_slice --path zero --verify
python3 -m research forward_slice --path edge --verify
python3 -m research forward_slice --path geometric --rules 1 --depth 24 --verify
python3 -m unittest discover -s tests -p 'test_forward_slice.py'
```

The verifier replays every selected path cell and the original
physical pop taps at the actual launch times. It also checks the
source states separately. The depth option bounds a finite example.
The Lean results impose no final depth or time limit.
