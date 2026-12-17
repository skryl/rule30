# Two counters from one pulse and an expanding distance

An unbounded two-counter simulation can use just one strictly growing
magnitude and finite control. Each event multiplies the magnitude by
**2, 3/2 or 5/3**. A failed divisibility test doubles and takes a
different exit. All updates are exact.

[The reference line](../../../Rule30/TwoExpandLine.lean) implements these events
with three occupied sites at most, including the stationary controller.
It has a finite alphabet for any fixed program. Its rule is different
from Rule 30. [The reduction](../../../Rule30/TwoExpandReceiver.lean) specifies
what implementing this line in Rule 30 would establish, including
silence of a fixed alarm between checkpoints.

## Try it

```sh
lake build Rule30.TwoExpandReceiver
python -m unittest tests.python.two.test_two_expand
python -m research two_expand 2 1
```

The example transfers X into Y, then tries to subtract one from Y
and halts. Its initial magnitude is 12. The only input-dependent
distance is the starting pulse's displacement, 48 sites west.
At the following visits the controller is at an original instruction.

| Tick | Magnitude | Source label | X | Y | Extra factors of 5 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 48 | 12 | 0 | 2 | 1 | 0 |
| 120 | 30 | 1 | 1 | 1 | 1 |
| 360 | 90 | 0 | 1 | 2 | 1 |
| 900 | 225 | 1 | 0 | 2 | 2 |
| 2,700 | 675 | 0 | 0 | 3 | 2 |
| 13,500 | 3,375 | 2 | 0 | 3 | 3 |
| 22,500 | 5,625 | 3 | 0 | 2 | 4 |

The Python replay executes every local tick. One test disables the
arithmetic reference, factor decoder and ordinary two-counter step
during the entire run. The displayed factors are decoded afterward.

## Instruction compiler

Use N = 2^X 3^Y 5^k, initially k = 0. The first two primes retain
the counters, and k counts executed DECJZ instructions.
[Injectivity](../../../Rule30/TwoExpand.lean) includes k. Write D for doubling,
E for a successful exchange of 2 for 3 and T for a successful exchange
of 3 for 5.

| Source instruction | Positive or unconditional path | Zero path |
| --- | --- | --- |
| INC X | D | |
| INC Y | D E | |
| DECJZ X | E T | D E T |
| DECJZ Y | T | D E T |

A failed E or T itself performs the first D of the zero path. The
remaining E T remove the added factor 2 and leave a factor 5.
Thus the zero path preserves both counters. No instruction needs
a shrinking distance. Up to four finite control labels per source
label suffice. [One block](../../../Rule30/TwoExpandStep.lean) takes one
to three events unless already halted. The [simulation proof](../../../Rule30/TwoExpandSimulation.lean)
preserves halting in both directions.

## Local timing

Start the controller and mirror at site zero with phases zero and
put one pulse at −4N. Every other cell is blank. Each of three
channels independently stays or sends to one adjacent site.
[Locality](../../../Rule30/TwoExpandLine.lean) is proved for arbitrary rows.
The controller advances a 24-phase clock and the mirror moves right
once every five ticks. At time t its site is ceil(t/5).

The input pulse moves east at unit speed. On contact at tick 4N,
the controller tests divisibility by 2 or 3 using only its phase,
sets the next label and emits a pulse carrying one of three speeds.
The pulse meets the mirror at site N at tick 5N. Its return uses a
periodic sequence of unit westward moves and holds.

| Gain | Westward speed | Moves | Next contact |
| --- | --- | --- | --- |
| 2 | 1/3 | 001 | 8N |
| 3/2 | 1 | 1 | 6N |
| 5/3 | 3/5 | 01011 | 20N/3 |

The last two speeds occur only on exact division. Every return
occurs at four times the new magnitude. The controller checks its
halt label only when a pulse is present. No distance, absolute time
or arithmetic register is available to the local transition.

[Line.boot](../../../Rule30/TwoExpandMirror.lean) gives the first arrival.
[Line.restart, Line.silent and Line.source](../../../Rule30/TwoExpandArrival.lean)
prove the exact next pulse, every intervening quiet tick and the
unbounded source halting equivalence. `Line.input` transfers a
hypothetical fixed-detector Rule 30 simulation from the two-site
input. [Programmed flights](../expand_flight/README.md) realize the three
rates in Rule 30 with a slower outbound register. A [stationary
pulse](../expand_signal/README.md) now gives the exact delay of a single
event including its physical divisibility test. Repeatable selection
by a live controller remains open. The distances grow exponentially
in both the initial exponents and the number of events.
