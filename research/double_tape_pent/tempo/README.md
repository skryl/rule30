# Selective reports during five-state Rule 30 execution

A pass can select its own detector through its length. This costs
**365 extra Rule 30 ticks per marked literal**. The same input can
interleave literal gates and arbitrary five-state tables. The
detectors read the actual output of the returning pass.

## 205 disjoint stationary detectors

Use [Flash](../flash/README.md) at 41 fixed displacements.
Each pass of cost `k` has duration `5836+73k`. Costs can vary
arbitrarily from zero through forty, even in a single infinite
program. For every tick and every label `q`, the detector at
site `−4844−6k` for that label fires exactly when a pass of cost
`k` started `988+13k` ticks earlier and returns label `q`.

| Pass | Duration | First detector site | Ticks after pass start |
| --- | ---: | ---: | ---: |
| Zero commands | 5836 | −4844 | 988 |
| Two rotations | 5982 | −4856 | 1014 |
| Five commands | 6201 | −4874 | 1053 |
| Ten commands | 6566 | −4904 | 1118 |
| Forty commands | 8756 | −5084 | 1508 |

Selecting one channel requires just its stationary word. The
detector for output zero has length 4450. Its word, position and
comparison rule are fixed independently of the program and input.
No verification of the pass number or time is needed to read it.
The theorem includes the startup and the entire future of every
finite program with the Flash terminal stock.

The interference test compares signals displaced by a multiple
`d` of six sites in `[−240,240]`. On overlapping stock their time
difference `t` must satisfy `10t+d = 0 mod 101`. This determines
at most one displacement at each early age. A finite prefix check
or the first travelling lane then supplies a contradictory cell.
After lane formation either the western stock already disagrees
or an off-stock marker bit is exposed within ten ticks. Phase
alignment leaves two boundary cases, where the actual marker at
age four or five disagrees.

For the overlap proof alone, add `6k` to the physical emission
time. Consecutive corrected times for costs `k` and `m` differ by
`5836+54k+19m`, at most 8756. The exclusion radius 4379 thus
covers every possible false match, even when the physical
displacements differ. The detectors do no arithmetic.

## From literals to two-counter queries

Append five rotations to each marked literal. They act as the
identity on all five packet states. A pass still presents its own
literal at site −249 after 533 ticks. Its answer now appears on the
marked channel, while all other literals use the short channel.

In the Barrington stage stream, let `N(h)` denote the cumulative
literal count through stage `h`, including the six-literal setup.
Mark the last literal of each stage, starting at stage zero.
For either Boolean request, the marked zero detector fires at exactly

```
6201*(N(h)-1) + 365*h + 1118
```

for stages answering that request. Changing the request changes
only site −2 of the initial row. A finite program ending at stage
`h` takes `T = 6201*N(h) + 365*(h+1)` ticks to return. Its physical
patch has between `floor(51*T/5)+129` and `floor(51*T/5)+210` cells,
with a common period-101 left exterior and zero right exterior.

For the uniform two-counter stage schedule the infinite orbit
has a marked zero event iff the machine halts. Every finite time
bound also gives a finite patch with a marked zero event iff the
machine halts within that bound. The unbounded construction still
uses an instance-dependent stream extending arbitrarily far west.
This leaves the unbounded finite-input universality problem open.

## Verification

```sh
lake build Rule30.DoubleTapePentTempoCode
python -m unittest discover -s tests -p test_double_tape_pent_tempo.py
python -m research double_tape_pent_tempo 1001 0110
```

The example starts in state zero, sees the literal pins 1, 0, 0, 1,
and returns states 0, 4, 1, 1. The short detectors fire at 1053
and 20386. The marked detectors fire at 7319 and 13885. The Python
tests scan all 205 detectors in a single orbit mixing cost zero,
consecutive forty-command arithmetic passes, a full table, a literal
and two rotations. They also perturb literal pins during execution and scan the
resulting orbit. These edited examples are separate from the Lean
theorems on autonomous mixed programs.

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo`.
`distinct` and `separate` exclude cross-channel matches.
`live` and `report` give the infinite and finite detection laws.
`events`, `finite_events`, `exact_time`, `eventually` and `bound`
cover stage queries. `physical`, `geometry`, `command` and
`finite_halts` connect the input patch, pin and bounded query.
