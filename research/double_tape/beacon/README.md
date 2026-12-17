# A stationary all-tick receiver for the returning carry

`Rule30.DoubleTapeBeaconCounter` uses one `Rule30.Detector` for
every program, time horizon and input. Its contiguous pattern runs
from physical site −105638 through site +1. For the installed row
`x`, let `T = Beacon.arrival p s h` and let `P` mean that the source
halts in at most `h` steps. Then for **every** natural tick `u`,

```
Beacon.alarm.fires (run x u) ↔ T ≤ u ∧ 91639 ∣ (u - T) ∧ P
```

An observer can simply wait for a match. Negative inputs are silent
at all dates, including startup and between requests. On positive
inputs the same word reappears every 91639 ticks.

`Beacon.timed` takes any two-counter table. `Beacon.terminal`
takes any proven bound on the first halt. `Beacon.six` and
`Beacon.paired` discharge the bound for the six-label class and for
tables with at most one usable increment of each register respectively.
`Beacon.fires_six` states the unbounded halting equivalence directly.
These declarations are in the namespace
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch`.

## Physical path and counterfactual

The existing [dispatch compiler](../dispatch/README.md) supplies
a guarded command at site zero after a translation by one site.
Its computation above the installation ray is preserved. The new
lower control begins with the A stage of the [stationary register
loop](../dispatch_ring/README.md). The phase schedule is fixed.

| Stage | Ticks | Ray width | Physical displacement |
| --- | ---: | ---: | ---: |
| A register and selected carry | 1314 | 2353 | −1039 |
| Guarded zero delay | 6703 | 13406 | −6703 |
| Each geometric return, repeated 14 times | 5973 | 5420 | +553 |
| Total | 91639 | 91639 | 0 |

Each geometric return complements the command, so the complete
round preserves it. At tick `T + 91639*n + 1211`, the active-low
copy of the physical carry is at site −936. Changing only that cell
reverses every alarm from the following checkpoint onward.
`Beacon.Signal.carry` proves the raw bit, the register operation
and the full later detection equivalence including intervening dates.

## Why a match determines the time

* At tick 1314 of each cycle the delay places 13406 literal zero
  cells on sites −14445 through −1040. In particular sites −14000
  and −13999 both read zero. If two adjacent columns stayed zero
  forever, the local rule would force zeros all the way to the
  true guard at +1.
* Those two columns have a common waveform for all incoming bits
  and all upper material. The first 8017 ticks are covered by the
  initial lower light cone. Each successive geometric command
  restores a known lower region up to at least site −7743,
  enough to protect the next 5973 ticks. The waveform repeats
  at the end of a cycle.
* A putative match supplies the correct lower program and guard
  on a long enough interval to fix one complete turn of this
  waveform. Splicing the actual upper material onto the infinite
  lower controller proves this assertion using ordinary light cones.
  A matching shift must be a multiple of 91639, since the waveform
  is nonconstant and 91639 is prime. The kernel checks trial
  divisors only through 302.
* Before installation the existing ten-bit tag at site −17 would
  occur seven ticks after any putative match. Its first possible
  start is `T+7`. The first 83 zero digits of the installed lower
  controller coincide with the arriving profile. Left permutivity
  therefore protects 1328 extra initial cells, which suffice to
  retain this temporal exclusion through the end of the tag.

The controller has an ultimately periodic left tail by a repeated
half-line identity. The right tail is blank. The unbounded source
theorems use independent cutoff arguments. This is a receiver for
a computed answer. A physical loop taking arbitrary successive
two-counter instructions without a source bound remains open.

## Raw replay

```sh
make preload_fast orbit_fast
python3 -B -m research double_tape_beacon 0 --cycles 1
python3 -B -m research double_tape_beacon 1 --cycles 1 --flip 0
python3 -B -m unittest discover -s tests -p 'test_double_tape_beacon.py' -v
lake build Rule30.DoubleTapeBeaconCounter
```

The Python replay computes only the exact finite cone needed
for the requested number of complete turns. At each tick it
checks 32 necessary cells first, then verifies the full word
at every surviving candidate. It also checks the delay witness,
all fourteen geometric returns and the physical carry. The
one-step decrement example with initial X = 0 fires at ticks
65024 and 156663 in the first command above.
