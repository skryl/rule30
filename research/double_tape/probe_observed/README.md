# A stationary detector sharing the retained carry

One live digit write now drives both the next arithmetic opening
and a stationary detector. Choose an observation index m. The same
lower installation works for every initial geometric count n ≥ m.
Changing the eastern marker can change the result without changing
the initial register or a single lower instruction.

Import `Rule30.DoubleTapeProbeObserved`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor`.

## Observation and feedback

Use the [retained register](../probe_wheel/README.md) in subtract
mode, with low digit (m+1) modulo four. The lower inverse determines
the starting high bit. At T = 64640m all earlier arithmetic updates
have run on the same row, and the low digit is now one.

* At T+11 the [geometric marker](../probe_distance/README.md) supplies
  the actual zero test [m=n].
* At T+16 the register holds its low digit at one if the marker has
  arrived, or decrements it to zero otherwise.
* At T+17 the newly written digit's zero test is present on ray −9.
  It drives a physical five-state receiver and the next high-bit
  update.
* When m<n, the next opening at T+64640 has the retained low digit
  and a high bit updated by XOR with the T+17 wire.

Rays are measured relative to `site m accept` and move east by
one site per tick. The fixed 137-cell Five detector stays at sites
−64 through 72. `board.shared` proves that it fires exactly at
`date m accept` if m<n, and never otherwise. The same theorem
changes one cell at T+16 on ray −7. This intervention reverses the
detector decision at the same date and flips the retained high bit
at T+64640 whenever that next opening exists. `Loaded.reenter`
gives a complete valid arithmetic state after the intervention.

`switched.single` and `switched.alarm` also provide a single initial
change. Keep a later marker for m+1. Clearing one stock cell at
14 + 58176m relative to the initial origin places the earlier marker
for m. Both inputs have identical lower programs and arithmetic
registers.

## Why the lower program is shared

`Bank.Ready.safe` compares any two marker distances n,k ≥ m. At T
their rows coincide below the emitter's eastern input. At T+16 the
low digits may differ, while everything below ray −8 still agrees.
The true guard on −9 prevents a further difference at −10 on the
next tick. Thus the entire lower receiver below −9 prepared using
a later reference marker remains correct through T+17. The detector
uses a five-state branch accepting the live wire.

The measurement index is chosen first. This result supplies one
stationary read of the retained arithmetic. The register itself
runs through all openings independently of that choice. The theorem
does not give stationary coverage of an infinite sequence of visits
or rearm the geometric input after zero.

## Replay

```sh
lake build Rule30.DoubleTapeProbeObserved
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_probe_observed.py
python3 -m research double_tape_probe_observed 0 --first
python3 -m research double_tape_probe_observed 1 --first
```

The Python replay uses the existing Five receiver's shorter guard
with a finite overlap check. Its detector dates therefore differ
from the uniform Lean bound. It samples both five-state packets and
the complete stationary word on the scheduled tick. The optional
`--first` scan tests the necessary final 64 cells on every tick up to
that date. For positive inputs the replay continues through the
next arithmetic opening on the same cone. At m = 0 the replay
alarm date is 3371. Flipping physical site 1552 at tick 16 on the
positive trajectory changes the next amount from zero to five and
suppresses the alarm.

At m = 1 both inputs start with measured amounts two then one.
The replay switch is at site 124353. The later intervention is
at site 130812 on tick 64656. The full stationary word and first
suffix match coincide at tick 348079 in both firing cases.
