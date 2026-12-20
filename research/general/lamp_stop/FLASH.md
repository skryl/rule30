# Stop at the latch without counting ticks

On the [stationary feedback gate](STATION.md), **stop on the first
simultaneous low at sites 15, 21 and 22**. Check each current row,
including the initial row. No contact timer or memory of past samples
is needed. This works on every Quick Stop entrance with at least one
startup miss, regardless of the eastern data or how many trials follow.

The first match occurs when the gate goes low to launch the alarm.
The oscillator at site 3 reports exactly 29 ticks later. The oscillator
report is unique. The latch pattern can occur again after a stop.

For a single-column alternative with four initial misses, read site
22 every tick. Stop when the last eight samples, oldest first, equal
`01001000` or `10100010`. These give the same stop time and also tell
which of the two possible final operands was read.

| Ordinary input | First simultaneous match | First eight-sample word | Site 3 report |
|---|---:|---|---:|
| Cadence Plane `1010` | 91 | 10100010 | 120 |
| Cadence Plane `1011` | Never | Never | Never |
| Queue `1` | 619 | 10100010 | 648 |
| Pairs `0001` | 1,290 | 01001000 | 1,319 |
| Span master | 11,069 | 01001000 | 11,098 |

## Why intervening ticks cannot stop a run

The physical trial boundaries are eleven ticks apart. The proof uses
the boundaries. The detector has no boundary input.

* In a missed trial, site 15 is high except at offsets 3, 7, 8 and
  9. At offset 3 at least one of the two adjacent sites 21 and 22 is
  high. Site 21 is high at offsets 7 through 9. This covers all eleven
  ticks even when the eastern continuation changes the latch samples.
* After one miss the only possible launch type takes 32 ticks from
  the trial boundary to the report. Site 15 stays high for its first
  three ticks. At offset 3 all three sites go low together.
* For the vertical detector the missed trials have a compulsory
  `110` at offsets 4 through 6 on site 22. If offset 7 is high then
  9 is high as well. These constraints, and the possible first four
  samples in each missed trial, exclude either word ending before
  the terminal offset 3. After four or more misses the two possible
  nine-bit prefixes just before the successful trial give the two
  eight-sample words. The final operand is 39 or 125 respectively.

## The generated queue test

On all sixteen [Cadence Plane](INSTANT.md) loads the three-cell event
happens if and only if the two-command cyclic tag computation halts.
The first possible match is tick 91. At that contact it is exactly
equivalent to the generated tape being empty. The observer looking
for this stop never needs to decode the tape, inspect the loaded
bits, or determine when the computation executes a command.

Start with `1010`. On a separate diagnostic copy, invert just the
first odd head at tick 30. It then writes a pair behind the older
bits and the detector stays dark forever. On a second comparison
copy restore just the original low at site 22 at tick 91. The three
lows return together at 91, and the site-3 report returns at 120.
This last intervention tests the alarm path only.

The initial tapes still have four bits, and a nonempty final result
repeats one or two pairs. The unbounded-time proof covers every
admissible eastern tail but gives no construction of longer,
programmable tag runs. The full state decoder still reads at contacts.

## Verification

* [Watch](../../../Rule30/LampStopStationWatch.lean) and
  [WatchHit](../../../Rule30/LampStopStationWatchHit.lean) prove the
  sliding-word exclusion and both directions of the report equivalence.
* [Flash](../../../Rule30/LampStopStationFlash.lean) proves the same
  equivalence for the three simultaneous lows after one startup miss.
* [FlashPlane](../../../Rule30/LampStopStationFlashPlane.lean)
  connects the detector to the source halting predicate, FIFO and the
  two interventions for all time.

```sh
make orbit_fast
python3 -m research.general.lamp_stop.flash
python3 -m unittest tests.python.general.test_lamp_stop_flash
lake build Rule30.LampStopStationFlashPlane
```
