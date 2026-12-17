# A stored bit chooses an address on every return

One Rule 30 orbit repeatedly takes a bit, changes its representation
to an address, combines it with a program bit and writes the result
where the next instruction reads it. Each instruction takes 90 ticks
and moves seven sites left. A separate finite program can bring a
single bit from arbitrarily far away to a fixed detector, with exact
silence at every other time.

## One instruction

All sites in the table are relative to the current origin. The
register is the deep bank of the [stored pair](../overview/README.md).
Its initial value is v and the program supplies b.

| Tick | Observation |
| --- | --- |
| 0 | Site 17 holds v. |
| 12 | Site 15 holds v. Call this latch value k. |
| 51 | Site 14 holds NOT k. This selects site 10 for k = 1, site 17 for k = 0. The selected site holds zero in both cases. Site −10 holds b. |
| 90 | Site 10 holds NAND(k,b). This same site is site 17 of the next instruction. |

The instruction can invert a value with b = 1 and set it to one with
b = 0. The selection changes the physical bank, even though both
selected data values are zero. The proof tracks sets of low prefixes
and checks both possibilities for each unknown bit above a prefix.
The output belongs to the full input set for the next instruction.
This gives an infinite invariant for any periodic command sequence.

A separate comparison changes only site 15 at tick 12 of any chosen
instruction. This switches the address and leaves all later
instructions available. With b always one, every later output flips.
This comparison diagnoses the effect of the latch. The ordinary orbit
requires no edits.

## Bringing a remote result to a station

For a distance of 7n, the data bit initially occupies site 7n + 23.
All positive sites are independent of the program, with the periodic
pattern **0010011** across the gap, indexed by site modulo seven.
After 41 + 8n ticks the first instruction starts with origin 7n.
After n instructions the result is at fixed site 17 at tick 41 + 98n.
The controller can continue past the station indefinitely. Its
periodic left tail can depend on n and the periodic command sequence.

For example, start with one and use command bits 1101. The observed
values on one orbit are as follows.

| Tick | Site | Value |
| --- | --- | --- |
| 73 | 45 | 1 |
| 163 | 38 | 0 |
| 253 | 31 | 1 |
| 343 | 24 | 1 |
| 433 | 17 | 0 |

## One exact report on fixed backgrounds

The finite alarm program starts directly at the latch of an
instruction, with another n full instructions after it. Every b is
one. A single input site 7n + 22 holds k, independently of all
other cells. For every n, k and saved suffix the same alternating
left tail and all-zero right tail surround the patch. The encoder
takes n ones, a zero, k and the suffix.

There are two fixed patterns, one for each result bit b. Each begins
with 361 ones on sites −360 through 0 and ends with the first 17
positive cells of the deep bank for b. Pattern b occurs exactly at
tick 78 + 90n if flipping k a total of n + 1 times gives b. Otherwise
it never occurs. For n = 19 the input cell is 155 and the matching
pattern occurs at tick 1788.

The timing word cannot occur early. Any block of 361 ones forces
zeros in a shrinking interval for the next 180 ticks. Close to
arrival this contradicts the terminal timing word. Farther away, a
light cone to the left of the moving register repeats after 90 ticks,
shifted by seven. The zeros would contradict that repetition. After
arrival, the alternating tail forces a permanent zero at site −360
from the third tick on. The same shrinking-interval argument excludes
the first two ticks.

The finite program sets the travel time in advance. The indefinitely
repeating version computes on one bit with precompiled operands.
Access to multiple independently writable, growing records remains
open.

## Verification

Import [Rule30.QuickLibraryAlarm](../../../Rule30/QuickLibraryAlarm.lean).
The following names are in `Rule30.Quick.Seven.Library.Carrier`.

* `cycle`, `running` and `Running.readout` give the unedited transition
  and every observation. `Running.comparison` and `Running.persistent`
  treat the separate one-site comparison.
* `gap`, `independent`, `input` and `compiler` give the remote encoding,
  program separation and return to site 17.
* `noEarly`, `firstHit`, `oneBit`, `Alarm.encoded`, `Alarm.detector`
  and `Alarm.unbounded` give the exact timed report for every distance.

```sh
python3 -m research quick_library_return 1101 --steps 4 --value 1
python3 -m research quick_library_return 1 --steps 10 --change 3
python3 -m research quick_library_return --alarm --steps 19 --value 1
python3 -m unittest discover -s tests -p test_quick_library_return.py
```

The checker reconstructs the prefix transitions independently.
The repeating examples use the finite part of the initial row needed
for the displayed observations, with inert padding beyond that cone.
The alarm example builds the entire finite patch and both fixed tails.
Native and Python simulations test finite traces. The Lean proofs
supply the unbounded claims.
