# A written bit chooses a second destination 6,355 ticks later

Eight moving cells support three overlapping banks. The middle bank
chooses which of two bits to flip. **Its resulting low bit becomes the
last bank's address.** That bank reads the selected data, adds it to
a target modulo two and complements the selected cell. The same three
banks repeat every 3,705 ticks. Multiple transfers are in flight.

A second seed puts the same circuit at unboundedly many locations.
Every sufficiently deep location executes repeated bursts of any
prescribed finite length. At that location a bit written in each burst
chooses the middle destination in the next burst.

## Follow a write

Run the perpetual circuit with the five input bits `00110`.

```sh
python3 -m research rotating_loop 00110 --route
python3 -m research rotating_loop 00110 --middle
python3 -m research rotating_loop --check
```

The first command uses plain Rule 30. The second takes the same orbit
up to tick 1,755 and changes only physical site 1,755 in a copy. Both
rows then continue on their own.

| Tick | Observation | Ordinary | One change |
| ---: | --- | :---: | :---: |
| 1,755 | Middle address after the optional change | 0 | 1 |
| 1,755 | Middle data, low then high | 01 | 01 |
| 1,835 | Middle data after the write | 11 | 00 |
| 8,190 | Last address | 1 | 0 |
| 8,190 | Last data before the read | 01 | 10 |
| 8,270 | Last data after the write | 00 | 00 |

The address change makes the first bank under test flip its other
bit. The resulting low bit at physical site 1,834 enters the next
decision at site 8,189. The table displays separate pre-write states
in the two runs. The later data cells can change during the long
interval. The unedited orbit repeats the transfer at every round.

## What a bank does

At time t, moving coordinate j means physical site j + t. A bank reads
five consecutive coordinates j down through j − 4 in order `ASXYT`.
A controls the mode, S selects X or Y, and T is the target. At a
clock signal the bank starts an 80-tick instruction. Its complete
simultaneous update is

```text
A' = NOT A
S' = S XOR A
X' = X XOR (NOT S)
Y' = Y XOR S
T' = T XOR (if S then Y else X)
```

The right-moving frame advances by the exact rule
`x[j] XOR (x[j+1] OR x[j+2])`. The driver is the repeating sequence
`1111001101000101111` in order of increasing site. The indicated
nineteen cells immediately to the right of a bank display this word
at each indicated start and exactly once per 3,705 ticks thereafter.

| Bank | Leading coordinate | Starts of interest | Write ticks |
| --- | ---: | --- | --- |
| Upper | 3 | 3,705k | 80 + 3,705k |
| Middle | 1 | 1,755 + 3,705k | 1,835 + 3,705k |
| Last | 0 | 4,485 + 3,705k | 4,565 + 3,705k |

At tick zero write `TYXSA111` at coordinates −4 through 3, with zeros
farther left and the driver starting at 4. The five input bits are
independent. The upper target at 80 is the middle low input at 1,755
and the last address at 4,485. After the middle operation that low
output at 1,835 is the last address at 8,190. All these identities
repeat with the same period. The three registers share cells.

The last bank also uses a written bit in its own next instruction.
When A is zero, addresses alternate. After a low write, the next
high value is the XOR of the two data values just left by that write.
The next instruction reads this high value and complements it.
The complement remains at the following visit. With input `00110`,
the low bit becomes 1 at tick 4,565. The high bit is 1 at 8,190,
gets read into the target and becomes 0 at 8,270. Try
`python3 -m research rotating_loop --low` to invert only the earlier low write
at site 4,563. The high value at 8,190 becomes 0. The address stays 1.
The separate option `--flip` changes only the upper target at tick 80.

## Arbitrarily many locations on one row

Put the nineteen-cell period on **all negative sites**, with bit zero
of the period at every multiple of nineteen. Put zero elsewhere.
For each i, compare the moving row at tick 2^i with its initial state.
Write j for their rightmost difference and d = −1 − j. The driver
shifts by 15 every 195 ticks and cannot return at a power of two.
Thus a difference exists. The rightmost difference survives every
subsequent step. Doubling the time cancels that difference while
preserving all agreements to its right. Consequently these locations
go strictly to the left and d ≥ i.

Begin a burst at each tick

```text
2^i m + 195 ((14 (d − 3)) mod 19)
```

for a deep enough location. The phase aligns the driver. Coordinates
strictly right of j repeat at every burst, and the value at j
alternates. The table of banks now uses j + 3, j + 1 and j as their
leading coordinates. For n rounds a sufficient bound on i is
`2 (3510 + 4485 + 3705 n) + 3`. All burst starts at such a location
support all n rounds. The high write at j in the first 80 ticks of
burst m becomes the middle address in burst m + 1. The middle low
output then drives the last address as above. Inverting that high
write in a diagnostic copy interchanges holding and switching in
the next burst. For any chosen receipt, just four initial sites
can be used to set its address, two data bits and target while
preserving all of that location's modes.

The perpetual circuit has bounded storage. The unbounded family has
very long gaps, and its modes follow the doubling schedule. The
proof tracks one specific control bit across gaps. It does not show
that all data cells survive a gap, that independently growing banks
share one writable tape, or that these decisions can produce an
unbounded program.

## Checks

| Lean file | Result |
| --- | --- |
| [RotatingDriver](../../../Rule30/RotatingDriver.lean) | Rightmost differences, growth and recurring phases |
| [RotatingBank](../../../Rule30/RotatingBank.lean) | Exact bank update on all 32 inputs checked in parallel |
| [RotatingLoop](../../../Rule30/RotatingLoop.lean) | Written data used at later visits and single-site diagnostics |
| [RotatingOverlap](../../../Rule30/RotatingOverlap.lean) | Upper-to-last transfer, recurring addresses and middle alignment |
| [RotatingGrowth](../../../Rule30/RotatingGrowth.lean) | Perpetual circuit, one row with unbounded locations and repeated bursts |
| [RotatingWrite](../../../Rule30/RotatingWrite.lean) | Control change across bursts and four-cell initialization |
| [RotatingClock](../../../Rule30/RotatingClock.lean) | Exact nineteen-cell clock |
| [RotatingRoute](../../../Rule30/RotatingRoute.lean) | Two consecutive selective writes, one-bit change and cross-burst chain |

The [Python replay](rotating_loop.py) and [browser module](../../../docs/rotating-loop.mjs)
simulate the perpetual circuit directly. Each tick needs the eight
live bits and nineteen driver bits. The browser also retains 32 cells
to their left for drawing. The unbounded-location result is a theorem.
These short replays show the perpetual circuit only.
