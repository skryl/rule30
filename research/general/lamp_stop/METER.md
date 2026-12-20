# A signed register with a stationary positivity test

The [Latch selector](../../../Rule30/GridRevisitPhaseDelayLatchSelect.lean)
reads the first requested record and its payload. On the same Rule 30
orbit, a controller updates a signed integer. At the end a fixed word at
absolute sites −519 through 16 reports whether the result is positive.
The observer needs no elapsed time, address, counter value or external
decision. Missing requests, zero and negative results all reject forever.

[Meter.alarm and Meter.exterior](../../../Rule30/LampStopOctaveMeterSelect.lean)
cover every finite program and bank. The number of records and commands
can grow without bound across installations. Each installation contains
a finite stream of commands and a single final test. The sign used for
each update comes from a one-bit controller. It does **not** test the
current integer. Recovering intermediate integer values from arrival
times still uses an external reader. The stationary alarm is physical.

## First request

The input has N pairs of bits (request, payload). The first request
at index k, counting from zero, sets

```text
B = 2N − 1
X = 2(N − 1 − k) + payload[k]
```

All integers between 0 and B are represented. For two records, the first
slot supplies 2 or 3 and the second supplies 0 or 1. A bank with no
request never starts a command. The empty bank uses B = 0.

The selected pulse arrives at the converter at tick 742 + 3060(B − X).
For a script of n commands the converter starts at j = 3734 + 282761n.
Each payload bit occupies just one initial cell at j + 945 + 7020k.
[Meter.input](../../../Rule30/LampStopOctaveMeterSelect.lean) proves
the exact new alarm outcome after writing either value to that one
cell. The commands and the receiver are identical across all assignments
of the same bank size. The western background alternates. The eastern
background repeats a fixed 7,020-cell word.

## Program and physical state

The controller starts at 1. Each command sets its next bit. Charged
commands add +1 for a new bit of 1 and −1 for 0. Uncharged commands
leave the integer unchanged. There is no wraparound or saturation.

| Operation | Charged | Uncharged |
|---|---|---|
| Hold the old bit | `H` | `h` |
| Invert it | `N` | `n` |
| Clear it | `0` | `-` |
| Set it | `1` | `+` |

Every command occupies 1,116,843 cells in the frame moving right.
At 3,742 ticks after the command starts and 1,241 sites farther west
the new bit appears on one physical cell. That bit controls the timing
of 90 cycles. The cycles preserve it as input to the next command.

| Charge | Total ticks | Distance west |
|---:|---:|---:|
| −1 | 840,202 | 276,641 |
| 0 | 837,142 | 279,701 |
| +1 | 834,082 | 282,761 |

[Meter.Ready.all and .advance](../../../Rule30/LampStopOctaveMeterState.lean)
prove that after m commands with integer value Z, the controller bit
is present at the following tick t and site i.

```text
t = 1242 + 3060B + 837142m − 3060Z
i = j + 567 + 3060B − 279701m − 3060Z
```

[Meter.causal](../../../Rule30/LampStopOctaveMeterEdit.lean) is a
separate diagnostic. Change the generated bit after any command's
logic and before its timing cycles. The earlier integer survives, the
new charge uses the assigned bit and the entire remaining stream starts
from that bit. The all-time alarm law still holds with the revised
integer. Ordinary execution makes no edits.

## The stationary comparison

The detector has 536 cells. The eastern 17 cells form the low mark.
The western pair is `00`. The terminal block clears the bit and offers
five pairs of bare reads for every possible unit of positive range.
Each group travels 3,060 sites west in 8,880 ticks. One extra group
covers the same distance with opposite polarity and 414 extra ticks.
The following dates depend only on bank size and program length.

```text
D = 1242 + 3060B + 837142n + 3742 + 8880(B + n + 1)
T = D + 414
```

* For Z > 0 the first hit is at D − 11940Z. The mark reaches site 0
  in the ordinary part of the table. Later hits are unrestricted.
* For Z = 0 the opposite mark reaches site 0 at T. A prepared
  checkerboard covers the western pair from then onward. The full
  detector never matches.
* For Z < 0 the last mark would still be at least 3,060 ticks away at
  the cutoff T. The eastern suffix stays dark until T + 9, when the
  checkerboard permanently excludes the western pair. The same argument
  handles absence of a request.

The [route arithmetic](../../../Rule30/LampStopOctaveMeterRoute.lean),
[positive and zero proofs](../../../Rule30/LampStopOctaveMeterAlarm.lean)
and [late and absent proofs](../../../Rule30/LampStopOctaveMeterSigned.lean)
use the same receiver. Its preparation uses the clock and dimensions
alone. A finite simulation checks contacts and prefixes. The proofs
supply the infinite exclusion.

## Replay

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.octave_meter 1 0 N --scan
python -m research.general.lamp_stop.octave_meter 1 1 N --scan
python -m research.general.lamp_stop.octave_meter 1 0 N --scan --flip 0
python -m unittest discover -s tests/python/general -p test_lamp_stop_meter.py
```

On AVX-512, `1 0 N` started at zero. At tick 8,044 the inversion
produced a low bit on site 288,881. The final register was −1, with
no alarm. Changing only the original payload to 1 gave zero, also
silent. Flipping the generated bit at tick 8,044 in the first run
gave +1 and a full alarm at tick 859,886. The scan checks the 17-cell
suffix at every tick up to the predicted hit or T + 8 and samples
the whole word at the predicted hit or cutoff.

For intermediate tests see [repeated sign comparisons](METER_STREAM.md).
A comparison can appear anywhere in a finite stream and controls the
next physical hop on the same orbit.

An AVX-512 replay of `1 0 NH` reached −2. Flipping the bit generated
by the first command changed both later signs and gave +2 with the
first full hit at tick 1,693,968. Flipping only the second command's
bit left the first update intact and returned to zero without a hit.
