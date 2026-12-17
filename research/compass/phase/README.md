# A single cell with lasting influence

Two Rule 30 inputs differ only at site **202**. At tick 10k + 4, look
at site 202 + k. **Every ten consecutive samples include a difference.**
Every twelve consecutive samples include both a copy of the initial
bit and its complement. The two runs continue forever without edits.

Use a period-101 row s whose site j is bit (95 + j) mod 101 of
863665196630573900275863889223, with bit zero least significant.

| Initial site j | Value |
|---|---|
| Below 200 | s(j) |
| 200 and 201 | s(j − 14) |
| 202 | Input bit |
| Above 202 | s(j − 14) |

    python3 -m research compass_phase --count 128
    python3 -m research compass_phase --minimum 0
    python3 -m research compass_phase --minimum 4 --op I

The first 48 readings are

    bit 0   010101010101010101010101010010101010100000100001
    bit 1   101010101010101010101010101001010101010000010000

## Why the difference persists

The bit-zero row is exactly the bit-one row ten ticks later, translated
one site to the left. This holds on the entire infinite line. Their two
sample sequences therefore differ by a shift of one sample.

At each ten-tick boundary the eastward marker starts at 197 + k and
has the five fixed bits 10001. The next three sites hold a, b and c.
Four ticks later the observed site holds **a if b is one, c otherwise**.
The lookup table, indexed by a + 2b + 4c, is 0xb8.

For any right continuation, the observed signal cannot stay one for
three consecutive samples, or zero for eleven. The proof follows a
finite set of possibilities for cells beyond the marker. For each
tick it permits all values for fresh cells on the right, updates every
candidate by Rule 30 and projects back to a fixed width. Each real
run remains in the computed set. At each sample the proof keeps only
the candidates with the required color.

* For consecutive ones the set uses eight cells. After the first
  observation, two more advances leave no candidates.
* For consecutive zeros the set uses seventeen cells. The first
  observation leaves 65,536 candidates. The successive counts are
  8,379, 4,998, 3,371, 1,932, 1,059, 759, 317, 228, 134 and zero.

Thus eleven consecutive samples cannot all agree. A difference between
successive values gives a difference between the two input runs.
The bounds on both kinds of run also give copies of each polarity.

## An active late read

A second construction adds a common control on the left while keeping
the two exteriors fixed and the same single input site. For any minimum
m one of n = m through m + 11 works for both input values. To find it,
use the bit-one sequence above and choose consecutive values 0, 1
at indices 22 + n and 23 + n, counting from zero.

| Tick | Site | Physical bit |
|---|---|---|
| 224 + 10n | 224 + n | Complement of the input |
| 225 + 10n | 223 + n | Input |
| 1,944 + 2,020n | 150 | Input |
| 1,945 + 2,020n | 149 | Selected unary operation applied to the input |
| 2,783 + 2,020n | 3 | Complement of the result, with the controller ready again |

The second row starts a counter which the later gate consumes.
The control can copy, invert or replace the value. The next controller
accepts an arbitrary continuation. With m = 0 the first suitable n is
1 and the physical return at site 149 occurs at tick 3,965. With
m = 4 the first is 6 and the return is at tick 14,065.

The first pair of runs proves recurrent influence for a fixed input.
The later construction actively uses a selected occurrence. It
does not recover an arbitrary number of independent earlier writes.

## Lean proofs

Import [CompassSingle](../../../Rule30/CompassSingle.lean) and open
`Rule30.Rotor.Front.Pair.Compass`.

* [CompassPhase](../../../Rule30/CompassPhase.lean) proves `Phase.shift_step`,
  `Phase.sensitive` and `Phase.polarity` for the fixed pair.
* [CompassHue](../../../Rule30/CompassHue.lean) and [CompassOscillate](../../../Rule30/CompassOscillate.lean)
  connect the signal to physical sites and prove recurrence.
* [CompassHueChange](../../../Rule30/CompassHueChange.lean) checks each finite
  transition by kernel reduction. [CompassHop](../../../Rule30/CompassHop.lean)
  proves that all real continuations are covered.
* [CompassTap](../../../Rule30/CompassTap.lean), [CompassTapRun](../../../Rule30/CompassTapRun.lean)
  and [CompassSingle](../../../Rule30/CompassSingle.lean) give
  `Port.Palette.read_late`, `left`, `right` and `only`.
* [Python replay](compass_phase.py) checks the samples against a direct
  Rule 30 evolution. [JavaScript](../../../docs/compass_phase.mjs) exports
  `compassPhaseSeed(bit)`, `phaseSamples(count,bit)` and `phaseDelay(minimum)`.
