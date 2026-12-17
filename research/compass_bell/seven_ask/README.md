# Ask

One stationary 25-cell detector recognizes an arbitrary binary
record tape with a live one-bit register. The decision is
nonmonotone. The detector checks the same sites every tick and
the run has no external control after preparation.

The input begins with the initial register bit, defaulting to
zero for an empty input. Each subsequent bit supplies one record.

| Record | Action | Register after the record |
| --- | --- | --- |
| 0 | Stay silent | Complement the bit |
| 1 | Report iff the current bit is one | Clear the bit |

Record `i` is numbered from zero. Its only possible report is at
physical tick `45*i+13`. `Ask.stationary` proves this for every
physical tick, including all ticks after the input runs out.
With initial bit zero, records `001` give silence, `101` a report
at tick 103, and `111` silence again. More generally, take `m` ones,
then `n` zeros, then one final one. There is a report exactly if
`n` is odd, and then only at tick `45*(m+n)+13` (`Ask.delayed`).
Every record can matter through the value left for a later query.
For a tape with `n` zero records and then a single query, flipping
the seed reverses the marked reachability decision for every
`n`. The two physical inputs differ at exactly site 1. The only
possible report time is `45*n+13` (`Ask.finalTest`, `Ask.opposite`).

## Physical commands

The Rule 30 sites to the right of zero carry the register. Each
state is a set of 12-site prefixes, with 32 prefixes for zero and
37 for one. The kernel tracks both possible eastern neighbors on
every step. The check also verifies the condition allowing a low
command at site zero. `Ask.execute` and `Ask.stage` give two
operations for arbitrary eastern continuations.

* I runs `010` followed by 12 highs. It complements the state.
* Q runs `0` followed by 29 highs. It exposes the original bit
  nine ticks later and leaves the state true.

The record compiler uses III for zero and QI for one. After the
records the western rail runs I forever. The register keeps
changing and remains silent. Four high commands precede the first
record. The initial eastern word is 33 or 32, so switching the
seed changes exactly one physical cell at site 1 (`Ask.one`).
The western commands depend only on the records. They are written
from the end backwards by left permutivity. `Ask.code` uses a
fixed western period of 2145, a blank eastern tail and a finite
window from `-286*(4+45*number_of_records)-4` through 6.

## Why the word works

Look at sites −21 through 3 for `1101010101010101010101011`.
The first 22 cells mean the next 21 values of site zero, counting
the current value, are high and the following value is low. This
is an instantaneous spatial test. `Ask.vertical` proves the
equivalence by induction on the length of the alternating prefix.
In the command stream the test can pass only nine ticks into Q.
The last three sites must then read `011`. Their last bit is the
value exposed by Q. `Ask.window` checks the command boundaries
and `Ask.physical` covers all ticks on the unedited orbit.

## Matching the binary program

The fixed 260000-phase binary CTS uses the full eastern-word
scanner with a rephased base clock. The first input symbol controls
one eastern bit. Each record supplies a fixed 45-digit block of
flags in reverse temporal order. A zero contributes only zeros.
A one contributes three ones at offsets 2, 15 and 17.
`Ask.input` proves the layout without computing the response.

* `Ask.everyTick` supplies the actual binary frame boundaries for
  every physical tick. Each frame agrees with the entire positive
  word of that same Rule 30 row. A binary mark in one interval is
  equivalent to a physical detection on the arriving tick.
* `Ask.station` supplies one generated active head per 15-tick
  visit, including all suppressed tests. The previous epoch's
  entire starting tape is consumed before the head appears.
  Phase 0 emits the low digit and phase 1 emits the high digit.
  Every mark is at the first visit of a reporting record. Each
  pair of successive visit indices has a gap greater than
  `2^(15*(n+1))`, starting at visit zero.
* `Ask.requests` gives marked reachability iff detection.
  The scanner never empties. `Ask.exhaustion` gives the same
  decision as empty-tape halting on the separate standard
  [Drain](../../general/drain/README.md) compilation.

This is a regular two-state decision on arbitrary finite inputs.
The finite control prefix scales with the input length. The
autonomous continuation generates infinitely many visits but
has no new query records.

## Replay

```sh
python -m research compass_bell_aperture_seven_ask 0101
python -m research compass_bell_aperture_seven_ask 0111
python -m research compass_bell_aperture_seven_ask 00101 --timed
python -m unittest discover -s tests -p '*seven_ask*'
```

The replay runs the physical cone and the compressed binary
scanner independently. It compares the complete live eastern
word and the 25-cell test on every tick. Tests also compare the
scanner against literal token passes. The all-time proofs are
in `Rule30.CompassBellApertureSevenAsk`.
