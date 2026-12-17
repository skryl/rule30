# A counter reads its growing word again

Every 2,634 ticks, the same three sites supply new operands for a
[Compass](../overview/README.md) counter. The result sends the counter left or
right. A second gate restores the count to one. The next read still
depends on the word that evolved during the preceding pass.

On input zero, the first two reads both give one. Change **only**
the first result at site 296, tick 953, on a diagnostic copy.
The next three operands change from 010 to 101 and the next output
changes from one to zero. Both copies still have the same controller
and initial count at the start of the second pass.

    python3 -m research compass_scanner 0
    python3 -m research compass_scanner 0 --flip 0
    python3 -m research compass_scanner 3 --rounds 5

The ordinary runs use an unedited Rule 30 trajectory. The optional
flip is a comparison. It happens immediately after the named result
is computed, numbering passes from zero.

| Tick | Sites | Input 0 | Copy with first result inverted |
| ---: | --- | --- | --- |
| 950 | 297 to 299 | 010 | 010 |
| 953 | 296 | 1 | 0 after the change |
| 1,791 | 150 | 0 | 1 |
| 1,796 | 149 | 1 | 1 |
| 2,634 | Counter at base 0 | One | One |
| 3,584 | 297 to 299 | 010 | 101 |
| 3,587 | 296 | 1 | 0 |
| 4,425 | 150 | 0 | 1 |

[Choose any twelve readings](../../general/scanner_search/README.md) by changing up to
eighteen initial sites. The input is fixed before the first tick.
[Try it in the simulator](https://rule30.computer/#circuits?demo=growth&mode=scanner&t=29927)
or [flip only the first result](https://rule30.computer/#circuits?demo=growth&mode=scanraw&flip=1&t=3587)
and inspect the next pass.

## One pass

The initial row has one fixed ultimately periodic left part. The
count is one, with the marker at site 200. The binary input begins
at site 202, least significant bit first. Farther right lie zeros.
The three operand sites are outside the certified part of the traveling
signal. Their values can vary even though its front is identical.

| Tick within a pass | What to read |
| ---: | --- |
| 950 | Sites 297, 298 and 299 carry a, b and c. |
| 952 | Sites 295, 296 and 297 carry 1, 0 and a AND (b OR c). |
| 953 | Site 296 holds the complement of a AND (b OR c). |
| 1,791 | At base 147, the new count equals that bit. Site 150 is its zero flag. |
| 1,795 | Sites 148, 149 and 150 carry 0, 1 and the zero flag. |
| 1,796 | Site 149 carries one on either branch. |
| 2,634 | The count is one at base 0 again. The whole right word continues. |

For a positive first result, the counter marker is at 347 at tick
1,791. For a zero it is at 150. The [single-bit launch](../feedback/README.md)
works with arbitrary data on the right. This matters on the next pass,
where the suffix can encode a long previous computation.

## One stationary detector

A single pattern at sites −2,352 through 296 marks exactly the
one results. The detector is enabled at every tick. The preceding
2,648 cells have a fixed pattern at each sample, regardless of the
input. Its internal Rule 30 evolution prevents a second occurrence
at any distance from 1 to 1,317 ticks. Every tick is that close
to some sample. The first sample is at 953.

## What is stored

The entire right half-row fits in a natural number s, with site 0
at bit zero. Let C be the fixed 2,634-bit control block in
[CompassDigits](../../../Rule30/CompassDigits.lean). The unedited recurrence is

    r = C | (s << 2634)
    E(r) = r XOR ((r >> 1) OR (r >> 2))
    measured = bit 1977 of E^953(r)
    next = E^2634(r)

The most significant one advances exactly 2,634 sites each pass.
The recurrence is injective. Every previous measured bit can be
recovered from a suffix of the current word. In the first word
after a read, start the suffix at site 1,977. Move its start 2,634
sites right for each additional pass. Invert the update on that
suffix for 1,681 ticks plus the elapsed whole passes. Its low bit
is the old measurement.

A sharper test replaces an arbitrary sequence of measured sites on
two copies. If the first difference is at pass n, the two rows at
pass n+1 differ at site 1,977 and agree everywhere to its right.
At pass n+1+k they differ at 1,977+2,634k and agree everywhere
farther right, whatever the subsequent replacements.

The inverse is a mathematical decoder. The running circuit reads
its own evolving word directly. The example above proves one
use of a previous result in the following read. It remains open
whether old results can be addressed and reused at arbitrary depths
or whether this fixed word machine is universal.

## Proofs and replay

Import [CompassRecord](../../../Rule30/CompassRecord.lean) in the namespace
`Rule30.Rotor.Front.Pair.Compass.Port.Wake`.

* [CompassWake](../../../Rule30/CompassWake.lean) and
  [CompassRenew](../../../Rule30/CompassRenew.lean) prove the three-cell
  measurement, conversion and restoration. [CompassScanner](../../../Rule30/CompassScanner.lean)
  proves `Live.state`, `Live.measure`, `Live.gates` and `Live.test`.
* [CompassDigits](../../../Rule30/CompassDigits.lean), [CompassController](../../../Rule30/CompassController.lean)
  and [CompassWhole](../../../Rule30/CompassWhole.lean) verify the integer
  recurrence for every finite input. [CompassChange](../../../Rule30/CompassChange.lean)
  proves the single-site comparison in `influence`.
* [CompassClock](../../../Rule30/CompassClock.lean) and
  [CompassAlarm](../../../Rule30/CompassAlarm.lean) prove the exact reporting
  times. [CompassMachine](../../../Rule30/CompassMachine.lean) supplies
  `simulation` and `has_encoding` in the shared format.
* [CompassArchive](../../../Rule30/CompassArchive.lean) and
  [CompassRecord](../../../Rule30/CompassRecord.lean) prove `Archive.stored`,
  `Archive.unbounded`, `Archive.unedited` and `Archive.permanent`.
* [Python](compass_scanner.py) follows the physical trajectory, checks
  every detector tick and verifies the word after each pass. The
  [tests](../../../tests/python/compass/test_compass_scanner.py) check the single-site change
  and growing addresses. [JavaScript](../../../docs/compass_scanner.mjs)
  prepares a window of the same fixed tape using
  `compassScannerSeed(value, rounds)`. The crop covers every required
  site through 2,634 times the requested round count. The Lean
  theorem does not put a bound on the number of passes.

## Other commands at the same interface

The larger command set uses the namespace
`Rule30.Rotor.Front.Pair.Compass.Port.Schedule`. At a command boundary
the count has its usual finite profile, the left tape supplies the
program and all remaining cells on the right are arbitrary.

* [CompassNand](../../../Rule30/CompassNand.lean) takes a bit a and count c
  to the complement of a AND [c is positive] in 843 ticks.
* [CompassSplice](../../../Rule30/CompassSplice.lean) makes either ordinary
  Compass command accept a free continuation. [CompassQuery](../../../Rule30/CompassQuery.lean)
  reads a count c ≥ 9q+3 and returns D XOR [c > 9q+3] as the next count.
* [CompassDriver](../../../Rule30/CompassDriver.lean) and
  [CompassSchedule](../../../Rule30/CompassSchedule.lean) compile these
  choices into one left tape. [CompassRepeat](../../../Rule30/CompassRepeat.lean)
  proves indefinite repetition of a list whose comparisons meet
  their input bounds at every visit. A finite schedule followed
  by plain travel uses the original fixed period-101 and blank exteriors.

The stationary scanner above uses a different read instruction to
obtain the three current data cells on each pass.
