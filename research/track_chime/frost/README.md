# The first raw one on a westbound scan

A flag can now stop on the **first ordinary Rule 30 cell equal to
one**. No background copy, phase reference or test involving other
cells is required for a single comparison. The row starts with the
literal input and tag header between two blank exteriors.

The scan still uses a growing **auxiliary circuit**. A high cell
stops a flag. The observer's stored residue, pulse and dividers
decide whether that stop represents a halt. Site zero receives
a bit of the observer. A one in the raw Rule 30 orbit alone does
not imply halt, and universality of the binary rule remains open.

## Two raw readings per westward step

The first literal bit is at 15. Call the first blank column beyond
the whole input and tag header K. Trial n enters at column n and
ordinary tick n. The finite [startup chains](../slate/README.md)
launch active flags every 2^K trials and send a separate train
of queue pulses. The two signals enter together.

On step i the trial is at x = n−i, tick n+i.

1. Read the raw cell at x. If the flag survives, its value was zero.
2. Read the raw cell at x−1 on that same row. A surviving flag
   again expires on a one. Both writer transitions also process
   their pulse and any pending release, as in
   [Snap](../snap/README.md).
3. The pair of writer memories travels east by one. The message
   carrying the flag, pulse and accumulated alarm travels west by
   one. Every contact therefore uses the same two adjacent raw
   sites relative to the current message.

The right reading has moving coordinate −2i and the left −2i−1.
Successive steps examine every ray without gaps. On the unshifted
reference row both sites lie beyond the leftmost one, so the
expected bit is always zero. The rightmost difference moves east
one site per tick under Rule 30. Its intersection with the scan
is exactly the first raw one. The circuit need not construct the
reference row.

## Why the arrival time is fixed

The first high in a trial occurs before it reaches zero. This
follows from the initial one at site 15, whose westward front
also travels one site per tick. Thus by the time trial n reaches
zero it has seen every contact capable of setting its alarm. Its
arrival is **always tick 2n**, regardless of the moving ray that
stopped the flag. The message carries the result itself.

For every finite table and input, the set of trial numbers carrying
an alarm is exactly the same as in [Slate](../slate/README.md).
The clocks differ in the spacings of their rays. Inserting or
removing idle rays leaves the working messages and alarm trials
unchanged. For the [fixed five-rule interpreter](../../penta/overview/README.md), the
alarm recurs at site zero of this auxiliary layer after every
finite cutoff exactly when the input two-counter machine halts.

## Four exact replays

```sh
python -m research track_chime_frost --count 3
python -m unittest discover -s tests -p test_track_chime_frost.py
```

The [SIMD runner](../../../native/track_chime_frost.cpp) advances a closed 128-ray
suffix through every ordinary tick. Each one-rule fixture uses
21 binary dividers batched as a bounded counter. The sparse
auxiliary transitions process launches and their descendants. The
monitor prints contacts and retries without controlling the scan.
The [wrapper](track_chime_frost.py) checks the raw readings, then
calculates arrival at zero from the trial number. The long final
flight through idle sites is covered by the proof.

| Initial | Appendant | Heads | Right then left at the contacts | First alarm set | Return due at zero |
| --- | --- | --- | --- | ---: | ---: |
| 1 | 0 | 1, 0, empty | 01, 11, 01 | 134,217,753 | 268,435,456 |
| 1 | 1 | 1, 1, 1 | 11, 01, 01 | | |
| 0 | 0 | 0, empty, empty | 01, 01, 01 | 16,777,233 | 33,554,432 |
| 0 | 1 | 0, empty, empty | 01, 10, 10 | 16,777,236 | 33,554,432 |

The last two cases set their alarms at different locations and
times. Their returns coincide at zero. Both send a retry due at
100,663,296. The first case consumes its generated zero before
announcing exhaustion.

## Lean checks

* [Seed](../../../Rule30/TrackChimeFrostSeed.lean) and
  [Rank](../../../Rule30/TrackChimeFrostRank.lean) prove the literal layout,
  blank reference, first raw one and exact firing ranks.
* [Net](../../../Rule30/TrackChimeFrostNet.lean) proves invariance under
  changes in the spacing of idle rays. [Machine](../../../Rule30/TrackChimeFrostMachine.lean)
  applies the finite writer to a single raw cell at a time.
* [Pair](../../../Rule30/TrackChimeFrostPair.lean) gives `Frost.localStep`,
  the two opposed directions of motion, and `Frost.arrived`,
  the exact site-zero timing.
* [Result](../../../Rule30/TrackChimeFrostResult.lean) proves the necessary
  raw contact in `Frost.required`, repeated alarm dates in
  `Frost.receipt` and the auxiliary halt equivalences in
  `Frost.universal` and `Frost.skipped`.
