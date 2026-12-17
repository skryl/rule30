# Two serial populations on the live paired reader

Duet converts every literal binary tape of the 14-command SparseTag
table to a Chime input. The conversion takes the sign fields in
`SparseTag.questions`, counts each sign separately and emits their
binary digits from low to high. For a field of length n the width is
the bit length of n, including zero width for an empty field. In
particular it never tests the counts for equality. There are at most
4 times the original tape length plus one pairs of digits.

For a digit pair x, y the operand stream is `1001xy`. After the last
digit, the productive `100` tail of Chime supplies the operands for
zero pairs indefinitely. All six turns use the same Rule 30 reader.
Each turn presents two real Queue contacts. `Duet.visits` identifies
their live source heads in the converted Chime tape.

## What the cells do

The selector entering a packet is the parity of all earlier digit
disagreements. The first four turns return that selector. The next
two toggle it on a low digit. The final selector therefore flips
precisely when the two digits differ.

Until the first differing digit, the raw first and second taps of
the last turn read x and y themselves. For x = 0 and y = 1 the first
joint high is at that reply. For x = 1 and y = 0 the first joint high
comes on the next turn, whose selector has just been written. A
change at either tap flips that next selector, changes its wait from
one to three ticks and inverts every later selector. The two edits
together cancel in the alarm and all subsequent selectors. The edits
are diagnostic runs only.

## Continuous detectors

The four-sample Ping onset test reports the start of each run of
actual marks on the converted tag stream. The first Ping on the
actual orbit is equivalent to a SparseTag mark. The language of raw
tapes is nonregular. See `Duet.actual`, `nonregular` and `byWhen`.

A second test reports every unequal digit. Sample site −8720, let
P = 149221, and check every tick t for which all lags exist.

* The samples at lags 4P+793, 3P+793 and 2P+793 must be 1, 1, 0.
* The samples at lags 2P and 0 must differ.

These five bits force the correct phase. Digit i reports exactly at
P(6i+5)+9228. The first differing pair reports 611 or 613 ticks after
the relevant real second head. A single edit at either tap of digit
i toggles that digit's alarm and leaves every other alarm unchanged.

The uncut installation has an eventually periodic western tail which
can depend on the input. The theorem concerns the two specific tag
tables with a conversion between them. It does not recover live
SparseTag configurations from the Rule 30 rows.

## Replay

Run `python -m research compass_bell_crest_tempo_field_carry_duet 0001`, or add
`--edit 1 1 0` or `--edit 1 0 1`. The replay independently interprets
both tag programs, reads the two real contacts, and scans the one
stationary cell without a supplied turn phase.
