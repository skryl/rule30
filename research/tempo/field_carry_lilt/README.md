# A missing beat controlled by two actual Queue taps

Use Choral's installation unchanged. At site −8720, on every tick, check
whether the latest eleven readings, oldest first, equal `10100111101`.
Compare this occurrence bit to itself 447663 ticks ago as soon as both
windows are available. No launch phases, initial mark date or program
bits enter the comparison. This is an external local temporal predicate.

For every input word `w`, the tag tape is `Recur.Tag.input (Peal.deck w)`.
The fixed-exterior theorem `Lilt.encoded` supplies a single Encoding across
all word lengths for any prescribed margin of extra tests. The first
occurrence mismatch is a genuinely missing occurrence. It exists exactly
when the specified cyclic tag system reaches its marked command. On the
silent case the raw site repeats starting at tick zero and the occurrence
bit takes both values. This family recognizes the regular condition that
the word contains a one.

If the first one is at zero-based index `n`, put `C = 447663*n + 754720`.
Theorems `Lilt.dates` and `Lilt.exactly` fix the following times.

| Event | Date |
| --- | --- |
| First marked cyclic tag command | `288*w.length + 473 + 64*n` |
| Raw first tap at −8577 | `C − 1` |
| Second tap and joint high at −8580 | `C` |
| First missing occurrence at −8720 | `C + 613` |
| First completed Oak pair report at −8720 | `C + 31904` |

## Causal tests

`Tap.trace` toggles one, both or neither actual taps at their respective
coordinates and otherwise follows ordinary Rule 30. The trace at a
toggle time includes the toggle. `Lilt.original` proves that the unchanged
case is the original orbit. `Lilt.readings` and `untouched` certify both
taps and show that editing the first still lets the second be read.

`Lilt.fixedDecision` proves the first missed occurrence is at `C + 613`
if and only if the two physical tap bits in the tested orbit differ.
Both single toggles prevent that loss. Both together restore it. Applied
to the silent orbit at the same pair number, either single toggle creates
that exact first loss. Toggling both keeps the predicate periodic forever.
On the uncut single-one program either single toggle restores the entire
silent occurrence history forever. `Lilt.exchange` proves equality at
every tick. On fixed-exterior positive rows, the guarantees for edited
histories extend through `Peal.reaches w d`, with arbitrary margin `d`.
Any later positives on a general multi-one word are separate events.

The edited transmission changes every later Queue selector exactly
according to toggle parity (`Tap.renewed`). It also changes the complete
Oak signal history (`Tap.diagnostic`). The independent raw clock on site
−7834 still senses the primer early on the marked branch. On a silent
branch either isolated tap produces its first raw discrepancy there at
`C + 742` or `C + 746`, respectively. Two toggles there still change the
raw clock, even though they restore the masked clock and all later
selectors. This separates the two observations.

## Checking the mask

On site −8720 the first possible primer discrepancy is at relative tick
7830 of the contact turn. The two packed rows in `Lilt` certify 2310
initial western cells and 80 upper cells. Kernel reduction checks every
injected primer pair, the eleven gate bits, eleven nine-bit Field packets
and every station reading during those 1100 ticks. The inputs are proved
by left permutivity. Any rightmost wrong initial bit would disagree on
its designated observation. During the vulnerable interval neither
operand produces the eleven-bit word. Their last ten primer samples
agree. The entire 570-tick Field transfer is shielded at this lower
site, including both diagnostics. Then the two Guard waves agree through
relative tick 43 and the occurrence differs on tick 44.

Run `python -m research compass_bell_crest_tempo_field_carry_lilt 1` or add
`--edit 5 1 0` or `--edit 5 0 1` for the single changes. The independent
test covers all eight combinations on the silent and single-one words.
It compares the complete occurrence histories within the replay, as
well as both alarm dates, raw contacts and all later selectors.
