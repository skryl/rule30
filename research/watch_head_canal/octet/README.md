# Octet · a common phase for many different rejection sites

One fixed Rule 30 installation plan handles a marked tape and
2n unmarked tapes of the same length. **At least ⌈n/8⌉ distinct later
trial indices are essential on that single plan.** The period, clock
phase, initial moving ray, tap date, positions of every comparison
and potential loss date are identical. All that changes between
these cases is the input data.

Both outcomes can present a high at the selected Queue cell. The
marked high belongs to the actual first generated marked parse.
Every unmarked high has no nonempty parse there. Until the critical
trial each high gives the same 19-cell local comparator word as the
marked tape at every trial. At that trial the entire half-line from
the west through the register differs in only one cell.

* On the marked execution, site 2 misses its first high after a
  prefix of exact `01111011111` cycles. Sites −2 through 1 give
  their first `0011` one tick later.
* With any of the allowed deletions, the period at site 2 is
  exactly 11 forever. The unmarked source keeps writing.
* For each exposed deletion, complement either physical operand
  at its unique rejection trial. Both the oscillator break and
  the alarm now occur. A one-operand intervention at any other
  trial preserves the original rhythm forever.
* On the marked execution, changing the generated head alone
  removes every marked parse at that date and keeps the oscillator
  intact forever. Changing a single operand at any later
  comparison also vetoes every report.

All interventions are separate diagnostic runs. The ordinary
installation needs no edits, live sampling schedule or external
controller after tick zero.

## Raw tapes

The [SparseTag](../../../Rule30/SparseTag.lean) table has 14 phases and
marks an occupied phase 3. In the input frames U, D and E the
only high bit is at offset 7, 1 or 10 respectively. The intact
input is U^(n+1) D U^n E, of length 28n+42. Its complete first
pass generates the corresponding seven-bit tokens. The first mark
is at zero-based command

    28n + 42 + 14(n+1) + 3.

A deletion replaces the i-th U of the left arm, 0 ≤ i < n,
by fourteen low bits, with an optional high at offset 6. That phase
has an empty appendant. Both replacements leave equal arms after
the first pass. They have no mark and continue to write indefinitely.

The [Duplex](../duplex/README.md) operator receives the
candidate bit at site m = q+t. At trial 0 it gets a fixed agreeing
pair. At trial i+1 it compares raw bits 14i+7 and 14(n+2+i)+7.
After the n pairs, it sees only agreeing padding. The physical pair
at trial k occupies sites m−7k−7 and m−7k−6 at tick t+9k.
Nine ticks later the former first operand site contains the next
register. An exposed deletion at i leaves that register high through
trial i+1, then low at all later stages. Even replacing the entire
candidate cell and its eastern continuation at the tap date cannot
make a deleted input fire.

## Why one phase works for many positions

Let f be the temporal sequence on the selected moving ray of the
reference Fast clock, sampled every period 2^28. Its half-period
H = 2^(3·index+1) complements the bit. Let R be the rank at the
intact generated mark. At deletion i put d = 2^(42i+19).
The two possible raw rank deficits are exactly 7d and 8d. With
phase r the three readings are

    f(r+R),  f(r+R−7d),  f(r+R−8d).

Score a position if either deleted reading agrees with the first.
Fix i and consider r, r+d, …, r+7d. If all eight fail, then
consecutive intact readings agree. Each compares unequally with
the same deleted reading shared between those phases. But the
final 7d comparison then compares the last intact reading with
the first, a contradiction.

Summing over a whole period and rotating gives a per-position
success fraction of at least one eighth. Summing over positions
gives one common phase with at least ⌈n/8⌉ successes. Adding H
if necessary makes the intact bit high without changing any score.
No statistical property of Rule 30 is assumed. The finite maximum
scan in the encoder is one explicit way to select that phase.

## What installation computes

For each input length the encoder prepares a fixed reference
trajectory, target date from the known intact rank, and a phase
by the finite column scan above. The scan is over the reference
column and all candidate offsets. Its cost can be enormous. In
particular, the theorem offers no practical small bound on the
time to compute the placement. The input does not select the
phase or the trial index. Its contributions are the ordinary raw
Queue launch rank and the two fixed arrays of literal bits. The
initial strip uses inverse steering just as in Duplex, so it can
change on many cells when one raw bit changes.

With C = Duel.budget(28n+42)+n+2, set K = t+C, T = 9K+1,
q = 159+104T+7K+1. The potential first missing high is at
209T+314. All these parameters depend only on n. All boards agree
at times v through T on sites strictly below 142+72T+32v. A finite
interval starting at 9 lies between a common period-143 western
ether and a blank eastern tail.

The trial index is genuinely unknown to this layout. A prepared
Queue date is still used. Later checks compare input literals,
and their aggregate alone distinguishes the offered tapes. The
generated head is necessary in the physical intervention sense.
This particular promise by itself has a regular separator. The
[earlier Tide construction](../duplex/README.md) supplies a
separate nonregular promise. General untimed detection of an
arbitrary first marked Queue command remains open.

## Checks

Import `Rule30.WatchHeadCanalOctetResult`. In
`Rule30.SparseTag.Octet`, the main results are `many`, `arbitrary`,
`sites`, `works`, `advancing`, `positiveEdits`, `continuing`,
`prior`, `single`, `firstDrop`, `shield` and `common`. The general
averaging lemmas are in `Rule30.Cable.Octet`.

    python -m research watch_head_canal_octet
    python -m unittest test_watch_head_canal_octet.py

The executable checks the literal source and the rank formulas,
and tests the averaging argument on short anti-periodic columns.
For an affordable whole-receiver demonstration it uses one short
high sender for all four n=3 cases. These are separate checks.
The full-scale raw-clock connection and infinite-time results are
proved in Lean.

| n=3 tape | First source mark | Register history in the short replay | First loss | First alarm |
|---|---|---|---|---|
| Intact | 185 | 11111 | 9928 | 9929 |
| Missing 0 | None | 11000 | None seen | None seen |
| Missing 1 | None | 11100 | None seen | None seen |
| Missing 2 | None | 11110 | None seen | None seen |
