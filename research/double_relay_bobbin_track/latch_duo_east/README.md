# Repeated physical Duo reads and straight 0110 words

Use the [literal Duo source](../latch_duo/README.md)
on its original blank background. Each command can supply any finite
number of strictly eastward copies, with no common upper bound.
One may choose the Flare phase of every copy independently.
[East.Preview.raw](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWord.lean)
also gives a test using **four consecutive cells of a row or column**.
The word is 0110 exactly for high commands, including data from
earlier writes.

The reader still needs the moving Walker to identify the authentic
strobe of each command. The physical row has 0110 lookalikes at other
dates, including the very calibration used here. A sender that acts
only on authentic commands and delivers them to the fixed receiver
remains open.

## Coordinates and retries

The initial row is `10`, the padded input, the table header and a
final `1`, with zeros everywhere else. Write S for the literal board
period, i for the zero-based padded command index and U = S · 8^i.
Let D be minus the tap at rank 3i+1. For the current expanded queue
with octal body B, the external Walker reads at

    t = 1 + U · (B + 4)
    x = t − D.

Every k ≥ 0 gives another read at

    tₖ = t + 28Uk
    xₖ = x + 28Uk.

[East.copy and East.east](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEast.lean)
verify equality of the raw cell and preservation of the entire eastern
half-line in the moving frame. The shift is seven complete tap returns.
Every date is congruent to t modulo 7 and to 1 modulo 2^20 on the
tuned family.

[The order bound](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastOrder.lean)
uses 3i+5 < D < 4U. Sites are positive for k ≥ 1. For i < j, the
date of copy r at i precedes the **site coordinate** of copy s at j
whenever r+2 ≤ 8s. In particular 0 < r ≤ 2s suffices. This leaves
room for westbound transport at any common positive cost per site,
conditional on a physical implementation.

Every 143 consecutive indices cover every residue of xₖ modulo 143
once and every Flare phase (38 + xₖ + 39tₖ) modulo 143 once.
[The selector](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastPhase.lean)
inverts 28, 40 and the power of two U modulo 143. For arbitrary
counts N(i), put M(i) = N(0) + … + N(i). Allocate the window

    143 · (M(i) + j) + {0,…,142}       for 0 ≤ j < N(i).

All choices have 143M(i) ≤ k < 286M(i), so the order condition
holds across commands. [East.Flex](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastFlex.lean)
allows the counts to increase or decrease freely, including zero for
a command not requested. The two-high receiver requires at least one
delivery from every relevant high.

## A physical four-cell word at a predictable offset

The 3i+3 cells east of a contact are zero. On a high, Rule 30 propagates
the one at speed one and toggles both cells immediately west of
the front on each tick. The finite reach of this fact grows with i.
[East.corridor and East.train](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastBeam.lean)
give both the clear region and the repeated packets. Toggling the
initial contact alone toggles all of its copies, with the same
eastward clearance.

The following choice gives **one origin and orientation for all
fourth retries of a given command**. At the earlier calibration date

    c = 1 + 10U

record the two cells at c−D−1 and c−D−2, in that order, as p and q.
For every positive retry 4k the calibration is strictly earlier.
It depends only on the literal orbit and i. No earlier queue decision
is needed to locate these two cells.

On a high, B = 6 + 8B' and the suffix body B' is even. Hence
B + 4 + 112k is congruent to 10 modulo 16. By tap periodicity this
fixes both western neighbors at the later contact to p and q.
[East.Preview.held](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastPreview.lean)
proves this even when the original queue has been exhausted.
The relation is needed only on highs.

For i ≥ 16 set δ = 0 when p is one and δ = 7 otherwise. Take δ = 0
for the first sixteen commands, all low by construction. At

    T = t₄ₖ + δ
    A = x₄ₖ + δ

use exactly one of the following tests.

| Calibration | Four cells in reading order |
|---|---|
| p = q | Site A+1 at ticks T through T+3 |
| p ≠ q | Sites A−2 through A+1 at tick T |

A high produces 0110 at these coordinates. A low cannot produce
0110 there, even if its western cells disagree with the calibration.
[The local proof](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastPacket.lean)
uses the odd delay to toggle the near bit to one on a high.
[The literal proof](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWord.lean)
removes the auxiliary packet conditions. Its single-cell intervention
at the initial high suppresses every such 0110 on the edited run.

The start T still has the correct residue modulo seven. Its residue
modulo 2^20 can be 1 or 8. The original raw bit at t₄ₖ retains
the fixed slot residue 1. [Preview.readout_at](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWord.lean)
allows each initial zero of a four-cell test to be placed at a prescribed
Flare phase. [Preview.same and Preview.different](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastPreviewPhase.lean)
give temporal separation even after the last cell of a vertical word.

The calibration itself is a useful negative control.
[Preview.echo](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWord.lean)
proves that at c + δ the same four-cell test **always** reads 0110
for i ≥ 16, even if the command is low. Thus the word alone cannot
authenticate the appointment.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoEastWord
python3 -m research double_relay_bobbin_track_latch_duo_east
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_duo_east.py
```

[The replay](double_relay_bobbin_track_latch_duo_east.py) uses the
external CTS clock for exact dates. The command counts cycle through
1, 2, 3 and 4. For payload 001 and eleven zero input letters,
the first gap match lands on padded command 634. Changing the last
letter to one gives no matches through command 1600.
[The tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_latch_duo_east.py)
vary the retry counts, requested phases, surviving subsets and all
143 unknown offset residues. They run the short packet light cone
directly under every calibration. Computing the enormous literal
tap distances and evolving the complete physical source through those
dates is outside the numerical replay. The unbounded orbit statements
are proved in Lean.
