# The fixed universal eight-rule program on a finite observation window

The eight cyclic-tag appendants have just one parameter, a binary
payload P. Choose **any nonempty even-length P** and any literal
binary input w. One ordinary Rule 30 run gives complete X and Y
tapes and phases through the first variable-length write and the
next turn that consumes it. This includes the [fixed universal
payload](../../../Rule30/DoubleRelayBobbinTrackFixed.lean). No
exhaustion condition, runtime estimate or simulation result is used
to prepare its row.

The source is universal. The proved physical correspondence is
finite. An external reader samples the cells at fixed dates and
removes vacant slots. No autonomous halt detector for these
unrestricted words has been proved.

[Source](../../../Rule30/TrackSpoolSwitch.lean) ·
[Next turn](../../../Rule30/TrackSpoolSwitchTurn.lean) ·
[All dates](../../../Rule30/TrackSpoolSwitchRun.lean) ·
[Fixed payload](../../../Rule30/TrackSpoolSwitchFixed.lean)

## How many turns

For nonempty w, write its length as 2^h × (2t+1). The tag
program starts in phase 0 with eight cells per letter. X means
a full tape of such letters. Y is the intermediate instruction
script. Each turn comprises two whole passes, X then Y.

| Turn | X input | Phase |
| --- | --- | --- |
| 0 through h | Every 2^k-th original bit, starting at zero | 0 |
| h+1 | Every 2^(h+1)-th original bit | 4 |
| h+2 | Concatenation of one zero or P per selected bit | 4 if t is odd, otherwise 0 |
| h+3 | Actual next selection and write on that concatenation | Returned carry |

The selected original positions are 2^h × (4j+2), in order.
There are m = floor((t+1)/2) of them. A selected zero writes
one zero. A selected one writes the whole string P. The next
turn crosses those generated records. Each singleton changes
the parity of every subsequent selection. A copy of P preserves
it because P has even length.

For every turn in the table both X and Y are proved. This is
**2h+8 observations**, at pass numbers 0 through 2h+7. If w is
empty, its reported tape remains empty. The claim for the fixed
source covers the actual inputs encoding arbitrary finite
two-counter programs and their initial counters.

## The board and its width

The board orders the selected bits first, preceded by one control
bit t mod 2. Then comes the original word, with the already moved
bits replaced by fixed ones. Each literal changes one physical
site. The order and all control information depend only on the
length.

Let N be the length of P. Use these bounds.

```text
C = (8N + 12)(N + 1)^2
r = 3C + 1
pitch = 75 + 20r
W = pitch × (1 + m + length(w))
```

A single produced letter needs at most 8N+12 cells in its X or
Y representation. A P record can give at most (N+1)² letters on
the following turn. There are three banks. C and r are deliberately
loose upper bounds. The fixed universal source has a very large
program word, and the proof does not imply practical execution
at that scale.

Write the W sites from east to west in lanes, starting at z.
A lane with bit b is

```text
0001111110   (1110011100)^(r+3)   11b00   (1110011100)^(r+3)
```

Every other site is the same period-five background, high when
(z−site) mod 5 is less than three. Lane j starts at z−pitch×j.
Its mutable bit is 42+10r sites farther west.

[Layout and literal positions](../../../Rule30/TrackSpoolSwitchBoard.lean) ·
[Width bounds](../../../Rule30/TrackSpoolSwitchWindow.lean)

## Which physical cells the reader uses

At pass i put T = 30 × 2^(W+i). At T−12 a prefix-return proof
gives a length-ten panel repeated r times in each lane.
Its first site is 75+10r sites west of that lane's start, translated
east by T−12. Every index below counts from zero, westward.
The incoming scanning bit q starts as t mod 2 after the control.
The core begins at the mutable bit minus two **lane offsets**,
so its first three raw values are q, q and q XOR (1−b).

| Site at T−12 | High exactly when |
| --- | --- |
| Panel offset 0 | q = 0 and b = 0 |
| Panel offset 4 | q = 0 and b = 1 |
| Panel offset 5 | q = 1 and b = 1 |
| Panel offset 1 | Never |
| Core offset 2 | The outgoing carry is high |

The first 2h+6 observations take place at **T−11**. One local
Rule 30 update puts b at panel offset 1 and its complement at
core offset 1. These are fixed sites of the preceding row's
geometry. The complement supplies the one high of a possible
zero record. The bit itself supplies each required high of a
possible one or payload record. Padding taps come from the
periodic region east of the board.

The next X and Y observations take place at **T−12** on later
returns. The three displayed panel products choose the occupied
banks. For a copy of P the two possible fixed masks come from
selecting its even or odd positions. When the incoming global
phase is 4, those selected bits are themselves substituted.
The last active core supplies the new phase, which selects the
proper Y script. This reader does not recompute the accumulated
parity. Its job still includes sampling scheduled sites, selecting
the script and omitting slots whose cells are all zero.

[Physical cells](../../../Rule30/TrackSpoolSwitchPins.lean) ·
[Literal reads](../../../Rule30/TrackSpoolSwitchEarly.lean) ·
[Consuming the written records](../../../Rule30/TrackSpoolSwitchLate.lean)

### Intervention on a generated record

A zero writes a Y record with exactly one high at record offset 2.
That physical site lies on the same right-moving ray as the later
outgoing parity. In a separate diagnostic run, reversing only this
site reverses the outgoing parity at the following X. For the last
selected bit this changes the actual reported cursor. When the bit
is one the corresponding zero slot is vacant, and adding the high
reverses the same cursor. This diagnostic is independent of the
untouched trajectory theorem. It does not establish that the edited
tape remains a valid source configuration.

[Single-cell proof](../../../Rule30/TrackSpoolSwitchCut.lean)

## Replay

```sh
lake build Rule30.TrackSpoolSwitchCut Rule30.TrackSpoolSwitchFixed
python3 -m research.track.spool.switch 1001 110011111101001
python3 -m research.track.spool.switch 10 0010101 --literal
python3 -m unittest tests.python.track.test_track_spool_switch
```

The replay constructs the short panels by exact inverse scans and
compares every tape and phase with individual cyclic-tag pops.
Literal mode scans all W sites. The compact mode first checks
that stock repetition preserves the incoming column state. Neither
mode runs 2^W ordinary ticks. The Lean result connects those finite
scans to the unmodified trajectory.

[Replay](switch.py) · [Tests](../../../tests/python/track/test_track_spool_switch.py)
