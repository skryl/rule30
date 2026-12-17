# Two growing registers choose one another's operations

A [fixed eight-rule cyclic tag system](../../../Rule30/DoubleRelayBobbinCross.lean)
carries two independent positive counts x and y. In each round a
generated bit of control selects either one or three children for **every
record in an entire bank**. The same choice then applies to the other
bank. Both counts at least double every round. For every unequal initial
pair the selector switches aperiodically forever.

Two generated binary heads expose each selection. Both determine
actual later writes. [Tap](../../../Rule30/DoubleRelayBobbinCrossTap.lean)
reads them on one unedited Rule 30 trajectory using the ordinary
[moving Queue](../../compass_queue/overview/README.md). Locating the command openings still
requires the external reader.

Changing the two tripling instructions to erases makes an exact
inequality test. At the first parity disagreement the second bank
disappears, then the first disappears. Equal positive inputs grow
together forever. One source-bit edit on a generated record changes
all subsequent instructions on both packed banks.

## Literal records and instructions

Use X = 10000000, Y = 0100, A = 0010, B = 00010000. A packed record
takes eight commands and keeps the same phase for the next record.
A short record takes four and swaps the two halves of the program.
Input X^x Y^y at phase zero encodes x and y separately by concatenation.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Appendant on a high | A | BB | XXX | Y | A^a | BBB | XX | Y^b |

The multiplying table uses a = b = 3. The erasing table uses a = b = 0.
For either, write s(c,0) = 1 and s(c,1) = c, and let L(p,x) =
floor((5x+p)/2). The active half at the start of a round is p, meaning
actual phase 4p. All arithmetic below describes the results of ordinary
binary tag steps.

1. Read X^x Y^y. Each X uses phase 0 or 4. The Y records alternate
   between phases 1 and 5. The next tape is A^u B^v, where u = s(a,p)x
   and v = L(p,y). Its starting half is q = p XOR (y mod 2).
2. Read A^u B^v. The A records alternate between phases 2 and 6.
   Their number selects r = q XOR (u mod 2). All B records then use
   phase 3 or all use phase 7. The tape becomes X^w Y^z, with
   w = L(1−q,u) and z = s(b,r)v. Its starting half is r.

The two passes cost 8x+4y and 4u+8v binary commands.
[Run](../../../Rule30/DoubleRelayBobbinCrossRun.lean) proves the whole tape,
phase and clock after any number of rounds.
[Banks](../../../Rule30/DoubleRelayBobbinCrossBanks.lean) proves the actual
append for every indexed X and B, including the older unread suffix.

## Aperiodic operation of both packed banks

For a = b = 3, define the normalized difference

    D = x − y / s(3,p).

The division is exact on every reached state. If D' is the difference
in the next round, [Balance](../../../Rule30/DoubleRelayBobbinCrossBalance.lean)
proves

    2 D' = 5 s(3,p) D + r − p.

A nonzero difference keeps its sign and strictly increases in absolute
value. If two states have the same phase and sign and the difference
between their absolute D values is 2^k times an odd number, then their
packed selectors agree through index k and differ at k+1.
[Selector](../../../Rule30/DoubleRelayBobbinCrossSelector.lean) applies this
to any two distinct tails. For x ≠ y no positive shift of the selector
sequence can agree from any point on. Both multipliers recur beyond
every bound, on unbounded registers. When x = y the packed selector
stays low and the intermediate control still varies.

There is a separate [two-bit prefix theorem](../../../Rule30/DoubleRelayBobbinCrossChoice.lean).
For every sequence of k pairs (q,r), some positive x,y ≤ 2^k produce
exactly that prefix. Adding 2^k to y flips q at index k and adding
2^k to x flips r there, with an additional flip of r from y. These
changes preserve all earlier controls by the [lifting law](../../../Rule30/DoubleRelayBobbinCrossControl.lean).
Thus one can lift both seeds from one prescribed pair to the next.
The program is unchanged. The [full paired trace](../../../Rule30/DoubleRelayBobbinCrossInfinite.lean)
is aperiodic even on equal positive inputs.

### Where the selected children return

At the current round start T, put d = y / s(3,p). Two binary commands
have the same actual head bit p.

| Command | p = 0 | p = 1 |
| --- | --- | --- |
| T + 8x + 4d + 1 | Low in the first A | High in the extra Y records |
| T + 8x + 4y + 4x + 2 | Low in the first B | High in the extra A records |

The first tests output of the preceding B bank, except at initialization.
The second tests the X bank just read. All eight rules in this table are
nonempty, so both highs append and both lows skip. [Probe](../../../Rule30/DoubleRelayBobbinCrossProbe.lean)
orders the two reads strictly before the next round. The theorem
`recurring` gives both pairs 00 and 11 after any requested bound on
every unequal positive input.

For x = 2, y = 1 the first rounds give the following command dates.

| Start | p | x | y | q | r | Probe commands | Next counts |
| ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| 0 | 0 | 2 | 1 | 1 | 1 | 21, 30 | 5, 6 |
| 44 | 1 | 5 | 6 | 1 | 0 | 93, 130 | 37, 15 |
| 288 | 0 | 37 | 15 | 1 | 0 | 645, 794 | 92, 37 |
| 1088 | 0 | 92 | 37 | 1 | 1 | 1973, 2342 | 230, 276 |

The physical theorem uses the fixed Queue header for the chosen table,
the literal two-block input and blank exteriors. For command t at
authenticated opening u, set j = 3t. At tick u plus three times 2^j
panel periods, sample the laboratory site equal to the tick plus
moving tap j+1. No changes are made during the orbit. These are moving
samples with external timing. A stationary alarm remains open.

## Delayed cancellation

When a = b = 0, matching parities preserve phase zero, and each count
independently becomes floor(5x/2). A nonzero difference changes by a
factor 5/2 until it is odd. Thus if |x−y| = 2^k d with d odd, the
first disagreement is exactly round k. Every B erases and phase 4
takes over. The queue contains just X repeated ceil(5x_k/2) times.
The next pass erases it in exactly eight commands per record.
[Cancel](../../../Rule30/DoubleRelayBobbinCrossCancel.lean) and
[Time](../../../Rule30/DoubleRelayBobbinCrossTime.lean) prove the criterion and
first empty command. For example, 9 and 1 have three matching rounds.
At command 1216 the counts are 137 and 12. At command 3148 only 343
X records remain. The first empty command is 5892.

For every positive equal input and any number of preceding rounds, the
[one-bit diagnostic](../../../Rule30/DoubleRelayBobbinCrossEdit.lean) changes
only the first generated X high to zero. The eight positions remain.
One fewer A is produced, while the number of B records is unchanged.
Every B now erases, followed by every remaining X. Starting instead
with x = y+1, the same one-bit change prevents exhaustion forever.
These interventions change the **source tape**. A corresponding
one-cell physical reroute is not established.

## Replay

```sh
python3 -m research double_relay_bobbin_cross 2 1 --rounds 6
python3 -m research double_relay_bobbin_cross 9 1 --cancel --rounds 6
python3 -m research double_relay_bobbin_cross 2 1 --registers --rounds 40
python3 -m unittest tests.python.double_relay.test_double_relay_bobbin_cross
```

Default replay executes one bit at a time and checks each whole
generation, the packed writes and the selected probe locations.
The optional register projection skips tape expansion. The tests
also compare small cases with the independent cyclic tag interpreter
and check all 4^5 control prefixes. The Lean theorems cover unbounded
runs. The construction does not establish universality.
