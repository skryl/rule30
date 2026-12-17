# Four simultaneous cells report the two-counter program

Start one site west of the rightmost 1. Call that position C. Read
C, C−18, C−40 and C−62 together. Advance **143 ticks and 99 sites
west**. Repeat until the three western cells read 111.

This gives the exact instruction reports of the [Fold program](../fold/README.md)
on X = 0 and every natural Y. Each report contains the current label,
the result of any zero test and the selected next label. The observer
has no input width, counter balance, pending flag or memory across
frames. The final code ends the reports at halt or the silent loop.

[Frame.binary](../../../Rule30/DoubleRelayFrameInput.lean) gives both the
ordinary source simulation and this observer on the same row.
[Observed.unique and Observed.judgment](../../../Rule30/DoubleRelayFrameObserver.lean)
prove uniqueness of the transcript and identify the first stop code.
[Program.exact](../../../Rule30/DoubleRelayBlocksBoard.lean) identifies each
report with the corresponding ordinary instruction. The row evolves
by Rule 30 alone.

## The raw frame

C holds the live low bit q. The next three samples, in order, have
these meanings.

| Code | Meaning | Reports |
|---|---|---|
| 000 | Idle debit | None |
| 001 | Four DECY instructions and an INCX | 5 |
| 010 | Idle credit | None |
| 011 | Pay an X unit into Y twice, positive X retest | 5 |
| 100 | Remainder with b = 0 | 5 |
| 101 | Remainder with b = 1 | 5 |
| 110 | Pay the last X unit, zero X retest | 5 |
| 111 | Zero X scan and final Y judgment | 2 |

Every frame contains six transparent header digits followed by five
[Wire digits](../wire/README.md). The final frame has three idle
digits after judgment. The first body instruction begins 78 ticks
after launch. Consecutive body instructions are 13 ticks apart.

The triangular preload can mix the information for adjacent commands.
[Frame.change](../../../Rule30/DoubleRelayFramePins.lean) proves a pin can be
made equal to a desired bit by XORing its command with a mask depending
only on preceding header digits. Calibrate three such digits and follow
them by their mirror image. This restores q. [Frame.known](../../../Rule30/DoubleRelayFrameTag.lean)
shows that the three raw pins have exactly the requested code. Changes
of input may require other initial patch bits to change.

## Literal copies replace control flags

Supply Y in little-endian order. Keep one upper zero for the inputs
0 and 1, and remove redundant high zeroes. With w upper bits the exact
number of frames is `2·2^w − w − 1`. At a level with upper list b::bs,
let u be the length of bs.

* For each bit c of bs, from low to high, supply 1, 2, 4, … copies of
  00c. These debit frames count the integer n represented by bs.
* Supply 10b. The ordinary remainder instructions write b XOR q.
* Supply the same numbers of copies of 01c. Replace the very last
  frame by 110. When bs is empty there are no credits to replace.
  A nonempty bs ends in one, so the last credit always pays a real
  unit. Its X retest takes the zero exit.
* Continue with bs. After the final level supply 111.

The layout copies original bits and uses constants. No transfer
sizes, partial parities or branch results have to be computed to
build it. [Frame.ordered](../../../Rule30/DoubleRelayFrameOrder.lean) verifies
the active groups against the natural counters. Compared with
[Blocks](../blocks/README.md), this uses more literal copies and
requires a canonical top bit. Every frame has the same geometry.

At m digits the finite patch uses at most `(365m+456)/3` cells
between the common period-143 west and blank east exteriors. The
stationary alarm date is `D = 13m + 53 + 26·Window.index(13m)`,
at most `(715m+939)/3`. Precisely when Y has odd popcount, site 2
first starts 00 at D and first misses a high of its 11-tick rhythm
at D+1. The first 000 at sites 1 through 3 is then at D. Otherwise
the rhythm continues forever and all three events are absent.

## A generated bit selects INCY or DECY

Read times below relative to the beginning of any remainder frame.
At the last instruction X holds n and Y is zero.

| Tick | Site | Physical value |
|---|---|---|
| 0 | C | Incoming q |
| 0 | C−62 | Header literal b |
| 117 | C−99 | Operand b |
| 117 | C−81 | q |
| 128 | C−88 | Sign r = b XOR q |
| 130 | C−90 | PC selector r |
| 143 | C−99 | New low digit r at the operand site |

[Frame.switch](../../../Rule30/DoubleRelayFrameContact.lean) and
[Branch](../../../Rule30/DoubleRelayFrameSwitch.lean) establish both live
configurations. Selector 1 issues INCY and selector 0 issues DECY
on zero. Both reach scan with unchanged X. For positive n,
[Frame.returned](../../../Rule30/DoubleRelayFrameLoop.lean) follows the
credits into another complete program starting on X = 0 and
Y = 2n+r.

Flip only the sign at tick 128. This changes the opcode two ticks
later, with the same X and the same Y = 0 at that decision.
Every subsequent frame starts with the opposite low bit, the exact
same three header cells and the entire lower half-line unchanged.
[Frame.intervention](../../../Rule30/DoubleRelayFrameEdit.lean) proves this
for any selected level and reverses the fixed detector verdict,
retaining the earlier column history including the crossing pair.
This is a separate intervention on the PC. The altered suffix starts
at the forced instruction.

## Replay

```sh
lake build Rule30.DoubleRelayFrameEdit
python3 -m unittest discover -s tests -p test_double_relay_frame.py -v
python3 -m research double_relay_frame 13
python3 -m research double_relay_frame 13 --edit 1
```

Y = 13 gives 12 frames and 57 reports. The three decisive signs
are at (tick, site) = (557, 15834), (1272, 15339), (1558, 15141).
The ordinary first pair begins at 31773. Flipping the second sign
switches from DECY to INCY, changes the following Y from 2 to 3
and leaves the detector silent forever.

`observe(row)` reads the row alone, growing its finite cones on
demand. The tests also use a separate physical sampler to check
the raw frame pins, signs, writes and detector column. The schedule
in this result still uses an external uniform 143-tick clock and
a moving four-cell reader for the program reports. Only the
terminal detectors are fixed in space. The number of frames is
exponential in binary width. This covers a single program.
