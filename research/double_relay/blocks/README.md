# Online instruction reports from two-counter transfers

The [Fold machine](../fold/README.md) runs with a **single bit
sampled per slot in time order**. Its observer has three Boolean
flags and a clock schedule depending only on the binary width.
The same fixed 21-label program applies to every input. Each report
gives the current label, the zero test for a decrement and the next
label. Reports continue until the program halts or enters its silent
loop.

[Blocks.clocked](../../../Rule30/DoubleRelayBlocksOnline.lean) and
[Program.exact](../../../Rule30/DoubleRelayBlocksBoard.lean) prove this for
every binary Y starting with X zero. [Blocks.binary](../../../Rule30/DoubleRelayBlocksInput.lean)
also gives the simulation relation and exact stationary verdict.
The first temporal 00 at site 2, the first 000 at sites 1 through 3
and the first missing high of the 11-tick rhythm are determined by
the same physical orbit. The first two occur at the common width
date D, the third at D+1, precisely when Y has an odd number of
set bits. Otherwise all three are absent forever.

## Clock and input copies

Let q denote the low bit of Y and let w count the upper bits, in
little-endian order. Use one upper zero for the shortest words.
The guarded initial head receives q. Each upper bit b supplies one
level with u further bits. The level has these slots in order.

| Slots | Commands in each | Repetitions |
|---|---|---|
| Debit strip | Header for each further bit followed by groups of 00000 | Group counts 1, 2, 4, …, 2^(u−1) |
| Remainder | Header for b followed by 000d0 | Once, d = 2b |
| Credit strip | Header for each further bit followed by groups of 00022 | Group counts 1, 2, 4, …, 2^(u−1) |
| Last credit | 00022 | Once |

A header for c consists of the two digits 2c, 2c. It preserves the
live low bit. There are no strips when u is zero. A final 00 slot
follows the last level. These are [Wire](../wire/README.md)
signed digits, staged by the triangular inverse. Each digit takes
13 Rule 30 ticks and moves the head nine sites west.

[Layout](../../../Rule30/DoubleRelayBlocksLayout.lean) depends only on the
input copies and width. There are w² two-digit headers and w
input-bearing remainder digits. No transfer size or branch has to
be computed to build them. The exact number of digits is
`m = 10·2^w + 2w² − 8` by [exactSize](../../../Rule30/DoubleRelayBlocksWidth.lean).
The finite patch has at most `(365m+456)/3` cells between the fixed
period-143 west and blank east exteriors. The common date is
`D = 13m + 53 + 26·Window.index(13m)`, at most `(715m+939)/3`.

## How one bit suffices at each slot

At the opening of a header the observer samples the site 18 places
west of the head. On every other slot it can sample the head itself.
There is no suffix search. [Blocks.issue](../../../Rule30/DoubleRelayBlocksClock.lean)
maintains three flags, initially enabled, no pending credit and
header bit zero.

* A header saves its sampled bit. Every group of a debit strip with
  header one issues four DECY instructions and an INCX. A zero header
  leaves that block idle. Thus the active groups exactly count the
  integer n given by the further bits.
* The remainder uses b and the current guarded q. When enabled it
  issues five instructions taking Y from 2b+q to b XOR q. If n is
  positive, this bit is the low digit of the next Y, namely
  `2n + (b XOR q)`.
* The **first** active credit group is held back by setting pending.
  Every later active group has a positive X retest because one unit
  remains in reserve. A dedicated last slot pays that unit when
  pending and retests zero. This determines the two different
  instruction paths without checking whether another active group
  lies ahead. The next level is enabled exactly when pending was set.
  Clear pending and the saved bit.
* If n was zero, all further bits are zero. The remaining levels are
  idle. The final slot issues the zero X scan and the Y judgment.

An idle group takes its full physical time and issues no instruction.
The [ordering proof](../../../Rule30/DoubleRelayBlocksOrder.lean) establishes
the correspondence with the ordinary natural counters. For each
active group a fixed finite table suffices to report its instructions.
[PathOf.reading](../../../Rule30/DoubleRelayBlocksOnline.lean) connects these
reports directly to the samples in the running row.

The clock schedule and the three flags belong to the observer.
It never writes to the row. This removes the lookahead used in
[Fixed](../fixed/README.md) at the cost of repeated copies of the
original input bits. The patch still grows exponentially in binary
width. The result covers this particular two-counter program.

## Physical feedback and intervention

At the fourth digit of the remainder, let J be the site holding b
and t its opening tick. The incoming low bit is at J+18. The sign
at tick t+24, site J+2, equals b XOR q. At t+26 the same J now
holds this result. [overwrite](../../../Rule30/DoubleRelayBlocksContact.lean)
proves the four readings.

[branch](../../../Rule30/DoubleRelayBlocksEdit.lean) flips only this sign
when n is positive. The two continuations have identical later
header plans. At the next level they start the same program with
X zero and Y values differing in their low bit. They end at opposite
destinations. `intervention` also covers a change during unused
padding, with the full pre-edit column history including the
straddling pair. Such a late change tests the detector after active
transfers have ended.

```sh
lake build Rule30.DoubleRelayBlocksOnline
python3 -m unittest discover -s tests -p test_double_relay_blocks.py -v
python3 -m research double_relay_blocks 13
python3 -m research double_relay_blocks 13 --edit 1
```

For Y = 13 the 90 digits give 24 samples and 57 instruction reports.
The three input sites and their successive writes are

| Site J | Opening tick | Original b | At J, 26 ticks later | With second sign reversed |
|---|---|---|---|---|
| 10875 | 312 | 0 | 1 | 1 |
| 10533 | 806 | 1 | 0 | 1 |
| 10362 | 1053 | 1 | 1 | 0 |

The unedited run first reports 00 at tick 21763. Flipping just
site 10535 at tick 830 changes the next Y from 2 to 3 and the
destination from halt to spin. All nine headers retain their bits.
