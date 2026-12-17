# Two writes and an active read on one Rule 30 orbit

Write A, write B, then sample. A starting word of at most seven
bits selects any of the sixteen Boolean functions of A and B.
The writes and the sample are ordinary Rule 30 cells at site 296,
spaced 2,634 ticks apart. All three results set a counter there,
and after each pass the same station is ready again.

For NAND, use starting word 17. The following commands check the
output and the actual row. Adding I after the sample lets a single
stationary pattern suppress the initial writes, including the ones.

    python3 -m research compass_write 10S --word 17
    python3 -m research compass_write 11S --word 17 --full
    python3 -m research compass_label 10
    python3 -m research compass_label 11

| A | B | Site 296 at 953 | At 3,587 | At 6,221 | Detector on the four-command row |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 1 | Only at 6,221 |
| 0 | 1 | 0 | 1 | 1 | Only at 6,221 |
| 1 | 0 | 1 | 0 | 1 | Only at 6,221 |
| 1 | 1 | 1 | 1 | 0 | Never |

## Four commands

Each pass begins at tick 2,634i. At sites −656 and −657 read the
complements of the replace flag m and the data bit d. The three sites
297 to 299 at tick 950 within the pass provide a, b and c. As in the
[scanner](../scanner/README.md), let h be the complement of a AND (b OR c).
The raw sites 295, 296 and 297 at tick 952 hold 1−d, m and 1−h.

| Command | m | d | At site 296 on tick 953 |
|---|---|---|---|
| S | 0 | 0 | h |
| I | 0 | 1 | 1−h |
| 0 | 1 | 0 | 0 |
| 1 | 1 | 1 | 1 |

Site 150 holds the complement of that answer at tick 1,791.
The next launch restores count one at base zero by tick 2,634.
Changing S to I with every other command held fixed changes exactly
one cell on the entire line at the corresponding tick 953. This is
a comparison between two unedited runs.

To choose an operation, number the entries by 2A+B and store them
in the four low bits of the table number, least significant first.

| Table number | Operation | Starting word |
|---:|---|---:|
| 0 | Zero | 38 |
| 1 | NOR | 15 |
| 2 | (NOT A) AND B | 28 |
| 3 | NOT A | 31 |
| 4 | A AND (NOT B) | 68 |
| 5 | NOT B | 39 |
| 6 | XOR | 3 |
| 7 | NAND | 17 |
| 8 | AND | 78 |
| 9 | XNOR | 4 |
| 10 | Copy B | 19 |
| 11 | A implies B | 8 |
| 12 | Copy A | 30 |
| 13 | B implies A | 0 |
| 14 | OR | 9 |
| 15 | One | 7 |

## Exact reporting

One detector at sites −1,681 through 296 reports every one. It
checks a common pattern before that bit, which prevents any extra
reports between passes. For a finite program it remains silent
afterward. The shorter compiler installs a second rightward signal
at a translated position at the end. Everything far enough to its
left remains 101-periodic. The detector cannot fit there.

An extended detector accepts a one only when the next k commands
match a fixed label, for any positive k. Its width is 2,634k+1,
ending at site 296. The NAND example uses the one-command label I
and the program ABSI, replacing A and B by the desired digits.
The detector thus tests sites −2,338 through 296 at every tick.
There is no clock input to either detector.

Why does it work? The left part of the row at tick 953 carries
the continuation. Equal prefixes of that continuation give equal
prefixes here. Conversely, choose the same right word in two
runs. Matching left prefixes here force matching command inputs
by evolving for 1,681 ticks and then in whole passes. Hence the
pattern tests precisely the requested label.

## The whole word

Let s be the nonnegative integer formed by all sites from 0 to the right,
with site 0 least significant. Initially the body occupies bits 0 to
201 and the starting word begins at 202. With the same constant C as
[CompassDigits](../../../Rule30/CompassDigits.lean), one pass computes

    E(x) = x XOR ((x >> 1) OR (x >> 2))
    y = E^953(C OR (s << 2634))
    h = bit 1977 of y
    answer = d XOR ((1−m) AND h)
    z = y XOR ((h XOR answer) << 1977) XOR (m << 1978)
    next = E^1681(z)

The formula for z compares to a reference scanner. The two changes
come from the initial command cells. The simulator never writes
them during the run.

The next word determines both the previous word and the command.
After k further passes, use the suffix starting at site 1,977+2,634k.
Reversing E there gives the old output, both instruction bits and
the entire word that entered that pass. The corresponding rightmost
difference between programs survives forever at speed one.

That inverse is a mathematical decoder. The physical gate uses
the evolving row directly. The proofs still leave open an active
way to select and reuse old writes at unbounded depths.

## Exteriors, replay and proofs

Every finite program uses the same initial 101-cell left background
in the same phase, with zeros on the right. The short compiler needs
at most 340+65,850n left cells for n commands. The fast replay takes
a crop of this exact row. The full option constructs the complete
patch and trims the part already equal to the periodic background.
The original exterior is restored outside the patch.

For every ultimately periodic command sequence the same station
runs indefinitely. The fixed left exterior can depend on that
sequence. The entire initial right word is independent of it.

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write`.

* [CompassField](../../../Rule30/CompassField.lean) and [CompassWrite](../../../Rule30/CompassWrite.lean)
  prove the actual gate and the reset. [CompassStore](../../../Rule30/CompassStore.lean)
  proves the integer update. [CompassProgram](../../../Rule30/CompassProgram.lean)
  chains arbitrary finite and infinite sequences.
* [CompassShort](../../../Rule30/CompassShort.lean) and [CompassSilence](../../../Rule30/CompassSilence.lean)
  prove the unpadded compiler and exact finite reporting.
  [CompassToggle](../../../Rule30/CompassToggle.lean) proves the single-cell
  change. [CompassTable](../../../Rule30/CompassTable.lean) proves all operations.
* [CompassReplay](../../../Rule30/CompassReplay.lean) recovers the data.
  [CompassLocation](../../../Rule30/CompassLocation.lean) proves physical persistence.
* [CompassIdentify](../../../Rule30/CompassIdentify.lean) and [CompassLabel](../../../Rule30/CompassLabel.lean)
  prove labelled reporting at all ticks. [CompassTagged](../../../Rule30/CompassTagged.lean)
  gives `path`, `seen` and `only` for every Boolean function.
* [CompassConstant](../../../Rule30/CompassConstant.lean) and [CompassSource](../../../Rule30/CompassSource.lean)
  prove fixed exteriors and a simulation with any label for an
  ultimately periodic program.
* [Python replay](compass_write.py), [label test](compass_label.py)
  and [JavaScript seed compiler](../../../docs/compass_write.mjs) prepare
  the same row. JavaScript uses `compassWriteSeed(value, program, full)`.
