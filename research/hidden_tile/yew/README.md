# An archive of generated heads and a delayed physical XOR

A generated Queue result now decides **when** the next receiver
wakes. Waiting also stores a copy farther west. All earlier results
can be recovered from one later row, even when an arbitrary number
of later writers ignore their incoming selectors.

* [decode](../../../Rule30/HiddenTileYewCode.lean) reads every result of an
  arbitrary finite list, using one adaptive site per bit.
* [write](../../../Rule30/HiddenTileYewVeto.lean) edits one occupied writer
  or its generated child in a separate diagnostic run. The selected
  bit of that suffix changes in the archive. Later data cards,
  including all their generated outcomes, remain valid.
* [gate](../../../Rule30/HiddenTileYewCode.lean) uses one actual cell to XOR an
  older stored result with a new generated result, with a known
  polarity. Between them there may be any number of **occupied**
  data jobs. [vetoOld and vetoLast](../../../Rule30/HiddenTileYewSignal.lean)
  show independent sensitivity to both contacts.

Import `Rule30.HiddenTileYewVeto`. Names below belong to
`Rule30.HiddenTile.Yew`. The examples and all theorems refer to
ordinary Rule 30 dynamics. The diagnostic experiments change one
bit in a copy and resume those same dynamics.

## A small example with a variable arrival time

```sh
make hidden_tile_pin preload_fast orbit_fast
python3 -m research hidden_tile_yew
python3 -m research hidden_tile_yew --selector 1
python3 -m research hidden_tile_yew --selector 1 --veto child
python3 -m unittest discover -s tests -p test_hidden_tile_yew.py
```

All three experiments use a 75,889-cell patch between blank tails.
The two ordinary inputs differ only at site 0. Both cards contain
the entries 01. At the first receiver departure, the bit falls
from its expected value of one. The next site selects the next
entry. The fourteen immediately preceding sites, including that
falling bit, are the complete next [lookup card](../../compass_bell/crest_pivot_port/README.md).
Seven ticks later its selected entry appears seven sites west of
its selector.

| Initial selector | Intervention | First tick | Falling site | Next selector | Selected value |
| ---: | --- | ---: | ---: | ---: | ---: |
| 0 | none | 73170 | −2704 | 1 | 1 |
| 1 | none | 60242 | −15632 | 0 | 0 |
| 1 | flip writer at 8642, −7958 | 73170 | −2704 | 1 | 1 |
| 1 | flip child at 8740, −7865 | 73170 | −2704 | 1 | 1 |

The replay checks the whole 4,340-cell raw-launch region,
the generated aperture or empty branch, the [Elm](../elm/README.md)
release, every sample of both approach rays, the next literal
card and the selected value. The example ends at the lookup.
The archive below uses much longer spacings to restore an entire
new Queue installation. [Short.outcome and Short.veto](../../../Rule30/HiddenTileYewDemo.lean)
allow any two binary cards and every index n with 128 dividing n+3.
The table uses n = 125.

## A receiver with no scheduled wake tick

Place a card selector at site 0 of the current job. As in Elm,
its raw writer is at −7958 on tick 8642. A one appends a one
and reads that generated symbol at −7865 on tick 8740. A zero
empties its singleton tape. Each job uses program (1, ε), marked
at phase 1.

At tick 12965 the outlet is at −8695. Measure time u from this
tick and distances from this site. A ray j means physical site j+u.
For n nonnegative choose **r = −1339 − 423n**. From the outlet
tick on, compare the pair on rays r and r+1 to the untouched Elm
stock. At ray j it is bit (95+j+11(63+u)) mod 101 of
863665196630573900275863889223, counting from the low end.

| Outlet b | Delay to first departure | New values on rays r, r+1, r+2 |
| ---: | ---: | --- |
| 1 | 1152 + 369n | 001 |
| 0 | 1455 + 470n | 011 |

The first change on r is the falling bit on both paths.
This comparison requires a finite phase clock. The selector at
r+1 receives the complement of the outlet. [channel and first](../../../Rule30/HiddenTileYewChannel.lean)
prove the exact arrival and all earlier pair values. The spacing
n is chosen before launch. The choice of path comes from the
actual raw result.

## How the same wait also writes memory

The installer prepares the required lower data for the early date.
In the late branch the two upper rays simply continue on stock
for another Δ = 101(n+3) ticks. In right-moving coordinates Rule
30 updates each cell by XOR with the OR of the next two higher
cells. Every extra western cell at most doubles a return period.
Thus w lower cells return exactly when the installer chooses
2 to the power w dividing n+3. For the short example a separate
[packed calculation](../../../Rule30/HiddenTileYewShort.lean) reduces the
sufficient factor from 8192 to 128.

In the larger construction take n = 3·2ʷ−3, where w is the span of
all remaining jobs. Reserve 2(w+Δ)+4 cells for the packet.
The full initial width excluding the blank tails obeys

```text
size(0)   = 21692
size(k+1) = 22999 + 423n + 2(w+Δ) + 4,    w = size(k).
```

The unchanged portion is exactly what the next jobs require.
Something below it **must change**. For the proof, extend the upper
rays by stock and compare the dormant plate with its Δ-tick image.
After finitely many ticks that plate has a blank western tail.
Its upper stock still has ones. Its leftmost one then advances
two rays per tick, excluding an exact global return.
[Settle](../../../Rule30/HiddenTileYewSettle.lean) and
[Free](../../../Rule30/HiddenTileYewFree.lean) place a changed cell inside
the finite reservation.

Choose the highest changed ray, found by a finite scan. The two
arrival choices thus store different bits there. After each
further job the relative address of the highest difference shifts
by 22998+423n, independent of which path that job took.
[Transfer](../../../Rule30/HiddenTileYewTransfer.lean) proves this even
with a change to an ignored selector. The decoder starts from
the last data bit. Each decoded suffix determines the next
address and polarity. Its argument is the final snapshot in
receiver coordinates, the final lookup card and the data length.

## What the physical read can do

Choose any earlier bit b followed by a string of ones. Each
intervening job writes and reads its own one, ignoring the
previous selector. An additional job uses the final card q.
At its outlet there is a blank interval down to the stored
bit, which is the complement of b. Its length can grow without
bound. The emitted front has a [known eight-bit leading pattern](../../../Rule30/HiddenTileYewWave.lean)
after six ticks. [Fuse](../../../Rule30/HiddenTileYewFuse.lean) uses it
to read, in a single cell, the XOR of the stored bit, the last
generated result and a fixed address polarity. The theorem
`gate` gives the absolute time and site. On a diagnostic veto
of the older contact, the clock and origin of the later jobs
move. The new jobs still run. The diagnostic compares corresponding
read cells using those new coordinates.

The list construction makes a tower of spacings. Already the
first data job before a complete terminal job is impractical
for direct simulation. The full proofs use symbolic widths.
Only the two-card demonstration above was replayed numerically.

Each card still starts a fresh raw singleton. The ordinary data
cards contain the same bit in both entries. The archive records
their physical generated results, including dependence on
later single-site edits. The general decoder is external and
uses moving coordinates. The single-cell XOR currently requires
the occupied suffix. Neither construction implements arbitrary
cyclic tag appending and consumption from the archive, or a
stationary halting detector for that process.
