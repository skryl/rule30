# Tidepool reads a stationary Rule 30 column

Pick a tick `T` congruent to 2, 4, 6 or 8 modulo 11. Before seeing any
data, prepare one western receiver for that tick. Append an arbitrary
literal input. At a stationary site two places left of that input,
the receiver preserves every bit of a Rule 30 computation through
`T`. A high at the selected tick causes the first vertical `00`
at site 2. A low leaves the 11-tick clock intact forever.

The entire western initialization, the contact time and the contact
site are identical across **all inputs**. This removes the private
appointment used in [Chorus](../../penta/chorus/README.md) for this particular
stationary source. The source differs from the general moving Penta
reader. The construction still selects one observation tick per row.

## What evolves

In source coordinates the western half is the Flare background at
phase 135. The eight cells from 0 through 7 read `01011000`. From
site 8 onward the initial bits are arbitrary. The output is site 6.

[An 11-site invariant](../../../Rule30/FlareTidepool.lean) covers all 144
allowed phase and prefix combinations and both possible eastern
continuations of each. Sites below 6 are input-independent forever.
The neighbor at 5 repeats `01111111101`. Thus the entire half-line
beginning at 6 follows Rule 30 with that periodic left neighbor.
Site 6 starts with two low cells at 6 and 7. It can depend on the
input in four phases. It is high at phase 10 and low at the six
remaining phases.

The [Pin receiver](../pin/README.md) requires the histories of two
east-moving rays strictly before `T`. For a contact at site 6 they
visit `6−T+t` and `7−T+t` at tick `t`. Both positions are below 6
except for the second ray at `t = T−1`. At that instant site 6
[is guaranteed low](../../../Rule30/FlareTidepoolPast.lean). Consequently
the complete preparation can use the blank input. The [installation
proof](../../../Rule30/FlareTidepoolInstall.lean) then replaces only the data
cells. The [readout proof](../../../Rule30/FlareTidepoolRead.lean) preserves
the whole stationary trace through contact and proves that flipping
just the contact cell reverses the detector response.

## A restricted Penta example with unbounded tapes

Take any five-appendant [Penta](../../../Rule30/PentaBinary.lean) table.
Use three independent switches `a,b,c`. The first 40 binary tape bits
are `a0000 b0000 c0000` followed by 25 zeros. One allowed suffix is
any sequence of 25-bit groups, each consisting of five copies of
either `00000` or `00010`. More generally the accepted suffix may
place highs at any phase-3 positions, provided its length and its
number of highs are both multiples of five.

| Physical quantity | Value |
|---|---|
| Literal tape starts | Site 1,603 |
| Switch sites | 1,603, 1,608 and 1,613 |
| Contact | Site 1,601 at tick 41 |
| Detector | Site 2 at tick 3,240 |

The [contact computes NOR](../../../Rule30/FlareTidepoolNor.lean). Every
high switch creates a five-bit `10000` record. Each high suffix
eraser contributes one zero. After the initial sweep, a positive
number of surviving records regenerates the same population
forever. If all switches are low the queue drains. The first bit
after consuming the literal tape is a generated high exactly on
the surviving branch, and so is the first bit of each later live
sweep. [PentaTideTape](../../../Rule30/PentaTideTape.lean) proves this
classification. [PentaTideReceiver](../../../Rule30/PentaTideReceiver.lean)
proves its equivalence to the physical site-2 report.

Only the three switches affect the answer. The receiver can report
before the source would have processed a long suffix. It computes a
function that agrees with the source on this restricted family. It
does not monitor each queue step or receive the general moving
queue's generated high. Rule four, the payload-dependent appendant,
is unused on these inputs.

## A late signal from a single changed initial bit

[FlareTidepoolLate](../../../Rule30/FlareTidepoolLate.lean) proves that two
rows with a 500-cell blank gap can differ for the first time at the
stationary sensor after **1,344 ticks**. The literal bit is 502 sites
east of the sensor. Other cells in its backward cone are fixed.
The farther continuation beyond the cone can be different in both
rows. The western receiver and all preceding readings agree.

| Data offset | Contact site | First differing tick | First vertical 00 for data 0 | For data 1 |
|---:|---:|---:|---:|---:|
| 500 | 43,305 | 1,344 | Never | 87,951 |
| 2,000 | 180,156 | 5,623 | 365,932 | Never |

The second example is a raw simulation through the first difference.
The general receiver theorem supplies the permanent low-branch
clock guarantee. These examples establish long delays, without a
proof of arbitrarily late influence or an unknown-time receiver.

## Reproduce

```sh
make orbit_fast
python -m research flare_tidepool --late
python -m unittest discover -s tests -p test_flare_tidepool.py
```

The runner checks all stationary source readings through the contact,
the literal tape, the physical receiver aperture and the first
vertical pair at site 2. It repeats each detector run with only the
contact bit flipped. The tests also compare each site-2 reading
through the scheduled report on two opposite switch settings.
