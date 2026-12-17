# A stationary alarm for a generated mark

Watch sites −2 through 0 for **101** on every ordinary tick, including
initialization. One fixed cyclic tag program has a family of inputs of
unbounded length on which the first marked one always comes from a
write. The pattern first appears at tick `6j+1` when that mark occurs at
source step j. Other nonempty inputs keep the tag system running and
the alarm silent forever. The initial patch depends on the length and
individual input bits. No launch list, read times or resets are supplied.

**The family is decidable.** It asks whether the data contains a one.
The proof relates a physical delay to the timing of these source writes.
It gives no decoder of the whole evolving tape. In particular, all-zero
data of every length gives the same periodic row. Detecting an arbitrary
later launch of a general [Bell](../overview/README.md) program remains open.

## Source and physical input

Use five appendants `10000`, `00001`, empty, empty, empty. Mark slot four
with numbering from zero. Encode each data bit b as the initial cyclic
tag group `1b000`. If there are n data bits the first 5n steps consume
only the initial tape. Each group appends `10000` and, for b equal to one,
also appends `00001`. All of this happens before any mark. If i is the
zero-based index of the first data one, the first generated `00001` follows
i+1 neutral groups. Its final bit is consumed at step `j = 5n+5i+9`.
If every bit is zero, after 5n steps the exact source configuration returns.
An empty input stays empty.

In increasing site order the physical background is `111000010011`,
the low bit first of `0xc87`. Align the first site of a period with
site zero. Leave n+1 periods unchanged, then use one more period for
each data bit. A zero leaves the period unchanged. A one changes only
its bit nine to one, giving `0xe87`. Both tails are the same background.
There are `12(2n+1)` sites in this finite layout.

| Data | First source mark | First 101 |
| --- | ---: | ---: |
| 0 | Never | Never |
| 1 | 14 | 85 |
| 000100 | 54 | 325 |
| 1,023 zeros followed by one | 10,244 | 61,465 |

The [source proof](../../../Rule30/CompassBellApertureGenerated.lean) verifies
the writes, first mark and infinite unmarked cycle.
[Generated.simulation and Generated.correct](../../../Rule30/CompassBellApertureTimed.lean)
use the repository's simulation relation with six ticks per source
step. The relation pairs the two executions up to the first mark.

## How the delay works

The left half-line is solved westward from a column at site −1 intended
to be high except at tick one in each T-tick pass. On the first tick of
a pass site zero computes the NOR of sites zero and one. On a miss the
whole left half is restored after T ticks. On a hit, site −1 first shows
two consecutive zeros starting one tick after the successful test.
The three stationary sites show 101 at that starting tick. Every earlier
101 would already have forced an earlier double zero.

For T=3 the wall is spatially periodic with period twelve. Prepending one
period to an arbitrary right tape moves its first report exactly 30 ticks
later and preserves permanent silence. Through any number of misses the
upper evolution commutes with that shift. Once the upper pair is 00,
the following short prefix calculation transports the report. Each row
fixes the low bits at a new pass. All eight three-bit extensions of each
prefix give the same stated low bits of the next row.

| Pass | Width | Value |
| ---: | ---: | ---: |
| 0 | 14 | 0xc87 |
| 1 | 13 | 0x1887 |
| 2 | 11 | 0x687 |
| 3 | 11 | 0x387 |
| 4 | 10 | 0x107 |
| 5 | 9 | 0x147 |
| 6 | 9 | 0x1e7 |
| 7 | 7 | 0x77 |
| 8 | 6 | 0xd |
| 9 | 5 | 0x12 |
| 10 | 4 | 0x4 |

A raised period `0xe87` reaches row three of the table in one pass,
so it takes eight passes to report. Its first 101 is at tick 25. Adding
n+1+i unchanged periods gives `30(n+1+i)+25 = 6j+1`, independently of
all higher data. A fully periodic tape equals its own one-period shift.
A finite first report on it would have to be 30 ticks later than itself.

[Wall](../../../Rule30/CompassBellApertureWall.lean) ·
[All ticks](../../../Rule30/CompassBellApertureRun.lean) ·
[Shifts](../../../Rule30/CompassBellApertureRelay.lean) ·
[Finite prefixes](../../../Rule30/CompassBellAperturePrefix.lean) ·
[Delay](../../../Rule30/CompassBellApertureDelay.lean) ·
[Encoding and detector](../../../Rule30/CompassBellApertureTrain.lean)

## What happens at a write

On the same five-rule board the shorter alarm **01 at sites −1 and
0** suffices, still checked every tick. At each command through the
first mark, site −1 is high. At the first marked command j, the last
three input pairs at sites 0 and 1 show why one low alone is premature.

| Tick | Sites 0 and 1 | Source |
| ---: | --- | --- |
| 6j−6 | 10 | Previous command |
| 6j−3 | 01 | Between commands |
| 6j | 00 | First mark |

The next update gives the first 01 at the alarm sites. These contacts
and the absence of any earlier report follow from
[Probe.contacts](../../../Rule30/CompassBellApertureContact.lean).
[Generated.launch](../../../Rule30/CompassBellApertureLaunch.lean) also covers
the infinite sequence of unmarked commands.

The sender is fixed at site P=12(n+1)+5 for each data length n.
For every index i up to and including the first data one, site P+3
carries that bit at tick 30i+6, the beginning of source command 5i+1.
Site P is low. At tick 30i+12, P holds the bit that selects whether
the source appends 00001. All later input bits are free.
[Probe.live](../../../Rule30/CompassBellApertureWrite.lean) and
[Probe.writes](../../../Rule30/CompassBellApertureTrial.lean) give the literal
readings and source update.

In a **separate diagnostic**, flip only P on the write row. Changing
a zero to one makes this group's report arrive at its normal positive
time. Changing a one to zero delays the first report by exactly three
ticks. This proves influence on timing. Clearing P alone does not
prevent a later report. The unedited runs use no intervention.

With 1,023 zeros and one final data bit, P is 12,305 and the write tick
is 30,702. The final one gives the first report at 61,465, or 61,468
in the separate diagnostic. The final zero gives an infinite unmarked
cycle with permanent silence, or a first report at 61,465 when flipped.

~~~sh
lake build Rule30.CompassBellApertureContact
python3 -m research compass_bell_aperture_trial --zeros 1023 --suffix ''
python3 -m unittest discover -s tests -p test_compass_bell_aperture_trial.py
~~~

## Separate tests of an installed Bell launch

The same aperture with T≥10 can only report on the initial comparison.
The [bound is sharp](../../../Rule30/CompassBellApertureLock.lean). With T=9
and the low bit first of 34 followed by zeros, the first double zero
starts at tick 10. With T=3, placing Bell rays 10 and 11 at sites zero
and one [reports even on an empty launch](../../../Rule30/CompassBellAperture.lean)
at tick 10.

Two other layouts classify the **single launch installed at tick zero**.

* With T=4 put `11001` before Bell rays 10 through 58. A marked one
  gives a first double zero starting at tick 53. The other four launch
  classes enter a [closed set](../../../Rule30/CompassBellApertureShield.lean)
  of 29 thirteen-site prefixes in at most five passes. They stay silent
  for every upper continuation. [Socket.launch](../../../Rule30/CompassBellApertureGate.lean)
* A [two-tick connection](../../../Rule30/CompassBellApertureFlare.lean) to
  [Flare](../../compass_queue/flare/README.md) needs only the two input bits.
  Let L=13(r+1) with r≥1. At sites L−17 through L put `0x300e6` low bit
  first, then Bell rays 10 and 11. Below L−17 use Flare's bit at index
  `i−L−53` at site i. The literal Bell NOR appears at L+1 on tick one.
  Tick two gives its complement at L and restores Flare's socket. A
  marked one gives the first 0011 at sites −2 through 1 at tick
  `2+26(r+1)`. Other inputs stay silent forever.

These two installations replace the lower Bell register, so they
cannot recover a later mark after a negative launch.

## Verification

~~~sh
lake build Rule30.CompassBellAperture
make orbit_fast
python3 -m research compass_bell_aperture --copies 256 --through 10000 --word 000100
python3 -m unittest discover -s tests -p test_compass_bell_aperture.py
~~~

The [independent replay](compass_bell_aperture.py) samples ordinary
Rule 30 light cones at every tick. A missing report over a finite
replay is only a numerical check. The infinite silence statements
above use the Lean invariants.
