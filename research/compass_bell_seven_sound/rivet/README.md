# A period-13 receiver that can accept consecutive high inputs

Read **0010 at sites −3 through 0 on every tick**. This is enough
to detect the first disagreement in any finite list of bit pairs.
Both 00 and 11 restore the receiver for another comparison. A
mismatch in either direction produces the same lost high at the
same delay. An infinite tail of 00 follows the finite list.

For the six-phase [Rise cyclic tag table](../../compass_bell/crest_rise/README.md),
a pair tests one actual pass, including all generated passes.
Every signed walk is allowed. The pair consists of the current
binary digits of the two initial populations, least significant
first. Before a mark the signed weight of pass j is

    5ʲ (floor(m/2ʲ) − floor(n/2ʲ)).

The generated delimiter is marked exactly when this is odd. The
physical installer counts the two populations independently. It
never determines the first differing digit or evaluates this formula.

| Signed walk | Comparisons through first mark | First marked command | First 0010 |
| --- | --- | ---: | ---: |
| 1111111000 | 11, 11, 10 | 293 | 77 |
| 1110000000 | 11, 11, 01 | 293 | 77 |
| 1111111111111110000000 | 11, 11, 11, 10 | 1,655 | 103 |
| 111000 | 11, 11, then 00 forever | Never | Never |

There is no bound on the number of consecutive 11 contacts. For
d of them choose populations 2ᵈ⁺¹−1 and 2ᵈ−1, in either order.
The first loss comes on tick 26d+25. Using 2ᵈ−1 twice gives the
same d contacts and permanent silence. The [contact theorem](../../../Rule30/CompassBellApertureSevenSoundPortRivetHigh.lean)
also gives a one-site change at any of these earlier contacts that
forces a break.

## A local clock and an actual comparison

At t = 26j+24, sites **−1, 0, 1** carry **¬B, 0, A** for the
current pair (A,B). One ordinary Rule 30 step gives equality at
site 0. This is the complement of the mark bit of the live pass.
A low here yields 0010. The comparison works even on every pass
after the finite list has ended.

The receiver has a separate seven-cell pulse. Its three words
on sites −7 through −1, in increasing site order, are

    0110001   1101001   1111000

Their union occurs exactly at times 12, 25, 38 and so on through
the first missing high, or forever. A pulse accompanied by a high
at 0 is the oscillator output. The other times can have either
value at site 0. The stationary alarm needs only its four sites.
Neither the alarm nor the pulse requires the pass number.

On a diagnostic copy, flip only **site 5 at tick 26j+14**. The
entire half-line through site 0 continues to agree with the ordinary
orbit through tick 26j+24. At that tick the eastern operand has
changed. At 26j+25 the alarm answer is reversed. The diagnostic
proves sensitivity of this comparison through its verdict.
It claims no recovery of later comparisons on a changed orbit.

## How to prepare the row

The western installer uses two streams of bits in disjoint time
slots. A chooses the following desired values of site 0, with
the earliest on the left.

| A | Desired column |
| ---: | --- |
| 0 | 01101011110010110101111001 |
| 1 | 01111111111111010110011001 |

The expected right-hand input is zero except at offset 24, where
it is B. Given columns c and r, the next column one site to the
west is computed as c(t+1) XOR (c(t) OR r(t)). Repeat with the
new column and c. These equations determine an **initial row**
through site 0. Rule 30 then runs without any supplied inputs.

The [return check](../../../Rule30/CompassBellApertureSevenSoundPortRivetTable.lean)
allows any of forty seam words on sites 1 through 11 and a free
bit entering from above on each tick. Before tick 24 the actual
right input meets the western expectation whenever site 0 needs it.
At tick 24 the actual value is A. A match restores the complete
admission condition by tick 26. A high input leaves the ordinary
period-13 medium during this operation. The [clock proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetClock.lean)
includes all boundaries between different operations.

With k pairs, 533(2k+1) western cells suffice, even on an early
mismatch. The left exterior is the ordinary period-533 Canal
medium. The right exterior is blank. The explicit installation
uses seam 36, lowest site first, followed by an untouched copy
of the original source tape at initialization. For a walk of length
N, k = 1 + floor(log₂(max(1,N))). The whole patch has
544 + 1066k + 3N + 6 cells.

The detector recognizes a nonregular language on these source
tapes. By [Drain](../../general/drain/README.md) it also decides empty-tape halting
on the corresponding compiled inputs. The physical timing refers
to the Rise mark. The new comparison takes 26 ticks per pass,
with checks on every intervening tick and no variable-time
pin selection. [Clash](../clash/README.md) uses
opposing independent spatial fronts. Here both coordinate streams
enter the same inverse preparation. The original tape on the east
is an archive. The receiver would work with arbitrary cells there.
The circuit has one prepared pair per initial digit and gives no
general way to launch new instructions from an arbitrary evolving
tag tape. This leaves universality open.

## Verification

The [replay](compass_bell_aperture_seven_sound_rivet.py) runs the
raw orbit and separately checks the cyclic tag program, one pop at
a time. The Lean statements in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet`
cover all ticks and unbounded input sizes. See
[iteration](../../../Rule30/CompassBellApertureSevenSoundPortRivetRun.lean),
[finite encoding](../../../Rule30/CompassBellApertureSevenSoundPortRivetCode.lean),
[diagnostic](../../../Rule30/CompassBellApertureSevenSoundPortRivetEdit.lean)
and [source alignment](../../../Rule30/CompassBellApertureSevenSoundPortRivetRise.lean).

```sh
python -m research compass_bell_aperture_seven_sound_rivet 1111111000
python -m research compass_bell_aperture_seven_sound_rivet 1111111000 --flip 40
python -m research compass_bell_aperture_seven_sound_rivet 111000
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_rivet.py
lake build Rule30.CompassBellApertureSevenSoundPortRivetHigh
```
