# A signed register with a single stationary stop word

The [four-bit circuit](../four/README.md) and the [ten-tick NAND
engine](../../../Rule30/QuickDecadeLogic.lean) fit together on one Rule 30
orbit. This gives an effective encoding of every pair (X, Y) with
X in 0 through 3 and **Y any signed integer**. Every 512 ticks
the whole row is exactly the next pair's encoding. A detector left
on at sites 0 through 8 sees **111001010** precisely at the stop
state (3, 0), once if that state is reached and never otherwise.

The coordinate of the moving controller records the pair's
position on a single two-sided trajectory. The first report time
is computable directly from the input, so this construction cannot
account for a universal halting problem. The stationary NAND
operations are real, but there is no proof of arbitrary operands
or a general branch from the detector back into that controller.

## Computation

| Current state | Next X, modulo 4 | Next Y |
| --- | --- | --- |
| X = 0 | 1 | Y + 1 |
| X = 2 | 3 | Toggle parity, adding one to even Y and subtracting one from odd Y |
| X odd and Y even | X + 1 | Y |
| X odd and Y odd | X − 1 | Y |

The integer rank is

    z = 8 floor(Y/2) + p(X, Y mod 2) − 4

| X | p for even Y | p for odd Y |
| ---: | ---: | ---: |
| 0 | 5 | 7 |
| 1 | 0 | 6 |
| 2 | 1 | 3 |
| 3 | 4 | 2 |

Each step increases z by one. After every eight steps, X has
returned and Y has increased by two. Rank zero occurs only at
(3, 0). At rank z the program begins six sites to the right of
site 512z. The controller's raw bits D, B, A, C occupy offsets
5, 4, 1, 0 from site 512z. Read X as D + 2A and Y modulo four as
B + 2(1 − C).

The detector is fixed in physical space. For **every** tick t
from an installed rank z, the nine-site word equals 111001010
if and only if

    512z + t = 0.

For example (3, −4) starts at rank −16. It first reaches Y = 0
at (1, 0), tick 6,144. It then passes through (2, 0), (3, 1)
and (2, 1) before reaching (3, 0) at tick 8,192. That last tick
is the only report. Starting at (0, 0) gives rank 1 and never
reports. Ordinary Rule 30 continues after a report.

## How to prepare a signed input

Place the 54-bit word `1041231c433aa7` in hexadecimal, low bit
first, at sites 0 through 53. It is program `4111` with DBAC =
1011. The right exterior is blank. For the left exterior begin with
(c, d) = (511, 341). At sites −1, −2, … take the low bit of c and
advance the pair by

    (c, d) ← (rotateRight10(c, 1) XOR (c OR d), c).

This returns to the same pair after 155 sites. The resulting row
is rank zero. All ranks use the same two periods, each indexed
outward from its patch.

* For z ≥ 0 take this row after 512z ordinary ticks. The patch runs
  from −124z through 512z + 53.
* For z = −n < 0 invert 512n ticks in the frame moving right one
  site per tick. Start at ray 53 and sweep left. The previous bit
  is the current bit XOR the OR of the two previous bits already
  reconstructed to its right. Those right bits start at zero.
  Translate back to physical coordinates. The patch runs from
  −7936n through 53 − 512n.

These inverse steps are an input encoder. Execution always runs
forward under Rule 30 alone. The two-tick synchronization law of
the period-155 background proves the finite left boundary. Two
inverse ticks in the moving frame move the boundary of the
certified tail at most 29 sites left. The reference implementation
uses the repository's inverse scan with the constant blank boundary.

## Ruling out false reports

Before the base row the rightmost one advances at speed one. The
marker starts with a one, so only the final 53 ticks before rank zero
need a separate check. The proof sweeps the complete preceding
controller word for those times.

From rank zero onward the ten-tick engine performs a stationary NAND
each cycle after the first. For s = 10, 20, 30, … the NAND of sites
2 and 3 at tick s + 1 appears at site 1 at tick s + 7 and as a
complementary pair at sites 0 and 1 one tick later. The first two
sites return to 11 every ten ticks. A bit-parallel Lean kernel check
starts with those two high bits and all 131,072 assignments to the
next 17 cells. None produces the marker in ticks 1 through 10.
Nineteen cells cover the complete dependency range. This excludes all
later reports without any bound on the length of the growing word.

## Reproduction

```sh
make orbit_fast preload_fast
python3 -m research compass_four_signed 3 -4 --rounds 18
python3 -m research compass_four_signed 0 0
python3 -m unittest discover -s tests -p test_compass_four_signed.py
lake build Rule30.CompassFourSignedEncoding
```

The Python replay samples the marker every tick on one ordinary orbit.
The tests compare the earlier and later patches, check the moving
controller, replay the stationary NAND and compare inverse backends.

Lean names are relative to `Rule30.Rotor.Front.Pair.Compass.Four.Signed`.

| Source | Result |
| --- | --- |
| [CompassFourTerminal](../../../Rule30/CompassFourTerminal.lean) | `ready`, `nand`, `controller` and `stable` certify both engines on the base row. |
| [CompassFourMarkerCheck](../../../Rule30/CompassFourMarkerCheck.lean), [CompassFourMarker](../../../Rule30/CompassFourMarker.lean) | `Marker.checked`, `Marker.absent` and `alarm.future` give continuous forward exclusion. |
| [CompassFourInverse](../../../Rule30/CompassFourInverse.lean), [CompassFourPages](../../../Rule30/CompassFourPages.lean) | `West.earlier`, `page.west`, `page.ready` and `world.after` prove the two-sided orbit and fixed tails. |
| [CompassFourCrossing](../../../Rule30/CompassFourCrossing.lean) | `alarm.exact` and `crossing` cover every tick and every integer starting rank. |
| [CompassFourSigned](../../../Rule30/CompassFourSigned.lean) | `arithmetic`, `forever`, `read_at`, `exact_halt` and `outcome` prove the source transition, whole-row invariant, raw values and exact halting equivalence. |
| [CompassFourSignedEncoding](../../../Rule30/CompassFourSignedEncoding.lean) | `prepare`, `simulates` and `halts` supply a fixed-period encoding with sign and binary magnitude bits. |
