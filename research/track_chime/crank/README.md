# A delayed turn on the eight-rule input

A moving marker can travel east for arbitrarily many identical passes
before an incoming signal reaches its direction cell. The encounter
decides whether **site 73 will ever see five consecutive zeros**.
The observer checks every tick, with no schedule or knowledge of the
input size. In the quiet branch the oscillator at 73 stays exactly
137-periodic forever.

The two branches also encode literal inputs of one fixed
[eight-rule Latch](../../double_relay_bobbin_track/latch/README.md) on the same
Rule 30 orbits. A five-zero alarm occurs exactly for inputs in this
family that eventually reach the terminal cycle. This is a prediction.
[Lean verifies](../../../Rule30/TrackChimeCrankTiming.lean) that even the last
zero of the first alarm precedes every scheduled command read.
Recognizing an unknown-time command from the general computation and
proving universality remain open.

## What changes in flight

[Spindle](../spindle/README.md) starts with a marker pointing in its
final direction. Here both rows have the same eastbound marker.
For every m ≥ 0 the [layout](../../../Rule30/TrackChimeCrankLayout.lean) uses

* h = 12 + 612m and S = 2ʰ
* k = 8 + 2603 ⌊S / 4194304⌋ eastbound steps
* a literal bit b at Q = 2172 + 14S
* a 32-cell eastbound marker at J = Q − 1 + 10k
* contact at T = 11k, site Q + T = J + k + 1.

The 137-periodic western background extends to the marker. For b = 1
the initial word at J is `0xaa9c7f2a`, low bit first. For b = 0 the
same word is present. The [turn command](../../quick_library/steer/README.md) changes
a finite set of sites in the interval from J − 461k through Q.
It computes the compensating digits at setup by pulling the desired
one-cell difference backwards. Both runs then evolve without edits.

At ticks 11i for i < k the [outbound proof](../../../Rule30/TrackChimeCrankTurn.lean)
shows identical rows from J + i − 8 eastward. The rightmost difference
is at Q + t on every tick t through T. At T the **entire rows differ
at only one site**, the direction cell. Flipping it there interchanges
the two futures, including the [alarm outcome](../../../Rule30/TrackChimeCrankAlarm.lean).

| Contact bit | Travel after contact | Observation at site 73 |
| --- | --- | --- |
| 0 | West 19 sites per 65 ticks | First five zeros complete at D + 47 |
| 1 | East one site per 11 ticks | No five-zero window, forever |

Here D = T + 65((J + k)/19 − 5) is when the westbound marker reaches
site 95. The first five-zero window starts at D + 43.

## What the computation sees

The [literal row](../../../Rule30/TrackChimeCrankData.lean) from 2167 begins
with `10001`, then the 17S-digit input at 2172, the table header,
a final one and the fixed blank eastern background. Digits beyond
the 32-cell marker are zero up to the table. Both the pin and all
compensations are inside the input.

The first h sweeps [select every S-th digit](../../../Rule30/TrackChimeCrankPick.lean),
starting with digit zero. After 680(S − 1) raw commands the input is
exactly `11001010010101b00`. Every compensation other than the pin
drops out. With payload `01001`, the [remaining computation](../../../Rule30/TrackChimeCrankLive.lean)
reaches a singleton after six more sweeps for b = 0. For b = 1 it
never reaches a singleton and stays at `0001001000` in phase one
from the seventh additional sweep onwards.

A reusable [mount](../../../Rule30/TrackChimeCrankClock.lean) supports the
[external moving reader](../../../Rule30/TrackChimeCrankRead.lean) for any
finite middle between this western background and a literal Uniform
row. On these installations three high command heads ten commands
apart exist exactly when site 73 sees five zeros. The precomputed
steering signal explains the agreement without carrying these later
highs back to the station.

## Reproduce

```sh
lake build Rule30.TrackChimeCrankTiming
make orbit_fast
python -m research track_chime_crank --full
python -m unittest discover -s tests -p test_track_chime_crank.py
```

At m = 0 the raw replay checks the two 69,632-digit inputs, eight
outbound passes, and the whole possible difference interval at
tick 88. Only site 59,604 differs there. It then checks site 73
through tick 203,715 with and without a one-cell intervention on
each branch. Lean covers all m and unbounded time.
