# Pilot reads the actual empty delimiter

For any ordinary binary cyclic tag table, input word and finite
generation budget, prepare one Rule 30 row. The receiver at **site 0**
compares each new bit to the bit thirteen ticks earlier. It misses
a high exactly when the tag queue has emptied by the end of the
chosen generations. If the queue is still live there, the receiver
keeps its original rhythm **forever**. No qualifying [return
packet](../../watch_head_canal/study_return/README.md) can reach it from any site
41m at any time.

One generation means consuming the entire current tape and leaving
all newly appended symbols for the next generation. The number of
commands covered is unbounded. The installer still computes one
inspection date. A later halt can require a different installation.

## One append and two different outcomes

Let the sole rule be `0`. Start with tape `1`. The first command
writes a zero. Consuming that zero leaves an empty tape. The rows
for the two budgets are prepared separately.

| Budget | Commands | Tape | Inspection tick | Moving tap site | Tap value | First missed high at 0 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 1 | 0 | 198 | 8,354 | 0 | Never |
| 2 | 2 | Empty | 342 | 14,258 | 1 | 45,161 |
| 3 and up | 2 | Empty | 342 | 14,258 | 1 | 45,161 |

On the second row the actual high bit causes a packet 31 sites
to its west after 55 ticks. The packet crosses 347 consecutive
41-site intervals. Site 0 sees its first 01 with site 1 on tick
45,160. The next high fails. Lowering just the tap in a diagnostic
copy at tick 342 restores the original oscillator forever.

Changing the single rule to `1` makes a new one on every command.
At budget one the raw inspection is at tick 98 and site 4,254.
The tip is low even though the head is high. There is no
stationary loss for any budget.

## What the raw cell means

Write j = 3k at command k. A legal Queue launch has rank
`2^j × (1 + body)`. Empty, zero-headed and one-headed tapes have
coefficients 1, 5 and 7 modulo 8. The raw header is the
concatenation of the table entries. Use the standard
[Train](../../../Rule30/WatchHeadCanalTrain.lean) for this header.
Let f(r) be the physical value on its ray j+2 at rank `r × 2^j`.
Then f(0) = 0, f(4) = 1 and f(r+4) complements f(r).

Set the rate multiplier a to 1 if f(2) is low and 3 if f(2) is
high. This calibration takes only the table and address. The input
enters at its ordinary rank with the phase offset `(4−a) × 2^j`
and rate multiplier a. Thus the three cases sample

| Legal tape | Coefficient sampled modulo 8 | Physical tip |
| --- | --- | --- |
| Empty | 4 | 1 |
| 0 followed by any suffix | 0 | 0 |
| 1 followed by any suffix | 2 if a = 1, 6 if a = 3 | 0 |

In the empty case the next two higher cells are clear. No such
condition is needed on live tapes. [Clock](../../../Rule30/CompassBellApertureSevenSoundPortPilotClock.lean)
proves that the ray is the actual tap j+2 of the new raw clock.
All earlier command reads use that same clock and physical row.
At the selected boundary the legal tape is the only full parse.
The absence of any raw successor command is equivalent to a
missing high.

## An asymmetric switch

At the selected tick T put b = 41(T+5+13n), with n any
nonnegative integer. The installation preserves the whole moving
half-line beginning at the tip that reaches b+31. It fits the
strictly lower part using the two earlier boundary samples per
tick of [Fit](../../../Rule30/WatchHeadCanalFit.lean). It never requests
the final value of the tip. The left exterior is the period-533
Canal field through site 0 and the right exterior is blank.

At T the Canal medium runs through b in phase 8. The next thirty
sites, lowest first, pack to 0x18897c8. The
[switch proof](../../../Rule30/CompassBellApertureSevenSoundPortPilotGate.lean)
allows an arbitrary fresh eastern bit at each step.

* Low at b+31 forces the closed silent set by T+44. Every higher
  cell is free. This covers both possible nonempty heads.
* High at b+31 with two following zeros forces 0xadb at T+55
  and the first 01 at 0 on tick T+55+129(T+5+13n).
  The next tick is the first failure of period 13.

The phase-8 preparation forces all earlier samples at the receiver.
On a rejection, even a counterfeit satisfying the finite
`Return.Ready` interval anywhere along this corridor at any age
would imply a break. [Contact](../../../Rule30/CompassBellApertureSevenSoundPortPilotContact.lean)
rules this out. The exclusion concerns packets with a complete
route to site 0. It leaves open local copies without that route.

On an acceptance the timing is stronger. Through the first 01
at site 0, the complete return intervals are **exactly** the
following, with N = T+5+13n.

* For each k from 0 through N, the interval runs to site
  41(N−k) at tick T+55+129k.
* No complete interval exists before the delimiter or in the
  55 ticks between the delimiter and its outgoing packet.

[Route](../../../Rule30/CompassBellApertureSevenSoundPortPilotRoute.lean)
first fixes the predicted arrival time of any such interval.
An earlier launch with the same arrival would have to regenerate
41 sites east of b on tick T−74. Its crossing would put 24 on
the first five sites to the east of b at T. The prepared plate
has 8 there. Thus the order follows from a physical mismatch
even when the dates agree.

## The installation budget

[Fold](../../../Rule30/CompassBellApertureSevenSoundPortPilotFold.lean)
composes passes over the original word. Each expansion passes
individual rule bits to the next layer. Counting the consumed
symbols and summing the per-command Queue costs gives k and T.
The procedure traverses earlier generations. It does not materialize
the last tape or test for a halt. This calculation and the finite
inverse preparation can both be very expensive.

[Plan](../../../Rule30/CompassBellApertureSevenSoundPortPilotPlan.lean)
proves that every command before k is live. If exhaustion has
already occurred, increasing the budget leaves the plan and
the **entire initial row** unchanged. The
[main theorem](../../../Rule30/CompassBellApertureSevenSoundPortPilot.lean)
also covers marked programs via [Drain](../../general/drain/README.md). A mark exists
exactly when some budget yields a failed oscillator. On nonmarking
inputs every budget gives perpetual quiet. This quantifier over
many installations remains external. The result does not search
for an unknown halt on one unrestricted orbit.

## Verification

Import `Rule30.CompassBellApertureSevenSoundPortPilot`. The namespace
is `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot`.
See `visit`, `tap`, `rawDecision`, `exactRoute`, `yes`, `no`, `controlled`,
`success`, `forever` and `marked`.

```sh
lake build Rule30.CompassBellApertureSevenSoundPortPilot
make orbit_fast
python -m research compass_bell_aperture_seven_sound_pilot 1 --depth 1
python -m research compass_bell_aperture_seven_sound_pilot 1 --depth 2
python -m research compass_bell_aperture_seven_sound_pilot 1 --depth 2 --veto
python -m research compass_bell_aperture_seven_sound_pilot 1 --rules 1 --depth 1
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_pilot.py
```

Use `--plan` for larger examples to skip the physical installation.
The replay checks all station ticks through thirteen ticks after
the possible loss. The proof gives the infinite negative result.
