# A generated Track marker controls repeated Flare crossings

The [fixed eight-appendant compiler](../gate/README.md) runs on one
finite patch per two-counter input. A stationary column in a
[Flare relay](../../queue_veto/fuseline/README.md) can read the generated halt
marker **without knowing the column's clock phase or the stopping
date** once armed. The permitted arming interval length grows with
the command index.

This is a stationary column **per trial**. The trial selector,
arming interval and column coordinates still use the physical
command clock and tap geometry. A single column armed from boot
on arbitrary compiled computations remains open.

## The installation

[Current](../../../Rule30/CouplerCurrent.lean) places a low at −1 against the
period-143 background and the raw cyclic table to the east.
[Code](../../../Rule30/CouplerCurrentCode.lean) advances to the input launch
age. In moving coordinates the western clock advances 40 cells per
tick. Translating by 40 times the boot duration plus 20 makes its
phase independent of the input. The other exterior is blank.
Neither a launch choice nor a computed halt bit enters the patch.
The [simulation](../../../Rule30/CouplerCurrentResult.lean) checks the loaded
header, the queue states and the duration of every command.

## A crossing

At genuine command j, count three times 2^(3j) strobes after its
launch. Repeat at intervals of eight times 2^(3j) strobes. Write d
for the distance from the low pin to the tap of rank 3j+1. The head
chooses what happens at these opportunities.

* A low supplies a full restoration through d+80 at least once
  in each block of 2^79 opportunities. Every later genuine launch
  at command j+28 or beyond is such a restoration.
* A high forces a first mismatch at d on every opportunity.
  All sites east of this mismatch match the reference.

These claims follow from [age divisibility](../../../Rule30/CouplerCurrentRank.lean)
and [the physical head](../../../Rule30/CouplerCurrentSend.lean). The bound
j ≥ 67 suffices for d ≥ 200. Every selected fixed-compiler marker
lies beyond that bound.

The restored pin launches a 010 packet going west by thirteen
sites every 26 ticks. Choose k so that r = 39k − d is between
3 and 80 and is not 2 modulo 11. Starting with floor((d+41)/39)
and adding one hop if necessary always works. At column pin − 13k
the first 010 completes at tick 26k after a full restoration.
With a high head the mismatch runs east at unit speed and gets
there at tick 26k − r. It forces a change at a different phase.
[Reach](../../../Rule30/CouplerCurrentReach.lean) handles all possible bits
west of the specified crossing cones.

## A first change is enough

Arm any time from zero through floor(d/4) ticks after the
opportunity. [Ear](../../../Rule30/CouplerCurrentEar.lean) waits for the
first bit that differs from eleven ticks earlier in this same
column. Let t be that change. Accept exactly if ticks t−6 and t−1
are low and ticks t through t+2 read 010. If this first change
fails, reject the trial permanently.

On a full restoration the change is at tick 26k−2. On a high
head the two required preceding lows cannot both occur at the
first change. No later behavior can turn that rejection into an
acceptance. A [diagnostic flip](../../../Rule30/CouplerCurrentVeto.lean) of
the tap at the first opportunity of a low head also rejects every
trial of that head. Ordinary computations use no edits.

The [end-to-end equivalence](../../../Rule30/CouplerCurrentResult.lean)
uses Gate's genuine marker positions. On a halting computation
some selected marker supplies arbitrarily late acceptances. On
a nonhalting computation every selected marker rejects every
trial. Other commands and off-schedule observations are outside
the specification. Unlike a relay supplied with an infinite
western plate, each restored corridor here has a finite extent.
The proofs guarantee delivery through the selected crossing.

## Checks

```sh
lake build Rule30.CouplerCurrentResult
python3 -m unittest discover -s tests -p test_coupler_current.py
```

The [native replay](coupler_current.py) tests finite crossing cones
with different flanks. The fixed compiler and the unbounded
recurrence statements are verified in Lean.
