# A stationary comparator on the fixed Track orbit

[Result](../../../Rule30/CopperGuardChimeResult.lean) ·
[Moving parse](../../../Rule30/CopperGuardChimePath.lean) ·
[Station](../../../Rule30/CopperGuardChimePosition.lean) ·
[Fixed interpreter](../../double_relay/bobbin_universal/README.md)

A fixed pair of Rule 30 sites compares two unbounded natural numbers.
The same ordinary orbit runs the fixed eight-appendant Track compilation
of a four-label two-counter comparison program. For **every** X and Y,
with the detector started at **any** tick,

* if X ≤ Y, sites 0 and 1 keep their eleven-tick rhythms forever.
  The simulated tape eventually exceeds every finite bound.
* if X > Y, that pair breaks rhythm again after every restart, including
  one at the genuine empty launch. The two-counter program halts after
  exactly 2Y + 2 instructions.

There is no supplied clock phase or future command index. The receiver
can compare the current pair to the pair eleven ticks earlier. Equivalently
a [fixed predicate](../../../Rule30/CopperGuardChimeWindow.lean) of the 24 cells
from −11 to 12 detects the discrepancy on its earlier row.

**Scope.** The physical comparison uses the relative displacement of
the initial load and a reference computed from Y. The signal may precede
the empty launch. The result gives an exact yes/no test on this family,
with all-time silence on nonhalting runs. It does not show the empty
launch causing the alarm, give a no-early-report simulation, or cover
arbitrary programs.

## The two comparisons

The [source](../../../Rule30/CopperGuardChimeCompare.lean) starts at label 0.
Label 0 decrements X and advances to label 1 or enters an infinite
increment loop at 2 when X is zero. Label 1 decrements Y and returns
to 0 or enters halt label 3 when Y is zero. The input word
`1^X 0^Y` sets the counters by counting the two letters.

Let A be the initial binary Queue age of the compiled program on (X,Y).
Let R be the same quantity on (Y,Y). The interpreter's numerical
input grows by a factor of eleven for each increment of X. The
[exact length formula](../../../Rule30/DoubleRelayBobbinUniversalBinaryExact.lean)
and bijective Queue digits then make A
[strictly increasing](../../../Rule30/CopperGuardChimeOrder.lean) in X at fixed Y.
Consequently A > R exactly when X > Y.

On the master seed, place the period-143 Flare wall west of site 6,
`00001101` at 6 through 13, and the raw fixed Track header bracketed
by ones from 14 onwards. The right exterior is blank. Let S be the
header return period multiplied by 2³⁰. The [encoder](../../../Rule30/CopperGuardChimeCode.lean)
takes the master frame at age S·A moving east at speed one and places
its origin at S·R. It makes no order test and never computes a halt
date. It uses fixed exterior periods for all X,Y.

The true laboratory pair at 0 and 1 now sees the master pair starting
at column S·(A−R), beginning at master tick S·A. This displacement also
explains why the [moving observer obstruction](../suffix/README.md)
does not apply. The unbounded offset is embodied in the initial row.

## Why the alarm cannot go silent on a positive input

The [protected seam](../../../Rule30/CopperGuardChime.lean) keeps every site
strictly west of 6 on the Flare clock. At every multiple of eleven
the nine sites from 6 through 14 disagree somewhere with its natural
continuation. Both facts hold for an arbitrary continuation above 13.

Let W = 15 + 143·2²². A pair beginning at any master column n ≥ W
must disagree with its eleven-tick copy somewhere over the next
n + W + 10 possible starting ticks, inclusive.

1. Otherwise, beginning at the next multiple of eleven, left
   permutivity reconstructs eleven-tick agreement throughout the
   strip from −W to W.
2. Look at eleven ticks of adjacent pairs beginning at sites
   15 + 143i for i from 0 through 2²². Two pairs must have the
   same 22-bit history.
3. The [westward reconstruction](../../../Rule30/CopperGuardChimeBeat.lean)
   now continues one site at a time, wrapping the temporal comparison
   by the eleven-tick agreement. The nine seam cells would have to
   match sites to their west at the same Flare phase. That is
   [impossible](../../../Rule30/CopperGuardChimeSeam.lean).

Positive differences give n ≥ S > W. Nonpositive differences put
both sites inside the indefinitely protected plate. The same detection
works for any known [upper threshold](../../../Rule30/CopperGuardChimeThreshold.lean)
in the first counter with the second held fixed.

A separate [first-loss theorem](../../../Rule30/CopperGuardChimeTrace.lean)
has no spatial shift. For an age of 2ʲ(2k+1) original header periods
and j ≥ 25, the first heartbeat loss at site zero occurs exactly when
the rank-j moving tap crosses that site. The times grow strictly with
j, independent of k. This identifies the first nonzero rank of a phase.
It does not locate a queue halt.

## Reproduction

```sh
lake build Rule30.CopperGuardChimeResult
make orbit_fast
python3 -m research copper_guard_chime
python3 -m unittest discover -s tests -p test_copper_guard_chime.py
```

The finite replays compare the translated installations against the
master, scalar and native stepping, and the temporal and spatial tests.
For a twelve-bit header and displacement 128, master ages 96 and
128 give no hits in 256 windows. Ages 160, 192 and 256 give 199,
196 and 188 hits. These small offsets illustrate the mechanism.
The guaranteed separation and actual fixed interpreter are far larger
and are covered by the Lean proofs.
