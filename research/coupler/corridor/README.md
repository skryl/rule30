# Arbitrarily many genuinely new Flare entrances

A single ordinary Rule 30 orbit can construct as many fresh
[Rise](../../compass_queue/flare_resend_rise/README.md) entrances as requested.
The initial row fails the full western wall test beyond site 51.
Later, on one orbit, **every** mixture of 29- and 40-tick extensions
works through the specified count. All seven probes at every landing
stay neutral, with neither a gate opening nor a protective shield.
An arbitrary moving eastern input survives the installation.

## Construction

Use the Flare phase `bit(38+i)` to the west, so entrance zero is
at site 9. For a positive integer D set

    T = 33D + 2       a = 286D + 64       c = a + 17 − T.

At T require the western period through a−1, followed by the
17-bit word 47825 in low-bit-first order. This is **profile 2** of
the [backward table](../../../Rule30/CompassQueueFlareKeyTable.lean), distinct
from both key openings. Keep any supplied eastern input on and above
the ray c+t at every tick t. A right-to-left inverse recurrence
determines the initial lower strip. The [construction](../../../Rule30/CouplerCorridorGrow.lean)
is effective and the eastern input can have any continuation.
No key event is possible through T. There is no prescribed launch.

The first departure from the western period at time zero is either
43 or 51. At time t through T the departure b satisfies

    3b = 140 + 26t + correction(profile)
    −11 ≤ correction(profile) ≤ 21.

This is the end of a prepared periodic prefix. Its speed exceeds
one because the inverse recurrence has prepared the strip to its
east. A change to the input still has ordinary unit-speed causal
bounds. After T a light-cone bound suffices. The [proof](../../../Rule30/CouplerCorridorFresh.lean)
checks both estimates, including the probes 75 ticks past a landing.

## All reachable entrance times

The initial row has no valid western wall of *any* phase at any
site 9+13k for k ≥ 4. For each k from 0 to 5D, the [exact rule](../../../Rule30/CouplerCorridorChain.lean)
for reaching that site is

    t = 29k + 11i,    0 ≤ i ≤ k.

At every such time the entire resting entrance is present and the
next seven probes are neutral. Thus 5D−3 spatially distinct entrances
that were genuinely absent at time zero are now present. A positive
alarm must have a route beyond this whole region, reaching an opening
at some k > 5D, t > 145D. Nothing has selected the elapsed time or
the continuation of such a route.

The same [neutral corridor argument](../../../Rule30/CouplerCorridor.lean)
also applies to a plain, initially periodic strip. In particular,
[Tide](../tide/README.md) stays neutral through as many links as its
delivery tick on **both** trajectories. The [specialization](../../../Rule30/CouplerTideRise.lean)
shows that in both layouts every first non-neutral landing on the
active orbit follows exhaustion, even when delivery used the final
generated zero. Tide has its own known delivery tick and initially
prepared links.

## Replay and limits

```sh
lake build Rule30.CouplerCorridorFresh Rule30.CouplerTideRise
python -m research coupler_corridor 8 11001001100110111
python -m unittest discover -s tests -p test_coupler_corridor.py
```

The native replay at D = 8 starts from a defect at 51. It checks all
861 landings through site 529, the seven visits at each, the retained
upper ray through T and the non-opening profile at T. The last probe
is at tick 1675. Only the Lean proofs quantify over all D and every
eastern continuation.

D is a finite preparation parameter. Larger D needs a longer initial
strip. No forever-extending path or logical equivalence of an eventual
opening to arbitrary source exhaustion follows from this construction.
