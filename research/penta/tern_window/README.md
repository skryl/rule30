# Tern on one orbit through any finite cutoff

**Every finite prefix can be initialized. The seed depends on the
cutoff.** The west contains the required commands for every visit up
to that cutoff, including the delayed ones. Extending the computation
requires preparing a new seed. This does not settle Rule 30 universality.

## A target on ordinary Rule 30 cells

[Mount](../../../Rule30/PentaTernDelay.lean) specifies an initial row using three
requirements. Every observation is on that row's unmodified evolution.

* Start in phase zero.
* For each 39-tick block, the early pin, the late sample and the
  returning packet realize the five-phase [local table](../../../Rule30/PentaTernLocal.lean).
  The western control field is free to vary.
* At each block the command pin is either low or one specified bit.
  The [contact list](../../../Rule30/PentaTernPins.lean) is fixed by the machine.
  The initial word supplies the first N visits. Later contacts must
  equal earlier samples, using the [three-child schedule](../tern/README.md).
  [Causality](../../../Rule30/PentaTernDelay.lean) proves all the sources are
  strictly earlier.


[Matched](../../../Rule30/PentaTernOrbit.lean) proves agreement with the wired
board by strong induction. [Moving and stationary](../../../Rule30/PentaTernAlarm.lean)
give two conditional conclusions. A Mount suffices for the prescribed
moving pulse to detect counter halting. For a stationary alarm, also
supply a finite spacetime pattern on **that same run**. It must never
appear before a report and must eventually respond to every sufficiently
late report. This permits losing finitely many reports.

## Finite construction

[Provision](../../../Rule30/PentaTernWindow.lean) gives the supply equalities for
every visit j below a chosen n. The local table works for all time.
The far west is fixed periodic ground and the east may be blank. For
T blocks per visit the finite west suffices down to site −939−633Tn.
After Tn blocks the pin stays low. Choosing n equal to the input
length gives the entire first sweep from the input alone.

```sh
make preload_fast orbit_fast
python -m research penta_tern_window 14
python -m unittest discover -s tests -p test_penta_tern_window.py -v
```

The diagnostic uses a closed three-label fragment. It checks every one
of 2,310 contact bits against the initial bundles or the actual earlier
samples of that run. Visits 3, 7 and 13 report. There are zero assignments
after initialization. The earlier samples and the later inputs agree
by preparation. This gives no evidence that changing the former will
change the latter.
