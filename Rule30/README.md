# Finding a proof in Lean

[Project overview](../README.md) · [Observation model](../guide/universality.md) · [Research studies](../research/README.md) · [Proof guide](../guide/proofs.md) · [Build guide](../guide/build.md)

**Start with [the external reader](TrackPairReadSnapshotTheorem.lean#L69).**
For every two-counter program and input, a fixed external reader accepts
some current row exactly when the program halts. On a halting run it
accepts arbitrarily late. The reader uses the trimmed width to schedule
a test of adjacent bits. Finding the ends and computing the schedule are
external work. The schedule includes verification of a proposed queue history.
Universality of Rule 30 itself remains open.

## Read the proof in stages

This directory contains 22,650 Lean modules. The files below give entry
points to the main argument. Each file begins with its immediate imports.

| Question | File and declaration |
| --- | --- |
| How does one Rule 30 tick work? | [Basic](Basic.lean) defines `localRule`, `step` and `run` on an integer line. |
| What counts as halting? | [TwoCM](TwoCM.lean) defines `Terminates` and proves `partialRun` for the two-counter machine. |
| Why do eight cyclic tag rules suffice? | [The compiler](DoubleRelayBobbinTrackTwo.lean) proves `Binary.correct`. [The fixed interpreter](DoubleRelayBobbinTrackFixed.lean) proves `Fixed.correct` with the same table for every input. |
| Where is the physical queue? | [Queue encoding](CompassQueueEncoding.lean) constructs the finite patch and proves `Queue.observer` for a moving reader. |
| How can a reader dispense with absolute coordinates? | [Width encoding](TrackPairReadSnapshotWidth.lean) adds a leftmost live cell. `protectedSuffix` and `clockless` explain the effect. |
| What does the newest row have to show? | [Current-row test](TrackPairReadSnapshotCurrent.lean) defines `schedule` and `currentRow`. The theorem `budget` limits the interval to ⌊log₂ log₂ W⌋ bits at width W. |
| How do the steps fit together? | [The final theorem](TrackPairReadSnapshotTheorem.lean) proves `interval`, `safe` and `reduction`. |

### What simpler readers miss

- [The original encoding](TrackPairReadSnapshotOrbit.lean) supports a moving reader and a reader given the absolute right endpoint. Theorem `noScene` rules out a freely translated finite scene as a halt test on those seeds.
- [Short words](TrackSnapshotCookAllCM.lean) recur even on looping inputs of the padded encodings. The bounds cover spatial words through 14 cells and temporal words through 15 ticks.
- [Fixed right-edge windows](TrackSnapshotLimitTable.lean) admit a finite decision table for each stateless reader with width metadata. [A pair of compiled inputs](TrackSnapshotLimitCM.lean) illustrates the obstruction. [The waiting-time bound](TrackSnapshotLimitCost.lean) quantifies it.

## Find a module or theorem

Run commands from the repository root. A file path determines the import.
For example, `Rule30/TrackPairReadSnapshotTheorem.lean` becomes
`import Rule30.TrackPairReadSnapshotTheorem`. The namespace inside that
file determines the theorem's full name.

```sh
grep -nE '^(import|namespace|theorem) ' Rule30/TrackPairReadSnapshotTheorem.lean
python3 -m research.catalog --find Rule30.TrackPairReadSnapshotTheorem
```

The second command lists notes that cite this module. To work in the
other direction, `python3 -m research.catalog --find BOBBIN_SHUNT`
shows the [five-rule study](../research/bobbin/shunt/README.md), its
Python import, test command and cited Lean modules.

## Build and audit

Install [Lean via elan](https://lean-lang.org/install/). The
[toolchain](../lean-toolchain) pins Lean 4.19.0. Start with the small
dynamics module or build just the reduction and its dependencies.

```sh
lake build Rule30.Basic
lake build Rule30.TrackPairReadSnapshotTheorem
```

Once the second build finishes, ask Lean for the theorem's type and
the axioms it depends on.

```sh
lake env lean --stdin <<'LEAN'
import Rule30.TrackPairReadSnapshotTheorem
#check Rule30.TrackPairRead.Snapshot.Width.reduction
#print axioms Rule30.TrackPairRead.Snapshot.Width.reduction
LEAN
```

For the full library, run `make proofs`. This builds the
[aggregate import](../Rule30.lean), then runs two checks.

- [Namespace.lean](../tests/Namespace.lean) checks every imported theorem in `Rule30`, including private lemmas. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
- [Audit.lean](../tests/Audit.lean) prints dependencies for individual results. Search for the theorem's qualified name to find its entry.

Lake caches completed builds. When adding a module, make sure the
aggregate imports it directly or through another file so the namespace
audit includes it.
