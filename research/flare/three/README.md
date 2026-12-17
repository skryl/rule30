# A common western plate for Match

The cyclic table is `[00, 01]`. The input `10` drains after four commands.
The input `01` returns to its original state every two commands. On both
inputs command 3 reads a singleton produced by the program. This example
uses the **same initial cell at every western site** in the two runs.

The halt branch is causal. On the loop branch a shield already separates
the oscillator from the contact. Changing that contact has no effect.
There is one explicit numerical hypothesis in the Lean result for the loop.

## Load once

The [single inverter](../inverter/README.md) receiver used a different western
strip for each tape. Here the reference for the strip is **always** the
`10` source, even during a run with `01`. Its construction uses that fixed
reference's two eastern time histories up to tick 97,120. It never tracks
the chosen input's execution to regenerate the strip.

| Initial sites | Contents |
|---|---|
| x < 2,266,404 | Ordinary Flare period at phase 38 + x |
| 2,266,404 ≤ x < 3,011,029 | 744,625 fixed western bits |
| 3,011,029 ≤ x < 3,011,071 | 42 raw Match source bits |
| x ≥ 3,011,071 | Zeroes |

Only 10 source cells differ. The 42 cells encode the original Chime
stream, translated by 3,011,068. The seed phases are 18 for `10` and
16 for `01`. Both tapes preserve every head read up to and including
command 3 and both mask reads at tick 64,352. The western preparation
cannot change any site on or east of the moving source ray.

## What happens at the contact

The singleton arrives at x = 3,108,149 on tick 97,120. The halting
program produces a zero. The two cells immediately to its west are
`10`. Rule 30 therefore places `1 XOR (0 OR b)` one cell farther west
on the next tick. Three such steps give the sequence `0 → 1 → 0 → 1`.
The last high launches the ordinary Pin return to the stationary
site-2 clock. Toggling just the original zero at tick 97,120 changes
the sequence to `1 → 0 → 1 → 0` and prevents the return.

For `01`, the same western plate interacts with the earlier input
history. By tick 97,123 the half-line west of 2,990,708 is a clean
clock with phase 57 at that boundary. The next nine cells, in increasing
site order, are `111010011` (407 with the western cell least significant).
This is a closed Flare shield. Induction keeps the site-2 clock running
for all later ticks regardless of changes east of the shield. In
particular, a flip at the singleton cannot affect this checkpoint.

## Reproduction and proof boundary

Build the repository's `orbit_fast` runner. Use `python -m research flare_three`
to regenerate the plate and replay the adaptive reads, contact and
complete western checkpoint. The script checks every potentially
disturbed clock cell at tick 97,123. Farther west the entire backward
light cone lies in the unchanged periodic background. Add `--scan`
for four full stationary sensor scans. The observed AVX-512 results
through tick 6,313,412 were as follows.

| Input | Flip at contact | Terminal word at tick 97,123 | First site-2 vertical `00` |
|---|---|---|---|
| 10 | No | 0110111101 at 3,108,137 | 6,313,412 |
| 10 | Yes | 0110111100 at 3,108,137 | None through cutoff |
| 01 | No | 111010011 at 2,990,708 | None through cutoff |
| 01 | Yes | 111010011 at 2,990,708 | None through cutoff |

[FlareInverterChain](../../../Rule30/FlareInverterChain.lean) handles arbitrary
inverter depths. Its [intervention](../../../Rule30/FlareInverterChainFlip.lean)
and [shared plate](../../../Rule30/FlareInverterChainCommon.lean) theorems
separate what is guaranteed on the reference branch from what remains
true after a suffix substitution. [PentaMatchPlate](../../../Rule30/PentaMatchPlate.lean)
proves the common west, two unchanged source suffixes, all six reads,
the positive first missed high and sensitivity without numerical assumptions.

[PentaMatchPlateAlarm](../../../Rule30/PentaMatchPlateAlarm.lean) names the
remaining hypothesis `LockCheck`. It states exactly the western clock
and nine-bit shield checkpoint on the unmodified `01` branch. The
[shield proof](../../../Rule30/FlareInverterChainShield.lean) and theorems
`live`, `heard`, `alarm` and `remainsLocked` turn that one hypothesis into
infinite silence, the two-input halt equivalence and the same shield
under intervention. The raw AVX replay checks this hypothesis
independently. Lean has not verified that large numerical evaluation.

This gives a shared receiver for two tapes at one appointment. It
leaves open a shared receiver sensitive on **both** inputs, repeated
transmission, arbitrary input sizes and halting at an unknown time.
It does not establish Rule 30 universality.
