# A finite clock patch for exact reporting

Fix a cutoff `T` and a safe phase-four seed `x`. In `Rule30.Quick.Return.Cutoff`, `capped T x` copies every raw seed bit at its original site, starting at site 1. A patch independent of the seed occupies sites `−5−4(T+2)` through 0. The left exterior alternates, with 0 immediately before the patch. The right exterior is blank. `QuickCutoffCode` proves the resulting `Encoding` literally gives the capped row.

The patch prescribes the old trace at site −5 through tick `T+1`, then holds that site high forever. Left permutivity gives agreement through tick `T` at site −6 as well. A phase-zero label would have a 1 at −6 and a 0 at −5. Its full prefix forces −5 low on the following tick. After tick `T` this contradicts the prescribed high trace. Thus each detector has exactly the original hits through the cutoff, and none later. Every tick of the Rule 30 run is included in the claim.

## Checked interfaces

- `QuickCutoff` proves agreement and permanent exclusion of the phase prefix.
- `QuickCutoffRead` transfers arbitrary guarded detectors and the transfer readouts.
- `QuickCutoffLabel` specializes to the two 15-cell output patterns. Theorems `pattern`, `flag`, `first` and `two` describe the traces and their labels.
- `QuickCutoffResume` proves that advancing by a multiple of eight to a new safe start also advances the entire clock patch, with the remaining cutoff.
- `QuickCutoffEdit` handles a diagnostic change to site 2 four ticks after a transfer. Theorems `reenter`, `edit_pattern` and `edit_flag` give the exact remaining deadline, including permanent exclusion if the change came too late.
- `QuickCutoffCone` proves agreement at site `i ≥ −6` through absolute time `T+i+6` on ordinary and edited runs. In particular both copies can be sampled four ticks after the cutoff.

The clock programs a time bound. Its left patch does not test whether a computation has terminated. A complete trace claim also needs the program's proof of all hits through the bound.

## Independent replay

`python3 -m research quick_cutoff --check` compares the packed row with the unmodified phase-four evolution on 344 examples, including cutoffs 0 and 636. `python3 -m research quick_cutoff 0x97d --limit 636` prints all observed pairs of tick and label in one run. The finite replay provides a diagnostic check. Infinite-time exclusion follows from the Lean theorems.
