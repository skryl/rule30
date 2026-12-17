# Chime during generated commands

[Chime](../chime/README.md) gives a stationary heartbeat alarm on one
compiled family of the fixed eight-rule Track interpreter. The source
program compares two natural numbers and halts exactly when `y < x`.
The launch encoding, reference, and station are unchanged here.

## What happens on a run

Write `L` for the initial raw tape length and number the commands from
zero. In every active command `j ≥ L+3` the following are equivalent.

* There is a failure of the two-cell heartbeat at sites 0 and 1 with
  both readings, eleven ticks apart, wholly inside this command.
* The raw cyclic tag computation eventually empties.

The one-row version tests the fixed strip from −11 to 12. It can run
continuously. The command boundaries are used in the proof only. The
installation receives neither a last command index nor a duration bound.

On halting inputs, let `K` be the first empty index. The ordinary raw
dequeues at `K−30`, `K−20` and `K−10` all have high heads. Each is
witnessed by a physical cell of the very same Rule 30 evolution. The
cell's position and polarity depend on the clock and index. The first
of these three commands occurs at least `x+3` commands past the entire
original tape. All thirty final intervals contain completed stationary
reports. Taking `(x,y) = (n+1,n)` gives such a train more than `n`
commands beyond the initial tape for any natural `n`.

On nonhalting inputs, all eight phases execute genuine high dequeues
arbitrarily far beyond the initial data. The station remains quiet at
every tick.

## Why this is insufficient

The alarm reads the relative displacement of the initial clock and its
reference. **There is already a completed alarm before the third raw
command starts on every halting input.** The first two commands generate
twelve raw bits and their net tape growth of ten makes the physical
interval long enough. The later coincidence therefore establishes no
causal transmission from a generated head to the station.

## Lean proofs

* [Prompt](../../../Rule30/CopperGuardPrompt.lean) bounds the physical duration
  of each launch and fits a complete alarm inside the command.
* [Return](../../../Rule30/CopperGuardPromptReturn.lean) identifies the raw cell
  realizing the head at launch, calibrated from the master clock.
* [Extent](../../../Rule30/CopperGuardPromptExtent.lean) uses the first generation
  to bound how many generated commands must precede the final train.
* [Warning](../../../Rule30/CopperGuardPromptWarning.lean) aligns three genuine
  generated high heads with the fixed station.
* [Early](../../../Rule30/CopperGuardPromptEarly.lean) proves the early report.
* [Quiet](../../../Rule30/CopperGuardPromptQuiet.lean) gives the unbounded
  generated delay and all eight quiet controls.

Build all six modules with `lake build Rule30.CopperGuardPromptQuiet`.
