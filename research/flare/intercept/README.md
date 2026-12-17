# Intercept · one moving read port through the empty command

For the cyclic tag table **(ε, 01)** and every m ≥ 1, a single moving
cell gives the actual head at every live command. The port takes 286
sites east or west according to the bit it just read. It can run
forever. On the terminating input it reverses at the first wholly
generated tape and reaches site 21 exactly at exhaustion.

A separate detector can just watch **site 2 on every tick**. Its first
vertical `00` ends 39 ticks after exhaustion. A spatial detector on
sites −2 through 1 sees its first `0011` one tick later. Both are
silent forever on the productive input.

| Input | Turn command | Empty command | First 00 ends |
|---|---:|---:|---:|
| (01)ᵐ | Never | Never | Never |
| (01)ᵐ0 | 2m+1 | 4m+1 | 572(4m+1)+39 |

## What the reader actually does

Initialize the port at −265 and the phase at zero. Every 572 ordinary
ticks, starting at zero, read just the bit b under the port.

1. The current head is phase XOR b.
2. Move 286 sites east if b is low, 286 west if high.
3. Alternate the phase.

No input length, queue length, absolute date or search for the pulse is
used in these steps. They describe a read-only probe. The stationary
detector needs none of them. Removing the probe changes no part of the
Rule 30 trajectory.

## A complete example

For input `0101010` the stopping branch contains one extra initial high
at site 3739 in the period-143 [Flare](../../compass_queue/flare/README.md) field.
The signals below are physical cells on the ordinary run.

| Command | Tick | Probe | Bit | Tape before step |
|---:|---:|---:|---:|---|
| 0 | 0 | −265 | 0 | 0101010 |
| 1 | 572 | 21 | 0 | 101010 |
| 2 | 1,144 | 307 | 0 | 0101001 |
| 6 | 3,432 | 1,451 | 0 | 0010101 |
| 7 | 4,004 | 1,737 | 1 | 010101 |
| 8 | 4,576 | 1,451 | 1 | 10101 |
| 12 | 6,864 | 307 | 1 | 1 |
| 13 | 7,436 | 21 | 1 | Empty |

The output words first appear at 7,475 and 7,476. In a separate
diagnostic, flip **only site 1737 at tick 4004**. The alarm at site 2
stays quiet forever. The [proof](../../../Rule30/FlareInterceptVeto.lean)
works for the turning cell of every positive input, with the pre-edit
history included.

## Why this works

Use the two-sided background bit(38+i) from [Drift](../../compass_queue/flare_drift/README.md).
At site 21+286(4m+1) put the complement of the last input symbol. Every
other site remains unchanged. This [one-cell encoder](../../../Rule30/FlareInterceptCode.lean)
computes m by integer division of the input length by two.

* A high starts a [Mill](../../compass_queue/flare_mill/README.md) pulse. At command j
  the pulse occupies site 21+286(4m+1−j), with an undamaged medium to
  its west. The probe moves east along −265+286j. It reads only lows
  until the two positions coincide at j=2m+1. Thereafter it reads only
  highs while following the pulse back. [Flight](../../../Rule30/FlareInterceptFlight.lean)
  and [Meet](../../../Rule30/FlareInterceptMeet.lean) prove both directions.
* Each consumed input pair generates another 01. The extra trailing
  zero is deleted without a write. All m freshly generated pairs now
  start on phase one. Every zero skips its appendant and every one
  selects ε. The rest of the queue therefore drains one symbol per
  step. With no trailing zero the regenerated pairs preserve phase and
  are replenished indefinitely. [Source](../../../Rule30/FlareInterceptSource.lean)
  and [Heads](../../../Rule30/FlareInterceptHeads.lean) prove the tape formulas
  and the readout at every command.
* [Simulation](../../../Rule30/FlareInterceptSimulation.lean) links each physical
  row to the cyclic tag configuration, including the moving readout.
  Its stopping predicate is the **actual empty tape**.
  [Contact](../../../Rule30/FlareInterceptContact.lean) identifies the turn, the
  one-cell veto and the empty station. [Alarm](../../../Rule30/FlareInterceptAlarm.lean)
  covers every tick from initialization.

## Limits

This is a restricted, decidable family. The length sets the initial
distance, and the last letter determines the outcome. Every quiet
length gives the same undisturbed row. The invariant retains m, while
the probe reads heads without recovering the multiplicity of identical
pairs. The westbound pulse starts at initialization. Its meeting with
the generated head is necessary for that report, but no general queue
has been shown to initiate such a pulse at an unknown runtime.

```sh
lake build Rule30.FlareInterceptContact
python3 -m research flare_intercept 3
python3 -m unittest discover -s tests -p test_flare_intercept.py
```

The [replay](flare_intercept.py) samples the full set of reachable
positions on a finite cone before following the indicated path. The
independent source simulation only checks the measurements afterward.
The infinite guarantees come from Lean.
