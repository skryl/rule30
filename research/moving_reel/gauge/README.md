# Reading a supplied Track pass

A fixed receiver reports the absence of a high in a supplied bit string of
arbitrary finite length. The [compiled Track model](../../double_relay_bobbin_track/overview/README.md)
provides two ways to use this result. In both, the proof requires a separate
initial row for each state tested. Getting that state from an earlier
activation on the same Rule 30 orbit remains open.

## Physical operation

The patch for `u` with length n differs from the common period-143 background
`bit (246+j)` only within [−4106−4576n, −40]. At slot i starting with zero,
the following values are consequences of ordinary Rule 30 evolution.

| Tick | Site | Value |
|---|---|---|
| 143i | 9 | OR of all earlier inputs |
| 143i + 132 | 5 | Input i |
| 143i + 143 | 9 | OR through input i |

Each high sends a cold write. Additional writes preserve a set marker,
including for arbitrarily many consecutive highs. The western continuation
is restored after each slot. A single fixed challenge reaches the marker at
143n + 132. With no earlier high, cells −2 through 1 first read `0011` at
**143n + 163**. Otherwise they stay dark forever. The proof checks every
tick from zero. The monitor does not enable or disable observation at
particular dates.

The [input and report proofs](../../../Rule30/MovingReelGaugeCheck.lean) build on
[Spark](../spark/README.md) and [Sand](../sand/README.md). In a separate
[diagnostic](../../../Rule30/MovingReelGaugeEdit.lean), flipping just site 9 on an
unmarked challenge arrival suppresses the alarm forever. No such edit is
made on the ordinary trajectory.

## Connections to eight-phase Track

* For a raw command whose head is high, load its entire remaining tape.
  The [receiver](../../../Rule30/MovingReelGaugeSingleton.lean) fires exactly when
  the head was the only high. The [singleton criterion](../../../Rule30/DoubleRelayBobbinTrackSingleton.lean)
  supplies the equivalence to stopping for the launches in `encounter`.
* For a supplied true-half register v, load all positions 1, 3, 5, …
  without testing the outcome. The [activation proof](../../../Rule30/MovingReelGaugePass.lean)
  identifies the input at the [beacon slot](../../coupler/beacon/README.md) with an
  ordinary phase-five command. It is high on a live pass. On a stopping
  pass all sampled inputs are low and the receiver fires.
* If a stopping activation samples n positions, let k count raw commands
  up to the next generation boundary. [Activated.single](../../../Rule30/MovingReelGaugeEdit.lean)
  proves the raw trajectory has its singleton warning at k + 40n − 30
  and first empties at k + 40n. These are command counts, distinct from the
  receiver's physical tick count.

[Gauge.fixed](../../../Rule30/MovingReelGaugeCounter.lean) shows a two-counter program
halts exactly when **some** true-half register of the fixed compilation,
loaded this way, yields a report. Every such test on a nonhalting run stays
quiet forever. Selection and delivery of those registers are still external.
The terminal challenge is prepared according to the input length.

## Replay

```sh
lake build Rule30.MovingReelGaugeEdit
python3 -m research moving_reel_gauge 000 --full
python3 -m research moving_reel_gauge 001 --full
python3 -m unittest discover -s tests -p test_moving_reel_gauge.py
```

The first replay fires at tick 592. Use `--sweep` to select the odd positions
of a register. Finite replays check sample rows. Permanent silence follows
from the Lean invariant.
