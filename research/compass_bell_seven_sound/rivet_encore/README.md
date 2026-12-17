# Two chances for the same stationary report

Start with the [Reprise](../rivet_reprise/README.md)
copy sender. On input one, every launch appends the next single one.
On input zero it drains. Encore installs a different common western
field and leaves the two raw input choices one cell apart. The
observer looks only for 0010 on sites −3 through 0, on every tick.

Write R = 39373 + 533n, with n any natural. The high input at R+20
generates a high at R+113 on tick 98. That high in turn controls
a high at R+102 on tick 124. The latter is the westernmost change
at that instant if the generated head at 98 is flipped. This is
the first signal. The second is the newly generated launch at
R+882 on tick 882. The same observer accepts either signal.

| Run | Input | Head 98 | Relay 124 | Head 882 | First 0010 |
| --- | --- | --- | --- | --- | --- |
| Unedited high | 1 | 1 | 1 | 1 | 124778 + 1677n |
| Unedited low | 0 | 1 | 0 | 0 | never |
| Drop relay | 1 | 1 | 0 | 1 | 127469 + 1677n |
| Drop second head | 1 | 1 | 1 | 0 | 124778 + 1677n |
| Drop both | 1 | 1 | 0 | 0 | never |
| Drop first head directly | 1 | 0 | 0 | 1 | never |

The head columns show raw cell values at the positive input's
launch positions. The low input has already drained at tick 6,
so its tick 98 high has no sender command behind it. The four drop
tests are causal diagnostics, each implemented by lowering only
the indicated highs and evolving under Rule 30 in between. In
particular, losing the relay and losing the generating head have
different consequences. The two accepted pathways share an
upstream dependency. The claim covers the particular relay loss
and second-head loss in this table.

[Recover](../../../Rule30/CompassBellApertureSevenSoundPortRivetEncoreRecover.lean)
proves that dropping the relay restores the **whole** Reprise row
at the same tick, forever after. [Gate](../../../Rule30/CompassBellApertureSevenSoundPortRivetEncoreGate.lean)
preserves the original calibrated sender's entire parser check
at tick 882 under relay loss. [Clock](../../../Rule30/CompassBellApertureSevenSoundPortRivetEncoreClock.lean)
identifies all the high sender's launch commands.
[Branches](../../../Rule30/CompassBellApertureSevenSoundPortRivetEncoreBranches.lean)
proves the first-report and forever-silent outcomes in the table.
[Result](../../../Rule30/CompassBellApertureSevenSoundPortRivetEncoreResult.lean)
gives the disjunction on the two downstream bits, every 13-tick
receiver renewal up to the first report on ordinary inputs, and
the correspondence with the copy sender's marked event.

Run the short packet and lock checks with

    python -m research compass_bell_aperture_seven_sound_rivet_encore

Add `--raw all` for an independent every-tick replay of all six
histories through tick 127560 at n = 0. The parameter `--distance n`
extends the run and the transmission path. It does not change
which two copies are tested. This construction gives two chances
on the singleton copy source. It does not transmit an arbitrary
Siren computation or prove recovery from arbitrarily many losses.
