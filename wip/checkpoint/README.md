# Cyclic tag halt research checkpoint

[Start with the agent handoff](../../research/project/handoff/README.md) ·
[Integrated source](https://github.com/skryl/rule30/tree/de89a79) ·
[Original snapshot](https://github.com/skryl/rule30/tree/77162ea/wip/checkpoint)

These are research drafts saved on December 15, 2026. They are outside
the main Lean imports, theorem audit and Python test discovery. The
integrated tree continues to build without copying any of these
files. **A general local halt signal for Rule 30 remains open.**

## Map of the archive

The [Rule30 directory](Rule30/) preserves the original module names of
44 Lean drafts. Six accompanying workspaces contain notes, 75 Python
scripts, 20 C++ sources, selected small data files and a separate
Flare audit. They exclude compiled binaries, caches and transient logs.

| Track | Where to resume | Current limitation |
| --- | --- | --- |
| [Queue Sentry](sentry/README.md) | `WatchHeadSieveTable` and `WatchHeadSieveLift` | The lower guard still needs qualification. Raw 0110 and 10100 each occur on both branches. |
| [Queue Flare](flare/README.md) | Search scripts and `flare-audit.lean` | The verified station can also fire on an empty input. |
| [Bell Crest](crest/README.md) | 14 `CompassBellCrest` modules | Actual pulses reach a post. The command schedule, pulse identification and post control remain external. |
| [Bell station](bell-station/README.md) | Six `CompassBellAperture` modules | Its simple periodic NOR receiver can only report on the first pass for T ≥ 10. |
| [Loom](loom/README.md) | Diagonal signal searches | Three auxiliary signal lines still carry the data and timing. |
| [Periodic tiles](tiles/README.md) | Candidate periodic interfaces and relay searches | Check complete Rule 30 extensions. Forced inputs and heuristic velocities are provisional. |

Four earlier lines are paused. The 14 `WatchHeadShadow` modules study
a second representation of a pulse count. The five `CompassLedger`
modules are an earlier stack reader superseded by
[One](../../research/general/one_counter/README.md). The two `CompassPriority` modules concern
a station on a 101-cell background. `TransitTogglePrefix` concerns a
staggered comparison output. Keep these separate from the present
local halt objective.

## Reproduce the draft checks

On the snapshot at `77162ea`, **42 of the 44 draft library modules
compiled individually** with Lean 4.19.0. This checks elaboration and
kernel acceptance of those files. The drafts have no combined release
audit. The Python sources passed syntax checks. C++ syntax checks
require generating `mtbl.inc` with `makecases.py` from the Flare
directory before checking `monitor.cpp`. Several tile searches include
`pass.cpp` with a renamed main function, which emits a missing-return
warning. Compilation does not verify the searches.

Use a disposable checkout so the experimental imports cannot shadow
the installed library. From a clone containing `77162ea`, run

```sh
scratch=$(mktemp -d)
git archive 77162ea | tar -xf - -C "$scratch"
cd "$scratch"
cp wip/checkpoint/Rule30/*.lean Rule30/
lake build Rule30.CompassBellCrestDrain Rule30.CompassBellApertureLock \
  Rule30.CompassBellApertureRelay Rule30.WatchHeadSieveTable \
  Rule30.WatchHeadShadowBalance Rule30.CompassLedgerRecord \
  Rule30.CompassPriorityApproach Rule30.TransitTogglePrefix
```

Then check the two failing modules separately.

```sh
lake env lean Rule30/WatchHeadSieveLift.lean
lake env lean Rule30/CompassBellCrestInstall.lean
```

* [WatchHeadSieveLift, line 44](Rule30/WatchHeadSieveLift.lean#L44)
  fails to rewrite `trip` inside the conditional in `follows`.
  First compare the predicate on x with the predicate on its 31-bit
  truncation. See the [receiver notes](sentry/README.md).
* [CompassBellCrestInstall, lines 47 and 78](Rule30/CompassBellCrestInstall.lean#L47)
  have type mismatches at `support`. Check the distinction between
  [Bell.support](../../Rule30/CompassBellState.lean#L31) and
  [Bell.Port.support](../../Rule30/CompassBellPortInstall.lean#L66).
  Qualifying the intended name is the first thing to try.

The track notes describe the state at interruption. These independent
restart checks were run after the sources were collected. Store any
future integrated proofs and their independent replays in the usual
project directories after validation.
