# Rule 30 research checkpoint, 16 December 2026

**Research paused. Rule 30 universality remains open.** Use `main`.
The last integrated source before this snapshot is
[bc051338](https://github.com/skryl/rule30/commit/bc051338dc527e9a9047816c4e42066bdc524d77).
Its parent [b1227b43](https://github.com/skryl/rule30/commit/b1227b430f7b9c89b4fa52df0ecbb20a75b3c3f4)
is the last full root build recorded here. The Ring addition compiled
separately, passed five tests and had 39 declaration checks. See
[the saved logs](checks/). No new research or fresh full-suite run was
undertaken for this snapshot.

## Resume here

Keep at least one researcher dedicated to the **original five-rule Bobbin**
and one to **eight-rule Bobbin**. The other four assignments below support
the same goal. Assume the two former outside teams are inactive.
[The older checkpoint](../checkpoint/README.md) is historical.

| Assignment | Integrated starting point | Saved work and first task |
|---|---|---|
| Eight-rule sender | [Lyric](../../TRACK_LYRIC.md) and [Aria](../../TRACK_ARIA.md) | [eight](eight/) has timing checks, searches and a sample western strip. Replace the moving reader and pulse generator with ordinary Rule 30 dynamics. Keep the command-clock route open. |
| Five-rule expressivity | [Ring](../../FORWARD_LOOM_BOBBIN_RING.md) and [Cascade](../../BOBBIN_CASCADE.md) | [five](five/) has the latest C++ searches including [causal.cpp](five/recur2/causal.cpp) and its [four rows](five/recur2/body.txt). Seek autonomous changes of operands on repeated passes. |
| Repeated physical receiver | [Strike Port](../../PENTA_TOLL_EAST_STRIKE_PORT.md) | [strike-grid](strike-grid/) has eight Lean modules plus strips and replay. Recheck the recurring detector and solve spurious admissions before claiming a connection to Lyric. |
| Ordered return on a stationary station | [Eye FIFO](../../PENTA_TOLL_EYE_FIFO.md) | [swift](swift/) has twelve Lean modules and a replay. Its [stationary theorem](swift/Rule30/PentaTollSwiftUniversal.lean) assumes the FIFO condition. Supply a finite eastern input and prove the condition for every instance. |
| Moving memory | [Roll](../../DRUM_EAST_ROLL.md) | [Lamp](lamp/DRUM_EAST_LAMP.md) has nine Lean modules, a replay and five tests. It connects a genuine lamp to two circulating positions. Test increasing capacity and delay with new data. |
| Reusable logic | [Socket](../../DRUM_PITCH_SOCKET.md) | [logic](logic/) has five Lean modules, timing tables and search code. [The saved error](logic/Compiler-75.log) is in [lookup at line 60](logic/Rule30/DrumPitchLogicCompiler.lean#L60). Recheck the four possible inputs before relying on the proposed compiler. |

Local build products were present for the three receiver, Swift and Lamp
drafts at capture. The saved audits for [Swift](swift/audSwift.log) and
[Lamp](lamp/drumeastlamp-audit.log) contain 72 and 73 results respectively.
The [Lamp tests](lamp/lamptest.log) passed in the agent workspace.
Strike Grid still needs a release audit. All four packages are kept
outside the library imports and test discovery. An empty log or a
compiled artifact alone is insufficient for release.

The [shelved files](shelved/) retain their original paths relative to
the repository root. They cover eight unintegrated FlareResidue modules
and four earlier alarm-export edits. They are independent of the six
assignments. Preserve them when refreshing a workspace.

## Reproduce in a disposable checkout

Use Lean 4.19.0 as pinned by `lean-toolchain`. Build the fast runners
before Python tests so runner-dependent tests do not skip. Use the
automatic SIMD backend and compare scalar replays where available.
From the repository root in a separate clone or a clean worktree, run

```sh
git fetch origin main
git switch --detach origin/main
checkpoint=wip/2026-12-16
(cd "$checkpoint" && sha256sum -c SHA256SUMS)
make orbit_fast preload_fast
lake build Rule30.ForwardLoomBobbinRingResult Rule30.BobbinCascadeCycle Rule30.TrackLyricResult
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_ring.py' -v
python3 -m unittest discover -s tests -p 'test_bobbin_cascade.py' -v
python3 -m unittest discover -s tests -p 'test_track_lyric.py' -v
```

For example, restore only the repeated receiver in that disposable checkout.
Check for already integrated versions before copying files.

```sh
cp -n "$checkpoint"/strike-grid/Rule30/*.lean Rule30/
lake build Rule30.PentaTollEastStrikeGridInstall
root="$PWD"
(cd "$checkpoint/strike-grid" && PYTHONPATH="$root" python3 strikegrid.py)
```

The replay writes `gridwest` in its working directory. Use another scratch
directory if preserving the copy there matters. For the other drafts
copy their own `Rule30/*.lean` similarly and use the endpoints
`Rule30.PentaTollSwiftUniversal`, `Rule30.DrumEastLamp` or
`Rule30.DrumPitchLogicCompiler`. The last of these is expected to fail.
Run the Lamp tests with

```sh
PYTHONPATH="$PWD:$PWD/$checkpoint/lamp" python3 -m unittest discover -s "$checkpoint/lamp/tests" -p 'test_drum_east_lamp.py' -v
```

## Supporting material

The [supplementary archives](archive/) preserve 10,568 files from the
research workspaces, including earlier search code, input data, notes,
variants, manifests and selected output. The seven archives cover
`dec15-loom` (including its `writer/` subdirectory), `dec15-sentry`,
`dec15-flare`, `dec15-tiles`, `dec15-aperture`, the earlier
`dec15-crest` and the coordinator's `r30-dec15`. Each name reflects
the workspace's start date. These are supplemental source snapshots.
Files identical to repository or primary checkpoint contents may be
omitted. Build products, symlinks, caches, large generated tables and
most transient logs are excluded. Archived scripts may refer to old
paths or require regenerated inputs. Use the visible track folders
and the integrated code first.

```sh
gzip -dc "$checkpoint/archive/INDEX.tsv.gz" | grep -E 'causal|lag.cpp|transfer|strike|ptlamp'
scratch=$(mktemp -d)
tar -xzf "$checkpoint/archive/dec15-loom.tar.gz" -C "$scratch"
```

The index gives archive stem, path within the original workspace,
byte count and SHA-256. The top-level checksum file covers the seven
archives, index and visible snapshot files. Drafts preserve original
whitespace. The archive has no effect on the production site, the
Lean root `Rule30.lean`, or `tests/Audit.lean`.

For integration, promote only the reviewed modules and their tests.
Add validated endpoints to `Rule30.lean` and the corresponding
declaration checks to `tests/Audit.lean`. Inspect the axiom output
and run `make check` before claiming full verification. Record
any remaining hypothesis explicitly.
