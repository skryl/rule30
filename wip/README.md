# Unfinished Rule 30 research

For the current work, see the [research directory](../research/README.md)
and [handoff](../research/project/handoff/README.md). This folder preserves earlier
experiments. To reproduce a dated checkpoint with its original filenames
and imports, use the revision linked below.

**Paused on 21 December 2026.** Read the [new handoff](../research/project/handoff/december21.md)
and [saved research](finish-dec21/README.md) for six tracks, verification
commands and the candidate transfer from a live zero decision.

**Earlier pause on 16 December 2026.** Start with
[GitHub issue #9](https://github.com/skryl/rule30/issues/9) and the
[December 16 checkpoint](https://github.com/skryl/rule30/blob/52f58b65c4c024cb6dd6ddf817bfcdabb7fe5061/wip/2026-12-16/README.md) for the six assignments,
proof status, outstanding drafts and restart commands. The
[agent brief](../research/project/handoff/README.md) and [December 15 checkpoint](checkpoint/README.md)
also preserve earlier work.

## Earlier work

The [December checkpoint](https://github.com/skryl/rule30/tree/63fe4bd/wip)
preserved six research workspaces and a simulator draft. The files still
under `wip/` are outside the main Lean build. Some searches assume the
original scratch directories or generated inputs. Follow the links below
for the results that have moved into the main library and theorem audit.

| Directory | Research and verified results |
| --- | --- |
| [autonomous](autonomous/) | [Carry scans](../research/watch_head/contact/README.md), [selective writes and readback](../research/watch_head/choice/README.md) and [distant operands](../research/watch_head/dispatch/README.md) |
| [cross-control](cross-control/) | [Returning shuttle choices](../research/quad/shuttle_join/README.md), [a 368-tick selector](../research/quad/funnel/README.md) and [a pulse that crosses a tape](../research/quad/glider/README.md) |
| [forward](forward/) | [Two writable outputs](../research/general/dual/README.md), [repeated gates](../research/forward/array/README.md) and [a growing chain of selections](../research/forward/chain/README.md) |
| [reversible](reversible/) | [Register actions on return](../research/transit/factors/README.md), [optimal programs](../research/transit/study_return/README.md) and [recurring gate inputs](../research/transit/front/README.md) |
| [sections](sections/) | [All 32,768 four-bit programs](../research/compass/four/README.md) and [a signed register](../research/compass/four_signed/README.md) |
| [stationary](stationary/) | [Gates on two stored bits](../research/quick_library/overview/README.md), [a repeated address selector](../research/quick_library/study_return/README.md) and longer alarm searches |
| [simulator](simulator/) | The reference encoders have been integrated in [storage_reference.py](../tests/site/storage_reference.py) |

The six demos from [observe.mjs](../docs/observe.mjs) and
[mixer.mjs](../docs/mixer.mjs) are now in the circuit catalog and
offline bundle. The [seed generator](../scripts/site/observe-data.py)
builds their data. The site tests compare each displayed sample
with a separate encoder and a native Rule 30 replay.

## Four-bit replay

The numerical check in [sections](sections/) covered all 32,768 program
keys and 16 inputs per key. It checks 512 steps and restoration of the
program cells. The operations have a fixed order of dependency among
the four bits. The [completed Lean proof](../Rule30/CompassFourProgram.lean)
includes the inverse compiler. The [kernel check](../Rule30/CompassFourCheck.lean)
covers every input and program, independently of the native replay.

From the repository root, the standalone check against the saved
candidate table is

```sh
cd wip/sections
g++ -std=c++20 -O3 -march=native checkallfour.cpp -o /tmp/checkallfour
/tmp/checkallfour < tf8
```

None of these drafts establishes Turing universality.
