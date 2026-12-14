# Unfinished Rule 30 research

This checkpoint preserves six research workspaces and a simulator draft
as of 14 December 2026. The last integrated version is
[`ef43dc3`](https://github.com/skryl/rule30/tree/ef43dc3).
These files are outside the main Lean imports and theorem audit. Some
scripts assume their original scratch directories or generated inputs.
Treat the searches, proofs and tests here as drafts.

| Directory | Work at the stopping point |
| --- | --- |
| [autonomous](autonomous/) | Repeated rightward readers, the loading and return paths, and the `watch_head.py` replay |
| [cross-control](cross-control/) | Merging the two shuttle choices onto a common return path, plus funnel gate searches and replays |
| [forward](forward/) | State and transition searches and the two-register construction in `ready15` |
| [reversible](reversible/) | Branches, factor encodings and which transformations can occur on a single physical orbit |
| [sections](sections/) | Repeated four-bit reversible operations, their program table and a partial Lean proof |
| [stationary](stationary/) | Stationary register operations, the QuickLibrary modules and longer alarm searches |
| [simulator](simulator/) | The reference encoders have been integrated in [storage_reference.py](../tests/storage_reference.py) |

The six demos from [observe.mjs](../docs/observe.mjs) and
[mixer.mjs](../docs/mixer.mjs) are now in the circuit catalog and
offline bundle. The [seed generator](../paper/observe-data.py)
builds their data. The site tests compare each displayed sample
with a separate encoder and a native Rule 30 replay.

## Four-bit replay

The numerical check in [sections](sections/) covered all 32,768 program
keys and 16 inputs per key. It checks 512 steps and restoration of the
program cells. The operations have a fixed order of dependency among
the four bits. The Lean proof is incomplete. Its last run reported
unsolved goals in `CompassFourProgram.lean` at line 55.

From the repository root, the standalone check against the saved
candidate table is

```sh
cd wip/sections
g++ -std=c++20 -O3 -march=native checkallfour.cpp -o /tmp/checkallfour
/tmp/checkallfour < tf8
```

None of these drafts establishes Turing universality.
