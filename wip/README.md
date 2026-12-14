# Unfinished Rule 30 research

The [December checkpoint](https://github.com/skryl/rule30/tree/63fe4bd/wip)
preserved six research workspaces and a simulator draft. The files still
under `wip/` are outside the main Lean build. Some searches assume the
original scratch directories or generated inputs. Follow the links below
for the results that have moved into the main library and theorem audit.

| Directory | Research and verified results |
| --- | --- |
| [autonomous](autonomous/) | [Zero tests](../WATCH_HEAD_ZERO.md), [recurring carry scans](../WATCH_HEAD_CONTACT.md) and reader searches |
| [cross-control](cross-control/) | [Merging the shuttle choices](../QUAD_SHUTTLE_JOIN.md) and [a 368-tick selector](../QUAD_FUNNEL.md) |
| [forward](forward/) | [Two writable outputs](../DUAL.md) and [repeated gates on a growing array](../FORWARD_ARRAY.md) |
| [reversible](reversible/) | [Register actions on return](../TRANSIT_FACTORS.md) and [optimal four-cell programs](../TRANSIT_RETURN.md) |
| [sections](sections/) | [All 32,768 four-bit programs](../COMPASS_FOUR.md), a proof of repeatability and the matching upper bound |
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
