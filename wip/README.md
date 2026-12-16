# Unfinished Rule 30 research

**Paused on 16 December 2026.** Start with
[GitHub issue #9](https://github.com/skryl/rule30/issues/9) and the
[December 16 checkpoint](2026-12-16/README.md) for the six assignments,
proof status, outstanding drafts and restart commands. The
[agent brief](../HANDOFF.md) and [December 15 checkpoint](checkpoint/README.md)
also preserve earlier work.

## Earlier work

The [December checkpoint](https://github.com/skryl/rule30/tree/63fe4bd/wip)
preserved six research workspaces and a simulator draft. The files still
under `wip/` are outside the main Lean build. Some searches assume the
original scratch directories or generated inputs. Follow the links below
for the results that have moved into the main library and theorem audit.

| Directory | Research and verified results |
| --- | --- |
| [autonomous](autonomous/) | [Carry scans](../WATCH_HEAD_CONTACT.md), [selective writes and readback](../WATCH_HEAD_CHOICE.md) and [distant operands](../WATCH_HEAD_DISPATCH.md) |
| [cross-control](cross-control/) | [Returning shuttle choices](../QUAD_SHUTTLE_JOIN.md), [a 368-tick selector](../QUAD_FUNNEL.md) and [a pulse that crosses a tape](../QUAD_GLIDER.md) |
| [forward](forward/) | [Two writable outputs](../DUAL.md), [repeated gates](../FORWARD_ARRAY.md) and [a growing chain of selections](../FORWARD_CHAIN.md) |
| [reversible](reversible/) | [Register actions on return](../TRANSIT_FACTORS.md), [optimal programs](../TRANSIT_RETURN.md) and [recurring gate inputs](../TRANSIT_FRONT.md) |
| [sections](sections/) | [All 32,768 four-bit programs](../COMPASS_FOUR.md) and [a signed register](../COMPASS_FOUR_SIGNED.md) |
| [stationary](stationary/) | [Gates on two stored bits](../QUICK_LIBRARY.md), [a repeated address selector](../QUICK_LIBRARY_RETURN.md) and longer alarm searches |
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
