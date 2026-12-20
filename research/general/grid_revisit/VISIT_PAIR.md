# Two writable data cells controlled by a returning three-bit command

The [three-bit incrementer](VISIT_THREE.md) runs next to two separately
writable bits B and C. A value generated in B can control a later change
to C. This happens autonomously on one Rule 30 orbit. No instruction is
inserted during a run.

## Layout and timing

At time `t`, ray `r` is physical site `t-r`. Start with the 38 cells of
`Three.compact k`, B on ray 38, C on ray 39 and any further tape on rays
40 and above. The east repeats the same 20-bit word for all inputs. A blank
west is enough. At each hit of the marker on rays 13 through 32, read K
from rays 33, 35, 37 in order from the low bit up. Read B and C directly.
All five live input bits can vary independently.

The marker fires exactly at ticks `98304*j`. It moves at speed +1. Each
K is replaced by K+1 modulo eight after five ticks. The table gives B and
C **at the next marker**, 98,304 ticks after the current one.

| K | New B | New C | Operation on CB |
|---|---|---|---|
| 0 | B | C | Hold |
| 1 | ¬B | C | Toggle low bit |
| 2 | B | C | Hold |
| 3 | ¬B | C XOR B | Increment modulo four |
| 4, 5 | B | ¬C | Toggle high bit |
| 6 | ¬B | ¬C | Complement both |
| 7 | B | C XOR B | Toggle high bit if low |

For example, from K=6 and CB=01 the next two pairs are 10, 10. If one
inverts only the generated B at tick 98,304, the last pair becomes 01.
This edit is a diagnostic run. The unedited trajectory already uses B as
control. At any marker replacing only the three command cells leaves both
data cells intact and selects the later sequence starting at that command.

## Replay

Build `orbit_fast` first for the full intervals. The runner searches for
the raw marker on every tick in the requested interval. Each line includes
the extra western cell D at ray 40 and its immediate update
`D ^= B OR C`. That one-tick update is separate from the complete return
in the table.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_pair --start 6 --b 1 --c 0
python -m research.general.grid_revisit.grid_revisit_visit_pair --start 6 --b 1 --c 0 --flip-b 1
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_pair.py
```

## Proof and limit

* [Lane](../../../Rule30/GridRevisitVisitPairLane.lean),
  [Period](../../../Rule30/GridRevisitVisitPairPeriod.lean) and
  [Reference](../../../Rule30/GridRevisitVisitPairReference.lean) check
  four packed pages of 512 segments. Each lane follows 64 consecutive
  12-tick pulses. The kernel checks the Rule 30 transitions across every
  segment and the links between pages.
* [Run](../../../Rule30/GridRevisitVisitPairRun.lean) derives the physical
  transition for all 32 assignments of K, B and C. The reference orbit
  supplies both B values at each K. A change of the highest bit C persists
  as a single XOR offset throughout the checked prefix.
* [Controller](../../../Rule30/GridRevisitVisitPairController.lean)
  proves repeated execution, causal replacement of B, and redirection
  by K. [Load](../../../Rule30/GridRevisitVisitPairLoad.lean) proves
  initialization with arbitrary western data and recovery of the full
  interface after every event.
* [Memory](../../../Rule30/GridRevisitVisitPairMemory.lean) proves that
  K, B and C repeat after 16 events while the rest of the tape evolves by
  a unitriangular map of unbounded order. From an initially blank western
  suffix, the number of such 16-event turns can be recovered modulo any
  power of two with an external decoder, even after any known delay. The
  last live ray advances by two per tick, providing a witness that these
  western states never repeat.

The commands follow a fixed cyclic order. No higher ray can steer a lower
one in this moving frame. The unbounded western tape and its mathematical
decoder do not yet give a feedback path from this tape to the command
cells, a stationary halt detector, or a universality construction.
