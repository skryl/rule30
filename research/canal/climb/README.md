# Three fresh Canal links every sixteen ticks

A finite Rule 30 patch can build **3n** successive links for any chosen
n. Each link adds 41 sites to a continuous clock medium. The original
moving row to the east continues to evolve throughout. Both facts
hold for every eastern row, including a moving Queue computation.

Begin with phase zero through site 0. For n = 3 the patch uses
414 sites. Every 16 ticks the same 93-bit pattern appears three
stations farther east.

| Tick | Last intact station | First completion since the previous row |
| ---: | ---: | --- |
| 0 | 0 | — |
| 3 | 41 | 1 |
| 8 | 82 | 2 |
| 15 | 123 | 3 |
| 16 | 123 | Same pattern as at tick 0 |
| 19, 24, 31 | 164, 205, 246 | 4, 5, 6 |
| 35, 40, 47 | 287, 328, 369 | 7, 8, 9 |
| 48 | 369 | Same pattern again |

The speed 123/16 is the rate at which prepared cells align. Rule 30
still carries information at most one site per tick. In particular
the next three stations **cannot** receive a fresh decision from
the preceding station in sixteen ticks.

The [patch length proof](../climb_cut/README.md) gives the exact
minimum on zeros and a lower bound for every periodic east.
This schedule cannot run forever on a single such installation.

## Exact interface

At tick zero leave the original row intact from site 107n+94 east.
At every tick t through 16n, every site from 107n+94+t east still
agrees with the original execution. At tick 16n the entire field
through 123n has phase zero there. The next 93 sites hold
`0x1e1352db3117866bfd8a529c`, low bit first. The very next site
is the original moving ray. At each tick before completion there is
no contact at station zero or any station a multiple of 41 to its west.

[Supply](../../../Rule30/CanalClimbSupply.lean) constructs the finite patch.
It uses the two eastern boundary bits at each earlier tick to fit
the western strip. With a blank eastern row, every one of the last m
links starts entirely blank whenever 41m + 93 ≤ 16n. With a general
source the installer needs the chosen duration and the earlier
boundary trace.

## Why the schedule is forced

The result also applies to **any** orbit reaching this terminal
field and header. The installer is only needed to give an example.

1. Given an output bit, the two input bits at its site and one site
   east determine the western input bit. Try all four choices at the
   east end of the output strip. They all force the same shorter
   prefix on the preceding row.
2. [One step](../../../Rule30/CanalClimb.lean) either preserves the station
   or shifts it one link west in reverse time. The Lean kernel checks
   all four proposals by ordinary forward evolution at each of
   [sixteen stages](../../../Rule30/CanalClimbTable.lean).
3. [The cycle](../../../Rule30/CanalClimbCycle.lean) returns to the first
   header 123 sites farther west. Induction gives every earlier
   cycle. [The intervening rows](../../../Rule30/CanalClimbFace.lean)
   have the required western field and a definite wrong bit in
   the very next link. This fixes the completion times exactly.

The earlier [blank-space construction](../../watch_head_canal/extension/README.md)
verified that new links could appear by a prescribed time. This
cycle gives their exact order and a recurring interface with arbitrary
moving data. The receiver still needs a sender that waits for a
genuine computation event for an unbounded time on **one** installation.
A prescribed number of cycles does not provide that mechanism.

```sh
lake build Rule30.CanalClimbSupply
make orbit_fast
python3 -m research canal_climb 3 --east 0x53a88efa5
python3 -m research canal_climb --lean | diff - Rule30/CanalClimbTable.lean
python3 -m unittest discover -s tests -p test_canal_climb.py
```
