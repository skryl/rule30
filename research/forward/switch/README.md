# Two writes and a changing choice on the next visit

A control bit A addresses either B or C. Its chosen record toggles.
**The new value chooses which of two higher records D and E to
toggle.** The unselected record is unchanged at each write. The
same B and C values then reappear for a second sweep. That sweep
writes and reads the other record while preserving the first result
at the second write.

The written B is present at the next load and drives an additional
choice between D and E on that visit. This choice reverses at every
return, forever. Reversing only B on a comparison copy reverses all
later choices of this transfer.

One 38-cell patch has such operations arbitrarily far out. A finite
compiler can also set five independent bits per station. It can
select any two consecutive first-sweep destinations for each station.
Those two choices recur every four visits.

[Physical theorem](../../../Rule30/ForwardSwitch.lean) ·
[Single-site edits](../../../Rule30/ForwardSwitchGate.lean) ·
[Following visit](../../../Rule30/ForwardSwitchEcho.lean) ·
[Full memory](../../../Rule30/ForwardSwitchMemory.lean) ·
[Replay](forward_switch.py)

## A short run in full

At tick t read ray j at physical site t−j. Use the initial row
`0x4b239e3d1e1` with ray zero as the low bit and blank exteriors.
The first five records A through E occupy rays 39 through 43.
Each visit starts after a multiple of 262,144 ticks.

| Visit | ABC +158 | BC +1364 | DE +1364 → +1484 | BC +1596 | BC +1696 | ABC +1742 |
| ---: | --- | --- | --- | --- | --- | --- |
| 0 | 111 | 01 | 00 → 10 | 01 | 00 | 000 |
| 1 | 000 | 01 | 10 → 11 | 01 | 11 | 110 |
| 2 | 110 | 00 | 01 → 11 | 00 | 01 | 001 |
| 3 | 001 | 00 | 11 → 01 | 00 | 10 | 111 |
| 4 | 111 | 01 | 01 → 11 | 01 | 00 | 000 |

On visit zero A is high. The first sweep changes B to zero, keeping
C high. B's new zero selects D. The second sweep loads the same 01,
changes C to zero and leaves B alone. At +1718 the change in D from
+1696 is the new C. On visit one the first sweep changes C instead,
and the new value 1 selects E.

There is a second transfer on the same orbit. It uses B from the
previous visit, at two additional fixed offsets.

| Visit | B at load | DE +389 → +629 | Destination | B after both writes |
| ---: | --- | --- | --- | ---: |
| 0 | 1 | 00 → 01 | E | 0 |
| 1 | 0 | 00 → 10 | D | 1 |
| 2 | 1 | 11 → 10 | E | 0 |
| 3 | 0 | 11 → 01 | D | 1 |
| 4 | 1 | 01 → 00 | E | 0 |

Here the second transfer falls before the two sweeps on each visit.
In the general theorem its dates can overlap the sweeps. Each
specified relation is between ordinary samples of a single run.
The small example uses separately searched dates.

## What is proved at every distance

Use the [return levels](../balance/README.md) with a free second bit.
The lower prefix returns every P ticks. From the first changed ray
onward, take the five adjacent raw bits A, B, C, D and E. Fix the
phase of the arriving pulse and the three-bit return map at contact.
The [dates](../../../Rule30/ForwardSwitchPlans.lean) depend only on these
parameters. All signs below are constant for the station.

1. Load a, b, c. If a is 1 toggle B. Otherwise toggle C.
2. Read the freshly written bit. Its value chooses D or E to toggle,
   with a fixed assignment of the two destinations. One tick after
   this operation the next physical cell reads D OR E.
3. Load exactly the written pair B and C again. A supplies the
   opposite address up to a fixed sign. Toggle the addressed partner
   and preserve the first write. Both records now have the opposite
   of their starting values.
4. The second newly written bit controls a toggle of D, up to a fixed
   sign. B keeps its value at this readout.
5. Finish with a correction to C. The three final values are exactly
   the three loaded at the next visit.

Writing XOR as ⊕, the [return rule](../../../Rule30/ForwardSwitchCycle.lean)
has two fixed bits r, z and the gap class μ from the balance theorem.

```text
A′ = NOT a
B′ = NOT b
C′ = c ⊕ z ⊕ (r AND b) ⊕ ((r ⊕ μ) AND a)
```

The pair of sweeps writes B once per visit. C can change again
between the second write and the finish. After two visits A and B
return and C changes by μ. After four all three return.

The [additional transfer](../../../Rule30/ForwardSwitchEcho.lean) uses a
physical B equal to the load's B up to a fixed sign. It leaves one
of D and E alone and toggles the other, selected by B. This is
the operation whose choice reverses on every visit. The first
sweep's own choice can have a different pattern.

## Independent inputs and persistence

The [compiler](../../../Rule30/ForwardSwitchBank.lean) sets A, B, C at first
load and D, E at first write. All 32 combinations are possible.
To program the first two destinations, start with A high. Set B
for the first choice. The next A is low, so set C to give the
requested second choice after its known correction. D and E are
still arbitrary. Each later station is added beyond the previous
one and leaves all earlier raw trajectories unchanged.

Two diagnostic experiments distinguish the use of the written data
from a fixed timetable.

* At the first write, flip only the just-written record. The choice
  between D and E reverses. Flipping only the unselected partner
  leaves that choice intact. Both records, including any edit, are
  loaded again for the second sweep.
* At the second write, flip only B. Every later additional transfer
  chooses the opposite destination. The old D and E values on the
  two comparison runs may differ.

No edits are used in the autonomous execution. The proof also
tracks the **entire suffix**, including all higher records. At
any fixed observation phase a single permutation advances it by
one period. The inverse recovers the old suffix. Both directions
preserve agreement on every finite prefix, so decoding n bits
requires only the corresponding n bits and the fixed driving prefix.

## Limits and replay

The first three bits repeat after at most four visits. There is no
general mechanism here for the higher records to change lower
instructions. D and E can change between the stated operations,
and the inverse decoder is a mathematical description. The machine
has no demonstrated autonomous way to decode and reuse an arbitrary
higher record. Universality remains open.

```sh
lake build Rule30.ForwardSwitch
make orbit_fast
python3 -m research forward_switch --choices DE --native
python3 -m research forward_switch --far 0 --mode 7 --choices ED --native
python3 -m unittest discover -s tests -p test_forward_switch.py
g++ -std=c++17 -O3 -march=native tests/native/forward_switch_replay.cpp -o /tmp/switch
/tmp/switch
```

Python regenerates the dates of all 512 cases. The independent C++
runner takes the dates from Lean and replays all 32 inputs under both
controller seeds. It also checks 1,600 visits at ten short-period
stations. The native Python option checks the first visit and local
edits in physical coordinates. Long-distance replay assumes the
specified contact mode and covers the local operation. The infinite
proof handles all modes without simulating an astronomical period.
