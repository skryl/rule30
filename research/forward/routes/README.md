# Four returning cells and a sampled alarm

At arbitrarily distant stations on one 38-cell patch, four adjacent
cells serve as two pairs of raw records. **All four final values
return at the next load.** The rewritten B decides whether C or D
changes next. Changing just B at a finish reverses every future
destination. A finite bank compiler sets any number of starting
quadruples independently.

[Physical theorem](../../../Rule30/ForwardRoutesPhysical.lean) ·
[Single-cell comparisons](../../../Rule30/ForwardRoutesEdit.lean) ·
[Bank compiler](../../../Rule30/ForwardRoutesBank.lean) ·
[Delayed alarm](../../../Rule30/ForwardRoutes.lean) ·
[Replay](forward_routes.py)

## Example

Start with the finite row `0x33239e3d1e1`. Ray zero is the low bit,
ray j occupies site t−j at tick t, and both exteriors are blank.
Read rays 39 through 42 as A, B, C and D. At visit k add 262,144k
ticks to the dates below. Every entry is an ordinary four-cell
sample on the same Rule 30 orbit.

| Visit | Load at 52 | Route at 224 | Read C | Correct C | Finish |
| ---: | --- | --- | --- | --- | --- |
| 0 | 1001 | 0011 | 0011 at 320 | 0011 at 476 | 0110 at 548 |
| 1 | 0110 | 1111 | 1111 at 252 | 1111 at 320 | 1010 at 602 |
| 2 | 1010 | 0000 | 0001 at 320 | 0001 at 476 | 0100 at 548 |
| 3 | 0100 | 1101 | 1100 at 252 | 1100 at 320 | 1001 at 602 |

At visit zero C toggles. The finish writes B to one and reloads
it alongside the high pair 10 at visit one. That one selects D
and leaves C alone. The alarm reads 1111 at visit one, then once
every four visits. Its first pulse is at tick 262,368. Flip only
ray 40 in the initial row and this sampled test stays silent forever.

## How it works

The [same panels](../switch/README.md) also run two sweeps using
five overlapping sites. At the four-cell load, lower rays return
after a period P and the chosen phase makes A and B invert after P.
The address sign s and read sign r are fixed at the station.

1. At the route let q = B XOR s. Toggle A. If q is high toggle C,
   otherwise toggle D. The next tick XORs the OR of the two resulting
   bits into the fifth site.
2. Read the resulting C into D by XOR, with sign r. This puts
   NOT (old C XOR old D) XOR r in D. Editing only C just before
   this read reverses the output in a separate comparison.
3. Correct C while holding all three other bits.
4. Invert B and correct D while holding A and C. All four answers
   recur at the next load, even after an arbitrary replacement of
   the suffix from B onward at this finish.

Once A is fixed, the even P-tick return is affine triangular on
B, C, D. Thus C's correction target differs from the loaded C by
an affine function of B. D's target differs from the loaded D by
an affine function of B and C. There are 32 possible combinations.
The [verified dates](../../../Rule30/ForwardRoutesPlans.lean) realize all
of them in each phase of all 32 incoming wave classes and both
contact flips. The load and route dates are independent of all four
records. The remaining dates are two alternating schedules. No
sampling choice affects the evolution.

## What the alarm proves

Check for 1111 only at the route dates on these moving rays. The
required load is exactly (0,1,s,NOT s). After two visits A and B
return, after four C also returns, and after eight D also returns.
The [alarm theorem](../../../Rule30/ForwardRoutesAlarm.lean) finds the
period of this target, which is 2, 4 or 8. One can program silence
or any desired pulse phase within that period. For arbitrarily
large delays, two finite initial patches differing only at B give
a first pulse on visit one or complete silence. Flipping only D
suppresses each previously positive sample.

Unscheduled occurrences of 1111 are unconstrained. These results
give a periodic sampled signal, with no universal halting detector
or free feedback from higher records to lower ones.

## Replay

```sh
python3 -m research forward_routes --native
python3 -m research forward_routes --off
python3 -m unittest discover -s tests -p 'test_forward_routes.py'
g++ -std=c++17 -O3 -march=native tests/native/forward_routes_replay.cpp -o /tmp/routes
/tmp/routes
```

The short examples use independently searched dates and complete
returns. The Python tests regenerate every long-distance schedule.
The long-distance native examples replay local windows only. The
Lean proof verifies their tables and proves recurrence at every
visit.
