# A natural DECJZ at the stationary origin after a transfer

Fix n>0 and one of two prefixes of an arbitrary finite two-counter
table. The selected register starts at n+x and the other at y,
with x and y unrestricted.

| Prefix | Instruction sequence before the test | Registers at the test |
|---|---|---|
| Drain | n successful DECJZ instructions returning to the same label | (x,y) |
| Transfer | n successful DECJZ instructions, each followed by an INC of the other register | (x,y+n) |

Either X or Y may be selected. The zero exit can enter arbitrary
subsequent code. The machine uses the [stored-table interpreter](../counter_stored/README.md)
throughout. There are two placements of the same finite seed.

1. **Direct.** The next DECJZ actually writes at physical site 0.
   Its value is 1 exactly for x=0. This is the bit used to select
   the continuation. Replacing that one cell at that tick sends
   the same walker along the corresponding branch, with no reset.
   On a transfer, forcing the nonzero exit also reaches the next
   INC and returns to the testing label with (x−1,y+n+1), using
   saturating subtraction.
2. **Delayed copy.** The same decision is received at site 0
   after the gate write and strictly before the next instruction.
   The complete active suffix agrees with the earlier pre-write
   row one tick before reception and with its post-write row at
   reception. A gate intervention at the original write flips
   the delayed raw bit. Every earlier sample at and to the right
   of the detector remains unchanged.

**The timing and translation are identical for every split of the
same initial total** within a mode, for fixed table, starting PC
and n. The gate responds naturally on each of those inputs. The
earlier instruction dates need not coincide. The active register
must initially contain at least n units, so the desired prefix
exists. The encoder has no need to run any of the instructions.

## Raw detectors and limits

The bit at 0 is a fixed physical zero test at the designated tick.
It may be high earlier. There is also a stationary word depending
only on the chosen pivot depth D. Look for the D+1 cells of a
single marker after ⌈D/2⌉ ticks in the right-moving frame, from
ray −D through ray 0. The first and last cells are high. This
whole word **cannot occur at any earlier tick**, because its last
cell lies at the advancing right edge at the test. At the selected
tick it occurs exactly when x=0. Both placements have this property.

The guard length grows with D. A positive input may produce a hit
after the selected deadline. The exact all-time alarm for arbitrary
later halts remains the separate external [walker](../counter_walker/README.md),
which makes nonlocal measurements and uses transient unbounded
computation. The late stationary decision gives no universal fixed
halt word. Its direct input family deliberately identifies a
particular prefix. The raw detector time and the upper-level
interpreter serve different roles.

## How the split cancels

Let M=n+x+y. At a visit write A for the selected amount, j for
the pivot index, D for the corresponding marker depth and B=2ʲ⁺¹
for its upper-suffix period. The pre-write marker gap is either
2A or 2A+1. If S is the **absolute post-write marker phase** and
H is the [packed header](../counter_table/README.md), then

```text
S + A = B H + ⌈D/2⌉
```

At launch, the absolute pre-write phase plus the initial amount is
a constant C fixed by table, initial PC and M. Subtracting it gives
the relative date of the target test.

```text
T = B H + ⌈D/2⌉ + n − C
```

The testing PC is the original PC. The total at that visit is
M−n for a drain or M for a transfer. Thus H is fixed across the
input splits. The pivot index rises by two per instruction when
the label count is odd or when 2M+4 fits in the packed bit capacity.
An unreachable HALT gives an odd-size presentation of every finite
table. The initial shift left by T−D puts the live gate at the origin.

For the delayed mode replace BH by 4B⁴. The difference is a whole
number of periods. The width bounds place this second date strictly
between the original test and the next visit. This argument even
works for other instruction sequences satisfying the same pivot
index and amount change, without requiring a particular PC or
total at the target. The [rightmost difference](../../../Rule30/Front.lean)
from an edit reaches the detector exactly at this second date.

## Replay

```sh
lake build Rule30.CompassGrowthCounterCompareGuard
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_compare.py'
python3 -m research compass_growth_counter_compare 1 1 1
python3 -m research compass_growth_counter_compare 1 2 0
python3 -m research compass_growth_counter_compare 1 2 0 --echo
python3 -m research compass_growth_counter_compare 2 2 0 --drain
```

The first two examples both transfer one unit and test X at tick
4853011008772761649158, with the same shift 4853011008772761649115.
The INC visits differ by two ticks. At the target test (1,1)
has become (0,2) and the three-site neighborhood 011 writes 1.
Input (2,0) has become (1,1) and 000 writes 0. With the second
placement, the delayed arrival is at tick 18889361952862427873286.

Python executes the earlier gates with the stored-table observer,
checks the complete detector trace from the first possible contact
to the target and separately replays the physical update at the
origin. It verifies the opposite successor after a gate edit.
The large fresh calibration after the edit is covered by Lean.
Marker computations are exponential in the index, so small loop
counts are appropriate for the replay. The Python checker expects
an already stable presentation. The Lean padding lemmas cover
arbitrary tables, including even label counts.

The common namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare`.

| Theorem | Guarantee |
|---|---|
| [packed, Valid.between and Valid.wait](../../../Rule30/CompassGrowthCounterCompareTime.lean) | Marker phase identity, interior timing and whole-period wait |
| [Valid.before, after, decision and causal](../../../Rule30/CompassGrowthCounterCompareEcho.lean) | Raw suffix equality, natural zero result and gate edit |
| [Direct.timing and position](../../../Rule30/CompassGrowthCounterCompareDirect.lean) | Split-independent date and actual stationary write |
| [Direct.command and selected](../../../Rule30/CompassGrowthCounterCompareSwitch.lean) | Live control decision and all subsequent observations |
| [drain and transfer](../../../Rule30/CompassGrowthCounterCompareLoop.lean) | Both concrete prefixes, both register orientations |
| [Result.reading, reach, resume and Pad.transfer](../../../Rule30/CompassGrowthCounterCompareControl.lean) | Both placements, second control step and arbitrary tables |
| [independent, equivalent, drain_input and transfer_input](../../../Rule30/CompassGrowthCounterCompareInput.lean) | Uniform encoder, same layout and gated halt equivalence |
| [Direct.guarded and Valid.guarded](../../../Rule30/CompassGrowthCounterCompareGuard.lean) | No earlier raw pattern hit and exact natural zero hit at the test |
