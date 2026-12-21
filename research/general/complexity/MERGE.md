# Every pair of transitions on five states

An instruction can read a chosen bit and apply **any one of 3,125
state maps when it is zero and any one of 3,125 maps when it is one**.
The two maps may each lose information. One can be the identity and
the other a reset to a fixed state. Every initial site is a constant
or an unsigned copy of one source bit.

[Lean proves the result for arbitrary instruction lists](../../../Rule30/ComplexityJoinBoard.lean).
Each instruction specifies an input name and two complete five-entry
tables. All states use the same name at that instruction. A later
instruction can use a different bit or reread an earlier one. At the end
of the program one ordinary cell reports whether the state is 2. The
initial state is also 2. Arbitrary acceptance subsets can be tested by
appending a fixed map that sends exactly those states to 2.

The row size and elapsed time grow linearly with the number of instructions.
This improves the instruction set. The [NC¹ result](UNIFORM.md) already
uses permutations on five states. Moving beyond fixed-width programs
requires a further idea.

## One pin, two possible ranks

The new fields share the five-marker format of the
[passive processor](../../bobbin/logic_return/Prime.md). Number the cells
in a field from zero, starting at its eastern end. The columns give the
destinations of the states in order 0,1,2,3,4.

| Field | Pin | Low map | High map | Cells | Ticks |
| --- | ---: | --- | --- | ---: | ---: |
| X | 6,555 | 12403 | 12430 | 9,586 | 6,780 |
| L | 4,485 | 42021 | 34021 | 7,350 | 5,196 |
| H | 5,913 | 42031 | 43301 | 11,914 | 8,424 |

A map has rank r if its list contains r distinct destinations. X always
has rank five. L merges states 1 and 3 when low. H merges states 1 and
2 when high. Their opposite settings are permutations. The [field
proofs](../../../Rule30/ComplexityJoin.lean) check both the returns and
the single differing cell. In particular the merged and unmerged
branches take exactly the same number of ticks for every entering state.

## Six small programs suffice

The following words implement a generator on just one assignment.
The other assignment leaves all five states unchanged. Each X, L or
H uses a copy of the same uncomplemented input. A digit fixes an X
instruction to that value.

| Generator | Apply only on zero | Apply only on one |
| --- | --- | --- |
| 02134 | `10X11011` | `00X00` |
| 10423 | `001X101X0XXX` | `XX0X0` |
| 10322 | `001X1XL01XX` | `001H0001H0` |

The first two generate the permutations. The third redirects two
labels to the same destination. One can build any function f by
assigning the images of the states in order. If f(i) is new, exchange
the current location of i with f(i). If it is already in use, redirect
the location of i to f(i), preserving all the other locations.
[This construction](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPairFiveCompile.lean)
maintains the invariant that every as-yet unassigned state has a
distinct location.

[The compiler](../../../Rule30/ComplexityJoinMap.lean) does this once
using the low column for the first map, then once with the high column
for the other. At each assignment one half is the identity. This
explains all 9,765,625 pairs without storing a table that size.

## From a script to an ordinary bit

Start with the same 36-cell header as X. Lay out the fields directly,
working west. There is no inverse evolution of previous instructions.
The [wiring theorem](../../../Rule30/ComplexityJoinFlow.lean) establishes
the input restriction for arbitrary sequences. If the fields occupy
W cells and take D ticks in total, the answer is at

    time 12 + D,     site (12 + D) − 35 − W.

The two exteriors are blank and the output position and time are
independent of the assignment. [The linear bound](../../../Rule30/ComplexityJoinCost.lean)
allows 6,840 fields per instruction in the direct constructive proof.
The [executable compiler](merge.py) searches the same six programs for
the shortest time for each side separately. Exhaustive enumeration of
both 3,125-entry libraries bounds the combined length by 276 fields,
with at most 2,650,760 cells and 1,874,808 ticks per instruction. The
smaller constants are computational checks.

## Reproduce

```sh
make orbit_fast
python3 -m research.general.complexity.merge 01234 10322
python3 -m research.general.complexity.merge 00000 44444 --size
python3 -m unittest tests.python.general.test_complexity_merge
lake build Rule30.ComplexityJoinCost
```

The first example returns state 2 when low and 3 when high. In the
AVX-512 replay the raw bit at tick 71,100 and site −29,451 is 1 and
0 respectively. The tests also check all the low and high maps
independently, the open ends of the two new fields, and a program
that reads two different source bits on one run.

## Stationary acceptance

[Receiver.recognize](../../../Rule30/ComplexityJoinAlarm.lean)
takes any finite five-state branching program, with a choice of
any two transition tables per instruction and any set of accepting
labels. It prepares a single row between a checkerboard on the
left and zeros on the right. The fixed word `010100011111001`
appears at sites 0 through 14 if and only if the final state is
accepting. A rejection stays silent at every tick. Only constants
and unmodified copies of the input bits are installed.

An appended transition maps accepting labels to 3 and the rest to 2.
Each command contributes a fixed charge, independent of its input
and of the state it sees. A short padding sequence brings the total
charge including the header to 20 times an integer E. The final
label chooses between two arrival times. A true answer first appears
at tick 65,422 + 672E, 48 ticks before the cutoff. A false answer
would arrive 168 ticks later on a blank background. By that time
the [guard](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCappedWord.lean)
has permanently forced the first detector site high. The word needs
a zero there. Both the initial patch size and the cutoff time have
linear upper bounds in the number of instructions.

For the [one-pass reachability test](MIX.md), the live labels are
already 3 and 2. The same guard works without any final remapping.
The [replay](merge_alarm.py) also has a small example. Use the fixed
command 0 and then two L commands controlled by the same input bit.
Both paths visit labels 2, 4 and 1. Only the last label differs.

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research.general.complexity.merge_alarm
python3 -m unittest tests.python.general.test_complexity_merge_alarm
lake build Rule30.ComplexityJoinAlarm
~~~
