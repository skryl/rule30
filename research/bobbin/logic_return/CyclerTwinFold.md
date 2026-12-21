# One mandatory cycle for every proposed five-rule controller

[Twin](CyclerTwin.md) simulates an arbitrary binary Turing table
up to an observation bound. Its stronger, unbounded theorem has a
finite hypothesis called `Turing.passes`. Here is a necessary test
on **a single controller word** for that hypothesis. It applies to
every table, even a table with no returning instructions of its own.

The reason is the simulated stopped state. Its head writes the symbol
under it, moves right, and continues displaying a high. On a blank
it enters a 196-sweep push and a 48-sweep pop. Either an empty eastern
stack or a blank on top returns the machine to the stopped state on
blank. The west stack offers three cases. The same normalized front
word must pass all six combinations.

## What survives across the controller cut

For a front control, record the high labels produced at phase 4.
A label is the residue modulo five of an actual high's command
position. In the next layout, an arbitrary number of population
units can follow the regenerated front. Checking all population
sizes forces an exact description of the possible mismatch.

* Before a passive register the two normalized fronts have the same
  final phase. The only possible discrepancy at phase 4 is trailing
  zeros. Here a zero denotes a high at label zero.
* Before an active register the shorter word can be extended by a
  staircase. Starting at phase p, emit label p+1 and then advance
  p by two modulo five for each unit. The longer word must end at
  the resulting phase.

[Alignment](../../../Rule30/BobbinLogicReturnCyclerTwinAligned.lean)
and [the cut proof](../../../Rule30/BobbinLogicReturnCyclerTwinCut.lean)
compare equal longer layouts with enough repeated units to cover
both fronts. Each first unequal cut position then agrees with a
newly exposed population cell. [Canonical trimming](../../../Rule30/BobbinLogicReturnCyclerTwinTrim.lean)
reads backward from the endpoint, stripping just those cells until
the first mismatch. Two fronts align exactly when both their
remaining words and their remaining endpoint phases agree.

## A test with the intermediate word eliminated

Let F be the normalized head front on stopped blank. For each of the
three western digits, apply its prescribed push history to F and
check every outgoing phase including the extra normalization sweep.
Use the resulting word directly as the input to each eastern pop.
This works because a trailing passive zero survives entry into the
pop as one copy of `303`, which becomes one staircase cell at the
next normalization. Trimming absorbs it. Check the eastern outgoing
phases and compare the trimmed output to trimmed F.
[Front.stopped](../../../Rule30/BobbinLogicReturnCyclerTwinFold.lean)
proves this six-test condition. The same construction with a low
display applies to an instruction that writes blank on blank and
returns to the same state while moving right.

The [25-cell block](../../../Rule30/BobbinLogicReturnCyclerTwinStair.lean)
`(02413)^5` passes through a push at the cut as 625 passive zeros.
Consequently deleting or adding any number of whole such blocks at
the end of F preserves all six tests. [Front.universalCondition](../../../Rule30/BobbinLogicReturnCyclerTwinCanon.lean)
leaves the unbounded core and at most 24 additional staircase cells.
Only the suffix length has been reduced to a finite choice.

## Search result

[Front.mandatory](../../../Rule30/BobbinLogicReturnCyclerTwinStop.lean)
proves, for any table passing the certificate, that the stopped
blank head and its take front have the same initial form
`0^k 2323434`. Each must have a tail meeting two specified phase
histories. The native search below exhausted all literal tails up
to length 23. Thus **both normalized fronts need at least 31 highs**
in this design. The necessary equations have Lean proofs. The
bounded counts here are native search results.

| Stopped phase | Tails matching both first eight phases | Matching both complete histories |
| --- | ---: | ---: |
| Head on western digits 0, 2 | 228,439 | 0 |
| Take on eastern digits 0, 1 | 291,030 | 0 |

```sh
lake build Rule30.BobbinLogicReturnCyclerTwinStop
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_fold
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_fold 2323434
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_search.cpp -o /tmp/twin-stop
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_fold | /tmp/twin-stop 23
```

The [replay](bobbin_logic_return_cycler_twin_fold.py) checks
individual front candidates. A passing front alone would still
need compatible middle and final controls, and the remaining states
and branches. The finite-horizon theorem is unaffected. An unbounded
five-rule construction and the further Rule 30 realization remain open.
