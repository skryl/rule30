# Testing both sides of the stopped register

The [candidate checker](bobbin_logic_return_cycler_twin_sync.py)
uses one take control to look for all three pops and all six pushes
of the stopped state in [five-rule Twin](CyclerTwin.md). It also
rejects incompatible edge fragments even when the remaining words
are unknown. No passing cycle is known. The stopped cycle alone
would still leave the active Turing instructions and the Rule 30
realization to be supplied.

## The same width at every cut

Write t for the total number of matching passive labels hidden by
the two control words around the first register on the take. The
[budget](CyclerTwinBudget.md) forces 0 ≤ t ≤ 8. For a stopped head
reading blank, the three pushes must emit a combined run of
t+1, t+26 and t+51 zero labels, respectively, counted across the cut.
The stopped head reading high uses **the same take** but deposits one
more label in each case.

The outgoing phases at the first register are fixed. Read the
head front backward from that cut. To invert a sweep, subtract its
input word's count of threes from the outgoing phase modulo five,
then use that recovered incoming phase for the ordinary sweep.
This yields a suffix of the next front. Read the other side forward
from the same phases, inserting the active staircase and shifting
the rest by twice the incoming digit. This gives a prefix of the
next remainder.

Count the zero labels adjacent to the cut. Each count is a lower
bound until a nonzero label has appeared on its side. With both
sides exposed their sum fixes t exactly. Intersect the possibilities
on all three digits and require the visible remainders on each side
to agree wherever they overlap.

## Recovering a candidate successor

Input the three normalized take fields at cursor four. Their exit
phases are 4, 4 and 0. For each east digit s, run the take front
without trailing zero labels and trim the resulting active staircase.
The resulting endpoint and the shift of the remaining word at zero
select a possible suffix of length 0 through 6. The complete head
front must have shift zero.

Run the entire take at eastern populations s and 25+s. Compare the
two normalized head outputs. The second must differ from the first
by a single added zero. Split at the last possible location for
this insertion to produce a candidate head middle and last control.
The heads obtained from s = 0 and s = 1 must agree. The high case
s = 2 supplies the other head. The program checks the two widths
on all pushes and replays the [original four-corner
test](bobbin_logic_return_cycler_twin.py) for all nine transitions
on the literal controls. This is a search procedure. The Python
tests include a successful isolated take with a prescribed successor.

## Reproduction

Run the first two examples on fragments and the third on the
three fields of a take. The first fragment already forces 625
matching labels on digit two, exceeding the budget. Digits in
these commands denote the residues of **highs** in the binary
source queue.

~~~sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_sync 1302413 ''
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_sync '' 024 --high
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_sync 2323434 '' ''
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_sync
~~~

## Lean

[Front.bothHeads](../../../Rule30/BobbinLogicReturnCyclerTwinRecover.lean)
recovers the head profiles from a common take.
[Front.synchronized](../../../Rule30/BobbinLogicReturnCyclerTwinSync.lean)
proves that any table passing the original Twin criterion must pass
the common width and remainder tests computed from that take.
This necessary condition leaves the search for the take open.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinSync
~~~
