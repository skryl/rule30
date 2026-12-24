# A limit on regenerating Reload gates

Can a [Reload](CyclerTwinPulseReload.md) continuation supply another copy
of itself by changing the spelling of the pending program? There is an
obstruction even if different spellings need agree only by sweep four of
the five-sweep gate.

A frame consists of a pending word $U$ of high labels, followed by $4m$
copies of label 3, with rear phase $(1+m)\bmod 5$. Write $T(U,m)$ for
the total number of labels 3 after four sweeps of the original five-rule
queue. Use $|U|$ for the number of high labels in $U$.

## A bound independent of the incoming register

For every $U$ and $m$,

$$
T(U,m) \leq 2|U|.
$$

All $4m$ trailing labels 3 disappear on the first sweep. They leave
only a phase change. For each remaining original label, follow its
descendants through four sweeps. Whatever the entering phase of its
group on each sweep, at most two descendants can have label 3 on
the fourth. This local bound uses a finite kernel check. The extension
to arbitrary words uses concatenation of phase histories, including
the phase changes caused by earlier groups.

## A gate has a measurable cost before it releases

Let the two candidate counts be $x$ and $y$, and let the pending
program after the gate be $V$. For a valid incoming count $n$, the
[Lean proof](../../../Rule30/BobbinLogicReturnCyclerTwinPulseCapacity.lean)
computes the exact number of labels 3 on the fourth sweep.

| $n$ modulo five | $T(\operatorname{gate}((x,y),V),n)$ |
| --- | --- |
| 0 | $5|V| + 6x + 10y$ |
| 3 | $5|V| + 10x + 11y$ |

Each encoded letter contributes five such labels. Both operand fields
have a cost, including the operand the subsequent sweep discards.

Suppose $U$ with any train can match a gate with any valid incoming
count after zero to four sweeps. Determinism gives equality by sweep
four, so the number of labels 3 agrees. In fact the numerical inequality
$T(U,m)\geq T(\operatorname{gate}((x,y),V),n)$ alone implies

$$
5|V| + 6x + 10y \leq 2|U|.
$$

Even with this weaker matching test, $r$ successive returns from a
program $U$ to a residual program $W$ require
$5^r|W|\leq 2^r|U|$. A nonempty cycle is possible only with empty
program words and zero operands. The train may be chosen afresh on
every edge of this bound.

This excludes recycling the specific gate through these early
coincidences. An alternative code that first agrees after release, a
different gate, or persistent active storage outside the frame lies
outside the bound. No conclusion follows about universality of the
source or Rule 30.

## Independent checks

The [tests](../../../tests/python/bobbin/test_bobbin_logic_return_cycler_twin_pulse_capacity.py)
enumerate all 3,125 original-label and entrance-phase cases directly
from the binary appendants. The entrance phases model arbitrary
surroundings of a group. The separate checks of whole frames and gate
prices replay ordinary queues with no interventions.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_pulse_capacity
~~~
