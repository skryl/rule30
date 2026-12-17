# Two forward cursors for every fixed Bell table

Choose any marked cyclic tag table and any fixed Bell payload. On
**every input**, two forward cursors on the same unedited [Bell](../overview/README.md)
diagram can find all marked instructions. The alarm sample is always
**one ordinary Rule 30 cell on ray 9**. Each sample is delivered seven
or twenty-one ticks after its qualified strobe. It is the result of the
same physical NOR used by Bell.

The table and payload fix the finite control. It needs no measurement
of the patch width, tape length, tap number, time, or distance between
cursors. The controller can compare new blank runs with its previous
records. It never moves a temporal cursor backward, and it never tests
whether two temporal cursors coincide. The auxiliary cursor scans the
initial input once. Then it advances exactly six record intervals for
each appended bit.

This is an external way to select the signal. The two cursors may be
arbitrarily far apart and comparing blank runs requires unbounded
spatial access. The receiver also knows the fixed table, even for
the installation with a copy of the table in the patch. The ordinary
gate continues to have pulses between recognized samples. A local
alarm that needs no such selection remains open.

## The read and the gate

A strobe is 32 ticks. At strobe $t$ a ray $r$ means the physical cell
$32t+r$. A record is a new longest run of zeros starting at ray $-3$
and going left up to the first one. At the start of a scan take the
first row as a record. Keep the colour on rays 7 through 11.

A digit begins at a record whose colour changes by $+1$ or $-1$
modulo 13 at the next record. The [Bell record proof](../../../Rule30/CompassBellHalfRecord.lean)
gives this criterion on the original input. A main cursor rests on
the **second record** of such a pair. It starts at strobe 1. To pop
a bit it reads fresh records until the next qualifying pair. This
delivers the surviving suffix in exactly the same representation.
It also tells whether that suffix is empty.

Why read the gate on the later record? Write $u_j=64^j$, where $j$
is the instruction index in the proof. The second record comes $u_j$
strobes after the launch. On the upper rays the Rule 30 period is 26
ticks. Since $u_j$ is alternately $+1$ and $-1$ modulo 13, the original
display returns after another 20 ticks on even instructions and 6 ticks
on odd ones. Read emptiness at ray 2 and the head at ray 15. One tick
later the gate at ray 9 gives the marked bit. The next qualified main
cursor position is at least 64 strobes away.

## The auxiliary cursor

The second cursor starts at the same position. Pop without executing
the appendants until the display says empty. This initializes the
end slot. The controller remembers both slots modulo the table size
and their parities.

For payload $z$ let $c=13+26z$ and let $C$ be the smallest power of
two strictly greater than $c$. At end address $k$ the delayed terminal
clock is $(c+1)u_k$. A fixed number of extra records brings it to
$H=C u_k$. For example with zero payload this takes just one record,
from $14u_k$ to $16u_k$. From a power of two every new record doubles
the clock. Six record intervals therefore advance it from $H$ to
$64H$, exactly the position for the next end slot. No end address or
power of two is calculated during the scan.

## Writing an appendant

Use the current table entry only when the measured head bit is one.
After the pop, append its bits in order. For one appended bit let $a$
be its [Bell charge](../../../Rule30/CompassBellCode.lean) at the end slot.
Let $e=0$ for an empty survivor and $e=a+13$ otherwise. The controller
has the following constants for this operation.

$$
D=64\cdot63C,\qquad M=64(63c-a)-e,\qquad 0<M<D.
$$

For every $D$ auxiliary strobes, advance the main cursor during the
first $M$ and hold it during the rest. Stop at the sixth new auxiliary
record. Advance the end slot and clear the empty-survivor flag.
If the appendant has no bits both cursors already have their new
positions after the pop.

The six intervals total $63H=D u_{k-1}$ strobes because the end slot
is positive whenever an instruction pops. This is an exact number
of cycles. The main cursor therefore advances $M u_{k-1}$ strobes.
The [rate proof](../../../Rule30/CompassBellDuetRate.lean) identifies this
with Bell's full write time, including the preview correction in
the previous digit. The same argument holds for every successive bit
and every instruction, with no execution or memory bound.

## A physical replay

With rules `1`, empty, empty, empty, mark 1, and initial tape `1`, a
newly written one activates the gate. These are the zero-payload
readings. Times and positions are recorded for verification.

| Instruction | Main strobe | Auxiliary strobe | Gate tick | Gate site | Output |
|---|---:|---:|---:|---:|---|
| 0 | 1 | 217 | 53 | 62 | 0 |
| 1 | 52,313 | 64,729 | 1,674,023 | 1,674,032 | 1 |
| Empty | 56,537 | 64,729 | 1,809,205 | 1,809,214 | 0 |

```sh
python3 -m unittest discover -s tests -p test_compass_bell_duet.py
python3 -m research compass_bell_duet --raw
python3 -m research compass_bell_duet --packed --bound 9
```

The compact raw replay checks both cursors' sampled cells against one
native Rule 30 evolution, including the intervening blank comparisons.
The arithmetic replay compared 111,578 visits against source execution
over five tables, inputs through length nine and both payload choices,
with at most twelve visits per case. In the packed example the written
one fires at tick 232,138,300,199. Use arithmetic replay for large
patches or long runs.

## Proof

[Phase](../../../Rule30/CompassBellDuetPhase.lean) and [Pop](../../../Rule30/CompassBellDuetPop.lean)
verify the literal gate and the surviving suffix.
[End](../../../Rule30/CompassBellDuetEnd.lean), [Rate](../../../Rule30/CompassBellDuetRate.lean)
and [Write](../../../Rule30/CompassBellDuetWrite.lean) verify the repeated
append operations. [Run](../../../Rule30/CompassBellDuetRun.lean) proves the
invariant with the source and the exact alarm equivalence for arbitrary
fixed tables and payloads. [Visit](../../../Rule30/CompassBellDuetVisit.lean)
tracks the two physical cursors on the same orbit and proves the
single-cell test at each sampled instruction.
