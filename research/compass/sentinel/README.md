# Two forward streams without sensing

For [Seal](../seal/README.md) a proposed history has to pass a stream
comparison, including a check that the two read positions never meet
prematurely. A source compiler removes that last check for **every**
marked cyclic tag table, even on an empty input. The same raw Bell
gate and the same two absolute edge measurements are used.

## Keeping a queue alive

For a source table of size m, encode each bit b as b0. Use the word

```
S = 01 followed by 2m−2 zeros
```

as a circulating sentinel. Start with the encoded input followed by
S. Use 2m rules. Rule 2i appends the encoded source rule i. Every
odd rule appends S. The designated phase doubles. As usual a rule
appends its word only on a one.

At a source step the physical queue represented by the code may have
the form

```
encode(left) ++ S ++ encode(right)
```

The original queue is left ++ right. When left is nonempty the first
pair consumes one source bit. It writes its output behind right and
advances two phases. When left is empty, processing S takes exactly
one program cycle, leaves the phase unchanged and moves S to the
back. Only odd phases can read S's one, so its passage is silent.
An empty original queue produces silent cycles forever. In all cases
the compiled queue is nonempty even partway through a pair or a cycle.

[Move](../../../Rule30/CompassSentinelMove.lean) proves the invariant across
every such segment, including intermediate states. [Simulation](../../../Rule30/CompassSentinelSimulation.lean)
proves both directions of marked reachability and nonemptiness at every
compiled step.

## Checking one row

Keep Seal's original decoder for the initial program and tape z, its
candidate consumed prefix u and remaining tape v, and the same exact
repacking check. Denote by F(u) the concatenation of the appendants
selected by the bits of u as the phase advances. The entire history
condition reduces to

```
u ++ v = z ++ F(u)
```

A reader compares these streams from their first bits, testing for
simultaneous exhaustion. For a fixed table the emitting side keeps
only a phase and a position within a bounded appendant. There is no
test for whether its position agrees with the other stream's
position. The reader needs separate forward accesses to u.

[Compare](../../../Rule30/CompassSentinelCompare.lean) proves the equivalence.
An equality on a nonempty starting queue forces the first consumed
bit. Cancelling that bit produces the same equation for the next
queue. Nonemptiness at every step justifies induction. Without the
compiler the argument fails on empty queues. For the original empty
input and rule 11, the unguarded equality accepts the spurious
candidate u = 1 and v = 1.

[Observer](../../../Rule30/CompassSentinelObserver.lean) proves that the same
row test on the compiled Bell input reports a high gate at some tick
if and only if the original source visits its mark. [Schedule](../../../Rule30/CompassSentinelSchedule.lean)
gives a recognized command at every compiled step, arbitrarily far in
time.

The finite-control observation here concerns only **the comparison
once the strings are available**, for a fixed table. Obtaining them
from an ordinary Rule 30 row still uses unbounded absolute edge
measurements and arithmetic. The check is external. The result
supplies no fixed local halt pattern.

## Replaying the check

The Python replay uses Bell's proved edge motion and periodic upper
ray. It simulates short light cones. On the default four-rule example
the second source command begins after two data pops and eight
sentinel pops. The large argument below is its gate tick.

```sh
lake build Rule30.CompassSentinelSchedule
python3 -m unittest discover -s tests -p 'test_compass_sentinel.py'
python3 -m research compass_sentinel 1 3349817324370788507912580200773431674521024752882942598236554345445289889
```
