# Lace Mark · a generated Bobbin head and unbounded growth

Enter two equal-length binary words in pairs. The same five-rule
[Bobbin](../../forward_loom_bobbin/fifo/README.md) table runs on every input.
After three complete sweeps a **real queue head** tells the two
outcomes apart. On a match its command appends a zero. On a mismatch
it skips. The fixed Rule 30 detector sees **01 at sites 0 and 1**
exactly when the queue eventually empties. Every mismatched run
continues to produce an unbounded number of high positions.

This is a restricted simulation. It tests interleaved equality, a
regular language. The hardware has a single width-dependent comparison
window and redundant operand pins. Nothing in this result establishes
universality or detects unrestricted Bobbin exhaustion.

## What the tape does

Let n be the number of input pairs and m the number of disagreements.
Each pair (a,b) contributes two [35-record groups](../../../Rule30/BobbinLaceMarkCell.lean),
first in order (a,b), then (b,a). Each slot is a constant, one
operand bit or its complement. The [suffix](../../../Rule30/BobbinLaceMarkMargin.lean)
depends only on n. There are 90n+33 records including 50n+15 Ys.
Replace 0 by X = 01000 and 1 by Y = 00100, then add one trailing
zero. The cyclic program is (10000, Y, X, 0, 00110).

The proof [tracks the residues](../../../Rule30/BobbinLaceMarkCost.lean) of
each high's absolute command address modulo five. At the third
sweep boundary the command is 1190n+424. The part contributed by
the input pairs now has length 110n−20m. Each disagreement brings
the following marker twenty places closer to the front.

At command J = 1300n+428 all runs reach phase three. A match has just
reached the high marker. Every mismatch has already consumed it and
is inside a zero margin long enough for all n errors. The complete
[head calculation](../../../Rule30/BobbinLaceMarkHead.lean) gives these cases.

| Input | Head at J | Tape length there | Queue outcome |
| --- | ---: | ---: | --- |
| m = 0 | 1 | 40n+31 | First empty at 1340n+464 |
| m > 0 | 0 | 40n+32−5m | Grows forever |

At sweep four the high residues are the pair 1,2 repeated 5m times.
At sweep 4+3r there are exactly 10m+5mr highs. This is an
[all-time theorem](../../../Rule30/BobbinLaceMarkGrow.lean). On a match the
last 20n+5 zero cells [drain](../../../Rule30/BobbinLaceMarkEnd.lean)
without a further write.

## What the orbit does

[Compare](../../queue_veto/compare/README.md) puts the literal pairs on a finite
patch between fixed periodic exteriors. It runs XOR, majority and
XOR for each pair. It needs the two word lengths and the input
bits. It does not calculate m, the test result, the actual length
at J or the empty date. The [simulation](../../../Rule30/QueueVetoCompareSimulation.lean)
includes the initial wait for the tape's clock age in the first
transition. Each subsequent source step has a positive physical
duration. Its full command and tape have a unique moving parse at
launch. This parse is part of the proof. The physical alarm never
consults it.

Put U = 2^(J+16), L = 40n+31, and choose offset k = 0 or any
k < 2^(20n+9). The comparison opens **after** the true launch at J
on both branches. The complemented head there and the later crossing
on the same moving ray are equal. Write

```text
release = U (1 + 4 (2^L + 1 + k))
trigger = release + 4U + 2
due     = trigger + 72 + 129 (trigger + 1)
```

On a match the [local response](../../../Rule30/BobbinLaceMarkReserve.lean)
through trigger+72 finishes during the zero write at J. The
[actual empty command](../../../Rule30/BobbinLaceMarkDate.lean) occurs at
160 U 2^L, strictly before the first report at due. On a mismatch
there is [silence forever](../../../Rule30/BobbinLaceMarkSimulation.lean).
Failure of the thirteen-tick recurrence at site zero is equivalent.

The diagnostic edits are separate experiments.

* Flipping the [launch cell](../../../Rule30/BobbinLaceMarkResult.lean)
  excludes every parse with its old head and changes the later crossing.
* Flipping the [crossing cell](../../../Rule30/BobbinLaceMarkCut.lean)
  on a match vetoes the alarm forever and excludes the correct
  address at every later command through exhaustion.

The second edit tests a common physical dependency. The construction
still compares the operands separately. It needs an autonomous trigger
that can handle an unbounded number of decisions without further
prepared windows.

## Why polling one moving tap is insufficient

On a match the tape at J starts with a one, 20n+9 zeros and another
one. The clock's bijective binary body has exactly 20n+10 trailing
zero bits. Consequently an [empty parse](../../../Rule30/BobbinLaceMarkDistance.lean)
of the same rank agrees with the true nonempty launch all the way
from the east through the decision tap and at least 20n+9 additional
cells west of it. This agreement lasts **forever** on those moving
rays. The rightmost difference is exactly at tap J+20n+11.

This limits a test of emptiness on arbitrary clock parses. The empty
comparison row is hypothetical. It need not be a legal second input
in this family. The fixed alarm uses the later comparison and the
proved connection between the head and eventual exhaustion.

## Verify

```sh
lake build Rule30.BobbinLaceMarkDistance
python3 -m unittest discover -s tests -p test_bobbin_lace_mark.py
python3 -m research bobbin_lace_mark 0101 0101 --short
python3 -m research bobbin_lace_mark 0101 0111 --short
```

The tests compare individual commands to whole sweeps for every
input through four pairs. The native replay uses the same comparison
and receiver with shortened delays. Only the formal proof covers
the enormous physical schedule above and infinite silence.
