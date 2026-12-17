# A single period-101 background for finite stationary programs

Choose any finite list of [Nine](../../hidden_tile/holly_nine_return/README.md)
instructions and any of the nine starting register values.
**One fixed pair of periodic tails works for all lengths, programs
and inputs.** The program and register occupy a finite patch between
them. Each instruction still returns the register to sites 0 through
10 in 12,287 ordinary Rule 30 ticks.

The left background at absolute site j is

    ((863665196630573900275863889223 >> ((111+j) mod 101)) & 1).

The right background is zero. At the end of the program all cells at
or west of −869 resume this same stock at its original spacetime phase.
The [clock theorem](../../../Rule30/ForwardLoomSelvedgeSource.lean) gives their
values at every subsequent tick t by replacing 111+j with 111+j+10t.

## Detecting physical signals

A visit is marked when its five-command prelude lands on phase zero.
For example, instruction 5 marks exactly the visit starting at phase 4.
The [alarm theorem](../../../Rule30/ForwardLoomSelvedgeAlarm.lean) characterizes
matches at **every ordinary time**, for both standard Nine detectors.

* The fixed word on sites −4964 through −385 occurs at tick
  12287 k + 952 exactly for marked visits k in the supplied list.
* The fixed 4,096-tick word at site −869 has the same starts.
  A high is missing 486 ticks into the word.

The [comparison theorem](../../../Rule30/ForwardLoomSelvedgeCompare.lean)
fixes the program and varies the register. The two raw sensor columns
differ precisely at 12287 k + 1438 when one of them marks visit k
and the other does not. Even the transition to permanent stock
introduces no extra differences. These are autonomous detectors.
All interpretations of register values at specified ticks below
are timed external readings.

## What this gives for existing computations

[Bobbin](../../forward_loom_bobbin/overview/README.md) has a fixed cyclic tag program,
n = 5d + 8 older records, a one-cell choice at site 5, and a bit
generated at runtime that remains at site 7 on successive returns.
Its original western period can depend on d. On the common
period-101 field one can run **any finite number m of blocks**
independent of d. [Tag](../../../Rule30/ForwardLoomSelvedgeTag.lean) and
[Source](../../../Rule30/ForwardLoomSelvedgeSource.lean) prove the one-cell
choice, each intervening head, write and return, and both detectors.

For each k < m a start occurs at 24574 + 86009 k + 952 iff the
actual cyclic tag tape is empty after 5k commands. No other starts
occur. On the live input there are none. On the other input the
first empty block is K = 5(n+1)+d+1. Choosing m = K+1 gives one
pulse on the entire infinite orbit. This choice uses the known
bound of this family. More generally a run with m ≤ K stays
silent on both inputs. The finite control length limits which
source commands are performed. The original Bobbin implementation
remains the version with indefinitely many live passes.

[Sweep](../../../Rule30/ForwardLoomSelvedgeSweep.lean) takes any m consecutive
outputs of the second Rule 110 update. It uses a fixed initial
register and only the m+4 input cells needed. Each of the three
first-layer operands and the second-layer answer has a literal
physical contact. The alarm marks exactly the positive answers,
at the data-dependent [Treadle](../treadle/README.md) offsets,
and stays silent forever after the sweep. The requested interval
may be arbitrarily long. The update depth is two.

## Restoring the common phase

After N instructions, add at most twenty quiet visits and at most
four spins before releasing the packet. Let M include those quiet
visits and c count the spins. [Line](../../../Rule30/ForwardLoomSelvedgeLine.lean)
proves that the length-only choice satisfies

    54 M + 23 c = 68 mod 101.

The [release](../../../Rule30/ForwardLoomSelvedge.lean) takes place at
T = 12287 M + 13 c + 887. Each of the nine possible packets travels
away with no effect on the sensor from that tick onward. The
[stock proof](../../../Rule30/ForwardLoomSelvedgeStock.lean) reverses the
periodic background with a finite synchronization bound. All sites
j < −802 − 25T already equal the same left background initially.

The [overlap test](../../../Rule30/ForwardLoomSelvedgeTrim.lean) can shorten
the patch. If the first 2T sites of a computed segment starting at b
agree with the background and b + T ≤ −802, left permutivity
extends this agreement to all earlier sites. The script tries this
before falling back to the general margin.

## Replay

    python -m research forward_loom_selvedge 54641 4
    python -m research forward_loom_selvedge 54641 0
    python -m unittest discover -s tests -p test_forward_loom_selvedge.py

For 54641 the two runs agree everywhere in the sensor column except
tick 1438. Phase 4 marks once at 952. Phase 0 stays quiet. Both
return to stock at 62,322. The test uses the native inverse and
orbit executables, checks each register, scans every observed sensor
tick, and checks the spatial anchors. Every subsequent tick and
every possible spatial start are covered by the proof.
