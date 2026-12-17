# Forest · a fixed alarm for phase-aligned cyclic tag systems

Choose **any** cyclic list of p > 0 binary appendants, each of length
divisible by p. Empty appendants are allowed. The [certificate](../../../Rule30/FlareForestSimulation.lean)
covers **every finite input word**, including the empty word.
The first vertical `00` at site 2 occurs if and only if the queue
empties. A second detector looks for `0011` at sites −2 through 1.
Both inspect every tick from initialization. Each source command
corresponds to 572 ordinary Rule 30 ticks.

This is a decidable family. The installer analyzes the **program**
to find the phases that can keep a lineage alive. It lays out one
literal cell per input bit, using the same geometry for every input
of a given length. A preinstalled signal and a possible barrier
resolve the answer. The construction does not show that Rule 30
implements arbitrary queue appends or launches a signal on an
unpredictable last command.

## Two examples on the same program

Use (ε, 0101). On phase zero, erase the head. On phase one, erase
the head and append 0101 if that head was a one.

| Input | After the original input | First empty command | First site-2 report |
| --- | --- | ---: | ---: |
| 01 | 0101 in phase zero | Never | Never |
| 010 | 0101 in phase one | 7 | 36,075 |

In the first run the tape on command 2j is exactly (01) to the
power j+1. The [growth proof](../../../Rule30/FlareForestGrowth.lean)
identifies these arbitrarily large source configurations with
distinct physical rows. In the second run every generated zero
gets phase one, so the entire generated word drains. The report
can be much later than exhaustion. On this input the empty tape
corresponds to tick 4,004.

## Why the program admits this test

Every append adds a whole number of phase cycles. With n initial
symbols, the first symbol of **every** appended block will be
read at phase n modulo p. At phase i a high produces one child
for each high in appendant i. A high at offset j in that appendant
has phase (n+j) modulo p. All zeros produce no children.

Start with all p phases marked. In each round keep a phase just
when it has some marked child. The marked set can shrink strictly
at most p times. A surviving phase therefore has an infinite
line of descent. A phase that disappears will have no high
descendants after p rounds.

The [pass identity](../../../Rule30/FlareForestPass.lean) proves these are
actual cyclic tag passes, including their exact tapes. The
[transition](../../../Rule30/FlareForestMask.lean) and
[stabilization proof](../../../Rule30/FlareForestFix.lean) give one Boolean
mask per program and input length residue. Let V be the sum of the
appendant lengths. The [timing proof](../../../Rule30/FlareForestTime.lean)
gives a conservative upper bound K on a finite run's command count.

```text
K = n (1 + V + V² + … + Vᵖ)
```

A word is productive forever exactly when at least one high input
bit occurs at a surviving phase. The bound determines a physical
distance. No timeout is used to declare a halt.

## Physical layout

Write P(k) = 21 + 286k. Between a fixed period-143 left field and
a zero right field, install 286K + 2n + 23 cells beginning at 21.
Set P(K) high. For every zero-based input position i copy the bit
to the following site.

| Program mask for phase i modulo p | Site |
| --- | --- |
| Surviving | P(i) + 107 |
| Other | P(K) + 20 + i |

[Wires](../../../Rule30/FlareForestWires.lean) and [Code](../../../Rule30/FlareForestCode.lean)
prove the pin map is injective and changing any subset of input
symbols changes precisely those physical cells. If an active high
exists, the [first one](../../../Rule30/FlareForestFirst.lean) creates a
[protected boundary](../../../Rule30/FlareForestShield.lean). It holds the
site-2 clock intact for all time, independently of everything farther
east. Otherwise a pulse reaches the clock. The first `00` ends at
572K + 39 and the spatial report follows one tick later.

## Information retained on the orbit

The final high moves east one site per tick. Immediately to its
west an alternating run of n+1 cells ends in a repeated digit.
Each of those n+2 cells toggles every tick in this moving frame.
The first matching pair therefore records n forever.
[Tip](../../../Rule30/FlareForestTip.lean) verifies the marker on every tick.

For each fixed program, equal whole rows force the **same input
and same elapsed time**, even beyond the simulation interval.
[Recover](../../../Rule30/FlareForestRecover.lean) gives a constructive check.
Given a finite representation including the rightmost high, read
n from the marker and recover elapsed time by subtracting the
initial edge position. Invert the right-hand suffix to recover
each original bit.

This optional check costs work proportional to elapsed time times
the decoded strip width in the Python replay. Knowing a right
support bound matters. An oracle for individual cells does not
by itself identify the final high. The stationary alarm uses
neither an edge search nor inversion. The simulation relation
retains the source history. A local reader for general evolving
tape contents is still missing.

## Reproduce

```sh
lake build Rule30.FlareForestGrowth
make orbit_fast
python3 -m research flare_forest 01
python3 -m research flare_forest 010
python3 -m unittest discover -s tests -p test_flare_forest.py
```

The [replay](flare_forest.py) checks both alarm words against a
literal queue run on a finite cone. Tests compare the phase mask
against 2,883 program and input combinations. The infinite
guarantees come from Lean.
