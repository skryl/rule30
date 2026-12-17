# One sign changes the size of every later transfer

A physical mode chooses between **one and two INCY instructions
per X unit**. At the next level it chooses between two and four
DECY instructions per complete group. Both paths regenerate the
mode from the new remainder. The two choices have the same frame
times and the same unread commands.

For every k ≥ 0 and every initial X, take Y = 4·(2^(k+1)−1).
The ordinary mode alternates for k+1 transfers. Flip just the
first remainder sign. At transfer i, numbered from zero, the
two next Y values now differ by exactly **2^(k−i+1)**.
[Slope.alternating](../../../Rule30/DoubleRelaySlopeChain.lean) proves
this entire family on one ordinary and one edited trajectory
per input. The first switch occurs with identical X and zero Y
in both runs.

## The 40-label machine

The starting row and five-cell frame format are exactly those of
[FramePair](../frame_pair/README.md). The [new table](../../../Rule30/DoubleRelaySlope.lean)
has eight additional labels. This is a different source interpretation
of that physical device. The three initial phases are unchanged.
Drain X while alternating INCY and successful DECY, restore the
pending increment on the odd exit, then drain the original Y by
fours. Let q denote the written remainder bit and n the resulting X.

At the start of each credit pass Y = q. A mode-zero credit adds
one to Y and a mode-one credit adds two. Transfer all n units.
On the first debit frame of the next level the ordinary counters
have the following values.

| Current q | X | Y | DECY per full group | INCX per full group |
|---|---|---|---|---|
| 0 | 0 | n | 2 | 1 |
| 1 | 0 | 2n+1 | 4 | 1 |

For n = 2h+b with b a bit, both modes reach X = h. The two possible
remainders in Y are b and 2b+1. Their actual zero exits choose
the next mode `q XOR b`. The last remainder instruction is INCY
on mode one and DECY on zero otherwise. The chosen PC enters the
corresponding credit loop again. If there are no units to transfer,
the zero X exit proceeds to final judgment.

[Motion](../../../Rule30/DoubleRelaySlopeMotion.lean) verifies every change
to the unbounded natural registers. [Slope.binary](../../../Rule30/DoubleRelaySlopeInput.lean)
covers arbitrary independent little-endian input fields. The fixed
stationary verdict still equals the XOR of the low X bit and the
parity of the number of ones in Y. The change to transfer rates
affects intermediate magnitudes, instruction labels and durations.

## Which cells enable the extra instructions

Frames move 99 sites west every 143 ticks. The launch reader at C
uses C, C−18, C−40, C−62 and C−84, then stops on the ordinary
judgment header. Relative to a full group, read two further sites
at their actual instruction times.

| Tick | Site | Full debit group | Credit group |
|---|---|---|---|
| 78 | | DECY | DECX |
| 91 | | DECY | INCY |
| 104 | C−72 | DECY if high | INCY if high |
| 117 | C−81 | DECY if high | DECX retest |
| 130 | | INCX | INCX restore or zero DECX |

The extra readings verify the slot enables directly. At both sites
the bit is q. [debitSlots and creditSlots](../../../Rule30/DoubleRelaySlopeGates.lean)
equate the exact report times to these raw gates. The short paths
leave the corresponding slots idle. [Observed.live](../../../Rule30/DoubleRelaySlopeSimulation.lean)
couples ordinary states and their physical times, including a proof
of silence during every wait.

[credited and debited](../../../Rule30/DoubleRelaySlopeCount.lean) sum the
actual enabled slots over the relevant strips. The next Y is the
opening mode plus the observed number of INCY instructions.
The following full DECY count agrees with this Y minus its arithmetic
remainder. These counts are measurements of the orbit. The Rule 30
row receives no external control.

## The edit

In a remainder frame C, the sign at tick 128 and C−88 reaches
C−90 two ticks later, selecting an actual source instruction.
[Switch.program](../../../Rule30/DoubleRelaySlopeEdit.lean) gives both
configurations with X = n and Y = 0. They differ at the PC.
The two regenerated values at C−99 at tick 143 then control
the next credits.

[Fork.distance and Fork.repeated](../../../Rule30/DoubleRelaySlopeReturn.lean)
prove the separation n+1 and the same law at any subsequent
positive transfer. On both paths the complete lower row remains
the same at every later frame opening, including all four command
pins. The altered sign also reverses the fixed alarm verdict,
including the actual column history before the edit.

```sh
lake build Rule30.DoubleRelaySlopeChain
python3 -m unittest discover -s tests -p test_double_relay_slope.py -v
python3 -m research double_relay_slope 0 28
python3 -m research double_relay_slope 0 28 --edit 0
```

For (X,Y) = (0,28), flip site 36657 at tick 1272.

| Transfer | X before credit | Ordinary next Y | Edited next Y | Difference |
|---|---|---|---|---|
| 0 | 7 | 7 | 15 | 8 |
| 1 | 3 | 7 | 3 | 4 |
| 2 | 1 | 1 | 3 | 2 |

The two paths issue 119 and 128 instructions on 28 frames.
The ordinary first 00 at site 2 begins at tick 73529. The edited
column stays on its 11-tick rhythm forever.

The number of levels and group capacities are still finite functions
of the input widths. The number of physical frames for upper Y width
w and X width a is `2^a + 2·2^w − w − 1`. The frame interpreter
remains a moving external observer. The fixed detector reads only the
terminal result. This program transfers unbounded amounts, but both
modes still halve the same underlying balance on every return.
