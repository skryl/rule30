# One register controls a second through pulse count

A [four-bit register](VISIT_QUAD_PULSE.md) computes
`Y = C XOR (B AND H)`. That bit changes the length of a pulse train.
The next register receives an identical terminal marker and identical
operand cells for either Y. It reads the difference in pulse count into
an ordinary cell and uses it in a second conditional write.

Both experiments start with finite data on a blank row. The normal
execution is a single Rule 30 orbit. A separate diagnostic replaces
one cell during the run to test the causal path.

## A common second register

Write `Q` for the 12-tick pulse and `M0` for the low terminal marker.
The input bits of the second register are called P and R here. The
code calls them `p` and `q`. Pick any positive gap u.

| First result | Second boundary | Stored bits | Second result |
| --- | --- | --- | --- |
| Y = 1 | Q² M0 | P, R, 1, 0 | R |
| Y = 0 | Q^(2+u) M0 | P, R, 1, 0 | R XOR P |

The first result arrives as a standard marker. Each 152-cell section
adds one extra pulse only for a low marker. After u sections an
800-cell hold operation sets both markers to M0. A 56-cell field adds
three pulses and consumes one. Thus the two possible counts differ
by u and there is no second copy of Y in the marker. The preparation
of the entire second register is independent of B, C and H.

Let T be the first register's final read time and n its boundary.
The compact switch transfers Y at T+144. Set

```
t = T + 144 + 96u + 540 + 12
k = n + 192 + 152u + 800 + 56
```

Relative ray r at absolute tick a denotes physical site a − k − r.
For the first register use n in place of k.

| Tick | Relative ray | Observation |
| --- | --- | --- |
| T+46 | 39 of the first register | Y |
| t+8 | 38 through 41 | P, R, 1, 0 |
| t+53 | 37 | Y, recovered from the delay |
| t+54 | 39 | R XOR (P AND NOT Y) |
| t+60 | boundary k | u−3 pulses remain when Y=0 and u≥3 |

The signal is a moving readout. This construction does not by itself
supply a stationary alarm or indefinitely reusable unbounded storage.

## Replay

Use the native `orbit_fast` build. The replay runs the smallest first
register with T=196616 and n=305888. The default five inputs BCHPR are
10110 and u=4. H is a single initial cell at site −9. B and C are
ordinary live cells at T after their initial encoding by the program.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_second
python -m research.general.grid_revisit.grid_revisit_visit_quad_second --flip-y
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad_second.py
```

The natural run generates Y=1 at tick 196662. At the second boundary it
has two pulses, a low marker and register 1010. At ticks 197749 and
197750 it reads 1 and writes 0. Changing only that generated cell at
tick 196662 gives six pulses, the same low marker and the same register.
The second read becomes 0 and the write becomes 1. One unspent pulse is
still present at t+60. Tests cover all 32 five-bit inputs at u=1 and
both natural and edited runs for gaps 4, 5 and 8.

## Proofs

* [Charge](../../../Rule30/GridRevisitVisitQuadPulseCharge.lean) and
  [Branch](../../../Rule30/GridRevisitVisitQuadPulseBranch.lean) also
  support long gaps of 8192u pulses for full register operations.
* [Probe](../../../Rule30/GridRevisitVisitQuadPulseProbe.lean) proves
  repeated contact on one train every 32 operations with the residual
  count still live until the final test.
* [Erase](../../../Rule30/GridRevisitVisitQuadPulseErase.lean) and
  [Short](../../../Rule30/GridRevisitVisitQuadPulseShort.lean) prove the
  common marker, restored operand and test for any positive gap.
* [Second](../../../Rule30/GridRevisitVisitQuadPulseSecond.lean) gives
  the finite blank-exterior input, generated cell, second read and
  output. Theorems `ShortGate.result` and `ShortGate.assigned` separate
  normal computation from one-cell intervention.
