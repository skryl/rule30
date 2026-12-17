# One shared line and a fixed alarm

**[Lean result](../../../Rule30/PentaPitchMonitor.lean).** Install the fixed
interpreter and encode any two-counter program and initial counters.
Step the joint machine one tick at a time. At site zero, AND two bits
of the return line. This is high at some tick if and only if the source
halts. It then fires arbitrarily late. No simulated counter, queue
length, clock reading or visit number enters this test.

**Scope.** This is a universal assisted machine. The two tested bits
belong to the auxiliary line. The same line also supplies data to the
Rule 30 register. Taking that line away breaks the proof. Universality
of ordinary Rule 30 with fixed periodic backgrounds remains open.

## What updates each tick

[Boot and tick](../../../Rule30/PentaPitchMachine.lean) operate on a Rule 30
row and the [line state](../pitch_wire/README.md). The initial Rule 30 row
has fixed ultimately periodic tails. A finite set of initial pulses
fits in the return arm itself. The line length encodes the initial
slot count N. The positive contact gate combines the returning bit
with the raw row using OR. Outside the designated contacts, every
updated cell is exactly the ordinary Rule 30 output.

The line reads one masked cell per block. Its clocks move locally.
Its marks and the admission gates are static and periodic.
[Flow](../../../Rule30/PentaPitchFlow.lean) checks every intervening tick.
[System](../../../Rule30/PentaPitchMachine.lean) proves this evolution agrees
at every tick with the [one-delay reduction](../pitch/README.md).

## How the alarm avoids false positives

1. On an eligible halt position also enable taps 4 and 9. Both
   go high exactly when the slot reports. The [spacing proof](../../../Rule30/PentaPitchSpacing.lean)
   excludes two ordinary outputs five blocks apart. It also excludes
   a mixed pair. [Margins](../../../Rule30/PentaPitchDoublet.lean) prevent
   pairs from straddling a slot boundary.
2. Every real output goes to a position divisible by five within
   its label group. The two extra pulses go to positions 4 and 9.
   The [admission mask](../../../Rule30/PentaPitchFilter.lean) drops both.
   They cannot write spurious data to the next generation.
3. Block k crosses site zero on the line at tick 9 + 21Dk.
   The [fold](../../../Rule30/PentaPitchWireCoil.lean) brings it back there
   105D ticks later, just as block k+5 arrives. The two pulses occupy
   different channels at the same site. The last five preload slots
   are blank, so [startup is safe](../../../Rule30/PentaPitchWireInstant.lean).

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_pitch_monitor --x 1
python -m unittest discover -s tests -p 'test_penta_pitch*.py' -v
```

This sparse replay uses the proved tap laws and skips blanks.
The transfer example reports first in generation 9. Its 30 launches
there include 10 data bits and 10 pairs. Two looping programs give
negative test cases. The Lean theorems have no simulation cutoff.
