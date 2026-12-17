# Two live labels per physical control gate

At every phase the two-counter program has **two continuing labels**.
Either can occur during an ordinary run. A low wire can rise again,
and a fresh zero test can change its next destination. The output of
a gate is the incoming PC bit of the next instruction, one ordinary
Rule 30 tick later. Only one detector, 0011 at sites −2 through 1,
is used for all tables, inputs and alternative continuations.

The machine uses the [control line](../counter_line/README.md).
At any tick t through the start of the final stable cycle, overwrite
just the live PC bit and leave the rest of the row intact. The new
trajectory gives the unbounded halting answer for the chosen label,
at the same phase with the same registers, receiver and absolute
deadline. This is an intervention theorem. A normal run needs no edits.

## Program and physical timing

A program has M ≥ 1 phases. The PC is HALT or a pair of phase and
bit. All continuing edges advance one phase modulo M. Phase zero
always uses DECX. Other phases may use DECX, DECY or INCY. A cell
supplies three bits L, H and E.

| Operation | Input low | Input high |
|---|---|---|
| DECX, X positive | L | H |
| DECX, X zero | HALT | E |
| DECY, Y positive | low | H |
| DECY, Y zero | low | E |
| INCY | low | H |

A positive DEC decrements its register. Zero leaves it alone. Both
live labels at the same phase perform the same register operation.
The table is translated into ordinary `Two.Instr` entries for both
labels and a separate HALT label. The launch accepts any X,Y and
either initial label of phase zero.

Each potential test uses a single threshold of the initial amount
or a constant, calculated from the operation schedule. For each
tick the two output bits in the table, with a zero for HALT, define
a Boolean map F. The two physical pins are NOT F(1) and
F(0) XOR NOT F(1). In particular a positive X test can implement
any of the four maps. The construction generates both possibilities
independently of the incoming PC. Choosing another initial PC
changes exactly one site of the whole patch.

Write N = M(X + Y + M) and D = N + M + 1. The patch starts at 6,
has 8 + 105D cells, and uses the fixed period-143 left exterior
and blank right exterior. At tick t the bit is at 13 + 105D − t.
The next bit is written one site to its left. The physical PC is
read this way while live through D. Once halted the wire stays low.
Before X is exhausted a low by itself need not signify HALT.

By N the X guards have emptied X and all possible tests are periodic
with period M. No cell can raise a low after X is empty. If the wire
remains high for that entire stable cycle, the same transitions keep
it high forever. Otherwise the next phase-zero guard confirms a halt
by D. A halting run gives the first 0011 at 209D + 26. Every ordinary
tick on a nonhalting input is silent, including after the finite line.
The simulation relation continues indefinitely. The physical PC
readout claim ends at D.

The same reasoning applies after a PC change at any t ≤ N. The
stable cycle is still ahead and the remaining pins encode both
outgoing possibilities at every visit. For a change made after an
existing HALT, the restarted machine takes the hypothetical scheduled
registers at t, which can differ from the halted source's frozen ones.

## A sharp change in the effect of one cell

Take two phases with DECX using (L,H,E) = (1,0,1) and DECY using
(0,0,1). Positive X toggles the wire. Positive Y clears it, and
empty Y preserves it. On X zero, low stops and high continues.

* For Y = 0 the detector fires exactly when the starting bit equals
  X modulo 2.
* For Y > 0 it fires exactly when max(X − Y, 0) is even.
* Flip only the moving PC site at tick t ≤ N. **If t < 2Y the answer
  is unchanged. If t ≥ 2Y the answer is reversed.** Tick 2Y is the
  output of the last possible positive Y test for Y > 0. No phase
  number identifying that visit is supplied to the encoder.

Thus when X is much larger than Y, the fresh Y write controls the
eventual answer through arbitrarily many further X and Y gates.
On (5,2) with initial high the source loops. A flip at tick 3 washes
out. A flip at tick 4 chooses high with X = 3 and Y = 0, and changes
the observed outcome to a first 0011 at tick 4415.

## Reproduction

```sh
lake build Rule30.CompassGrowthCounterSwitchEffect
python3 -m research compass_growth_counter_switch 5 2 --backend python
python3 -m research compass_growth_counter_switch 5 2 --flip 3 --backend python
python3 -m research compass_growth_counter_switch 5 2 --flip 4 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_switch.py'
```

Python checks every physical pin triple, the terminal socket,
the actual source configurations and every receiver tick through
the deadline. Lean proves the all-time statements. The binary word
starts with the initial bit, followed by the same framing as the
control line for M−1, the table bits, X and Y. Each five-bit table
cell gives DECY, INCY, L, H, E. With both action bits zero it is
DECX. DECY has priority if both bits are set.

## Scope and proofs

The PC choices and alarm are physical. The counter operations still
follow the common phase schedule, and the input constructor computes
their possible zero tests by symbolic offsets. This family has a
decidable halting problem. It does not yet allow unrestricted
counter-dependent instruction scheduling.

The namespace is `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch`.

| Results | What they prove |
|---|---|
| [progress, active](../../../Rule30/CompassGrowthCounterSwitch.lean), [spent, retention](../../../Rule30/CompassGrowthCounterSwitchDrain.lean), [complete](../../../Rule30/CompassGrowthCounterSwitchPeriod.lean) | Two-counter instruction semantics and stable cycle |
| [gate, readout, alarm](../../../Rule30/CompassGrowthCounterSwitchWire.lean), [simulation](../../../Rule30/CompassGrowthCounterSwitchSim.lean), [single, correct](../../../Rule30/CompassGrowthCounterSwitchInput.lean) | Live PC, fixed detector and one binary input encoder |
| [Cut.matchesAt](../../../Rule30/CompassGrowthCounterSwitchCut.lean), [Cut.complete](../../../Rule30/CompassGrowthCounterSwitchSuffix.lean), [restart, rescheduled](../../../Rule30/CompassGrowthCounterSwitchEdit.lean) | Same-register alternatives and unchanged detector calendar |
| [Parity.alarm](../../../Rule30/CompassGrowthCounterSwitchParity.lean), [Parity.washed and Parity.reversed](../../../Rule30/CompassGrowthCounterSwitchEffect.lean) | Closed-form decision and exact effect of one physical edit |
