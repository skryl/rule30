# A recurring NOR gate on a growing five-rule queue

[Gate.gateAlarm](../../../Rule30/BobbinTritResult.lean) runs the
[original five rules](../../forward_loom_bobbin/fifo/README.md) with the
[Weft](../weft/README.md) stationary alarm. The installer takes a
finite Boolean guard f, a control word x and three payload bits
`a b live`. It uses literal input slots. The moving reader recovers
the full queue, and **01 at sites 0 and 1** detects exhaustion.

* If f(x) is high, a generated high appends X. Its return empties
  the queue, then the stationary alarm fires.
* Otherwise the queue grows indefinitely. The alarm stays off.
  Every three sweeps two generated operands drive the next sweep's
  phase-two command, whose head is `live AND NOR(a,b)`. A high
  appends X and a low skips.

[Gate.afterBudget](../../../Rule30/BobbinTritResult.lean) puts these tests
arbitrarily far beyond the physical alarm deadline with arbitrarily
large queues. The guard is independent of the later test. The
detector cannot be rearmed by the NOR output. The generated data
follow a restricted orbit described below.

## Why two heads affect a third

Use X = `01000`, P = `10000`, Z = `00110` and Y = `00100`.
At phase four the block transitions are

```text
X → P → Z → Y X
Y → Y
```

Label X, P, Z by digits 0, 1, 2. At sweep n a
[slot](../../../Rule30/BobbinTrit.lean) starting with digit d consists of
floor((d+n)/3) copies of Y, the block for (d+n) mod 3, then Y Y.
An initial phase-zero [loader](../../../Rule30/BobbinTritFlow.lean) uses
respectively Y, P or `00001`, followed by X X per slot and one
final `0000` after all slots.

The [gate](../../../Rule30/BobbinTritGate.lean) starts with three slots
for digits 2a, 2b and 1. After these come the two cyclic successors
of each digit in order. This keeps the total width at 15(n+9)
across all four choices of a and b. At n = 3r the following offsets
are measured from each indicated sweep start, counting from zero.

| Sweep | Offset | Head |
|---|---|---|
| 3r | 5r+3 | a |
| 3r | 5(2r+3)+3 | b |
| 3r+1 | 5(3r+6)+3 | NOR(a,b) |

In the two operand blocks one earlier high always emits a block
of length five. The fourth cell appends another five cells X just
when high. With both fourth cells low the output offset hits the
fourth cell of Z. Either extra X shifts that Z by five, so the
same command sees the low fourth cell of a preceding Y instead.
[Gate.changeable](../../../Rule30/BobbinTritGateRead.lean) replaces just
the two operand cells on the generated queue at any one of these
rounds. Every continuation from that edited queue gives the
corresponding truth table entry at the same output command.
This experiment changes the source tape. It gives no single-site
implementation of the edit on the physical row.

[Gate.physical and Gate.distinct](../../../Rule30/BobbinTritGateRows.lean)
also give four **unedited** trajectories. They share the control,
receiver and command numbers. For any two different answers the
physical rightmost discrepancy is exactly the tap for command
j+1 when testing output command j. The corresponding moving-clock
readings may occur at different absolute Rule 30 ticks.

## Switching one output permanently

The [third payload bit](../../../Rule30/BobbinTritGateEnable.lean) enables
the gate above. Disabling it replaces the third slot's initial
P by a stationary Y. Each later sweep n is 5 floor((n+1)/3) cells
shorter than its enabled counterpart. The operand values persist
and the output is always low.

[Gate.matched and Gate.contrast](../../../Rule30/BobbinTritGateContact.lean)
compare payloads `001` and `000` on the same rejected control.
They give distinct physical rows with a common first output command
and an **identical entire queue tail** w at that command. One head
is high and writes X, the other is low and skips. The moving reader
recovers both transitions, from `1 w` to `w X` and from `0 w` to
`w`. Thereafter the corresponding outputs always disagree. Later
sweep starts are specific to each run.

In a second test, [Gate.suppress](../../../Rule30/BobbinTritGateSuppression.lean)
deletes the generated high at **any** chosen round on payload
`001`. A single logical edit suffices. At corresponding later rounds
the two inputs remain low and all later outputs are low.

## A rotating pair of generated operands

A separate [packed array](../../../Rule30/BobbinTritFlow.lean) uses the
three consecutive slots d, d+1, d+2 modulo three per trit. Each
group grows by five cells per sweep. At n = 3r+s, for s in
{0,1,2}, the three [tests](../../../Rule30/BobbinTritProbe.lean) indexed
by k have offsets `5r + 5[k<s] + (1,0,3)[k]` within the group.
The command phases are respectively 0, 4 and 2. Exactly one test
is high, appending P, Z or X. The others skip.

On the three legal states, tests 1 and 2 give a pair with update
`(a,b) → (NOR(a,b),a)`. The fourth state is absent. The
[physical run](../../../Rule30/BobbinTritPort.lean) changes both operands
repeatedly. [Trit.essential](../../../Rule30/BobbinTritCausal.lean) erases
one active high on the generated source tape at any sweep. The next
active test then sees a low at the same absolute source command.
After m+1 further sweeps the edited trajectory is at least
5(1+floor(m/3)) cells shorter.

## A limit on this route

[Alphabet.normal](../../../Rule30/BobbinTritAlphabet.lean) handles **every**
phase-four queue made of X, P, Z and Y. This includes the output
of a FIFO sweep whose write cursor is 4 and whose high residues
omit 3. Each initial X, P or Z keeps a separate lineage and adds
five cells every three sweeps. Every initial Y stays fixed. All
nonempty such queues survive. The number of independent active
markers stays fixed.

[Alphabet.only](../../../Rule30/BobbinTritOne.lean) shows that a one-bit
high-to-low change between two words of this alphabet must turn
Z into Y. [Alphabet.strict](../../../Rule30/BobbinTritClosed.lean) gives
the exact length discrepancy 5(1+floor(m/3)) after m+1 sweeps.
The two words can never again differ at just one bit at equal
sweep counts. This rules out repeatedly switching between these
two orbits at aligned sweeps by another single-bit correction.
The closed alphabet does not cover general five-rule queues.

## Replay

```sh
lake build Rule30.BobbinTritResult
python3 -m unittest discover -s tests -p test_bobbin_trit.py
python3 -m research bobbin_trit 001 --control 00
python3 -m research bobbin_trit 000 --control 01
python3 -m research bobbin_trit 001 --control 00 --suppress 2 --rounds 6
```

The Python replay starts at the generated precursor and runs the
original five appendants. It separately checks the physical Duet
outlet. Lean covers the complete installation, moving reader and
stationary detector. The default guard is XOR. The accepting
trajectory first empties 8,418 commands from the precursor.
On rejection the first three gate rounds are as follows.

| Payload | Sweep starts | Widths | Output commands | Answers |
|---|---|---|---|---|
| 001 | 7149, 7599, 8184 | 135, 180, 225 | 7317, 7827, 8472 | 111 |
| 000 | 7149, 7594, 8159 | 135, 175, 215 | 7317, 7817, 8437 | 000 |
