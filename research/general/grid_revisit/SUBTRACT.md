# An operating two-bit register

Each decrement happens on the same two moving rays of Rule 30. The register
can cycle forever or accept a conditional operation after an arbitrarily
long wait. A single input cell chooses the time of that operation. The
choice between subtracting and holding travels from a separate record.

Ray `r` is physical site `r+t` at tick `t`. These storage rays move right
one site per tick. No external controller writes to the running machine.
A [serial attachment](SERIAL.md) uses the same incoming command to
operate on an arbitrary-width operand and test for zero and one.

## The six cells

At a gate, read six neighboring cells from left to right.

```text
ray offset       0   1   2   3   4   5
t                Z   Y   Q   G   0   1
t+1                      Q'
t+2              Z'      !Q'
```

The register stores `2*Z+Q`. The gate requires `Y=0` when `G=1`.
Rule 30 gives `Q' = Q XOR G` and `Z' = Z XOR (G AND !Q)`. Thus the
two raw output bits encode subtraction of `G` modulo four. The low
output appears one tick before the high one. At the second tick the
same low ray holds its complement.

For the [three-record circuit](WAKE.md), the gate receives
`G = C AND !A AND !B`. The live register receives the two low bits of
`k` when `A=B=0`. In general `Q=k%2` and `Z=((k/2)%2) XOR (B AND !(A AND Q))`
with integer division. The request is at record `4*k`.

## Reuse and delayed command

Set `A=B=0`. Select a phase `v` in 0 through 3 by changing at most
three initial cells. The 44-cell western receiver returns every 1,088
ticks under the idle input. Every 272 ticks it exposes the six-cell
gate with the next register value. At these instants, all 42 other
receiver cells have the same values for all four register states.

| Event | Tick | Register immediately before |
|---|---|---|
| Ordinary cycle n | 55,141 + 272 n | (v + 1 − n) mod 4 |
| Delayed command | 55,362 + 36,720 k | (v + k) mod 4 |

The first cell of every gate is on ray −57,972. Ordinary cycles
always subtract one. With no request, the first row of this table
holds for every natural number n. Clear the single cell at site
`3159 + 12226*(4*k+1) + 317` of that initial row to release the
command. The register now performs ordinary cycles 0 through 135k
inclusive. The command arrives 221 ticks after the last ordinary gate.
It sees the exact output of that gate and subtracts the incoming C.
The command and the idle case share the same two periodic exteriors.

As a separate test, replace either or both raw register bits at any
ordinary cycle. Every later cycle, including the delayed command when
present, takes the resulting value into account. No alteration to the
east of those two cells is required. This checks actual storage on
the orbit. The proof leaves behavior after the conditional operation
unspecified. It establishes neither a repeated conditional loop nor
an all-time halt detector.

## Replay and proof

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract 2 001
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_loop 1 0
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_loop 0 2 --k 1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_loop 0 2 --k 1 --flip 107 1
```

The last diagnostic flips the high bit of cycle 107 after reading the
input. The columns give tick, raw six cells, starting value, and result.
The simulator uses one exact light cone for all requested measurements.

* [Gate](../../../Rule30/GridRevisitPhaseForkWakeSubtract.lean) proves
  the two-tick calculation for arbitrary surroundings.
* [Physical input](../../../Rule30/GridRevisitPhaseForkWakeSubtractInput.lean)
  connects the three records to the gate.
* [Storage](../../../Rule30/GridRevisitPhaseForkWakeSubtractLoop.lean)
  proves ordinary cycle values and the two-cell write.
* [Command](../../../Rule30/GridRevisitPhaseForkWakeSubtractCommand.lean)
  proves the delayed operation and its response to a live write.
* [Indefinite operation](../../../Rule30/GridRevisitPhaseForkWakeSubtractForever.lean)
  proves perpetual cycling, a one-cell release and common periodic exteriors.
