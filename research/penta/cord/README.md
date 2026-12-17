# Five-phase feedback through literal cell assignments

[The termination theorem](../../../Rule30/PentaCordSource.lean) reduces any two-counter
program and input to a fixed five-rule table. After each sweep, one raw
Rule 30 cell reports whether the tape is empty. Some report is high exactly
when the source halts. The implementation keeps running after a high.

**Rule 30 universality is open.** This theorem is for a system with external
wires. An external device stores sampled bits, copies them to later sites and
supplies constants. The number of stored bits and the delays can grow without
bound. The observation is at specified moving coordinates and times. There
is no autonomous stationary alarm in this reduction.

## What the outside device does

[Rail](../rail/README.md) replaced the entire western control half-row after
each sweep and tested all output slots for emptiness. Here the register and
background continue across all sweeps. Only one physical cell per 39 ticks
can be assigned. The choices below, including the source address of each
copy, can be listed before evolution begins. No choice depends on a value
read during execution.

For block j let T = 39j and X = −18j. Each block has one of three schedules.

| Schedule | Cell assigned | Remaining evolution |
|---|---|---|
| Plain | None | All 39 ticks under Rule 30 |
| Early | X − 1 at T | All 39 ticks under Rule 30 |
| Late | X − 1 at T + 8 | 8 ticks before and 31 after |

[Penta.Cord.step](../../../Rule30/PentaCordBoard.lean) translates the coordinates
after a block. An assignment writes 0, 1, or the exact value of one earlier
sample. [The seed](../../../Rule30/PentaCordSeed.lean) loads the first sweep between
the fixed periodic Dwell tail and a blank right tail. That initial sweep
requires no assignments until the saving and reporting sequence begins.


## How the register reports emptiness

Each slot gives 3 + m child slots, including blanks, for a payload of m
digits. An output consists of five pairs. A digit has a single high on
wire among the five. A blank has none. At every output tap the physical
on cell is X − 1 at T + 8 and its complement is X at T + 7.
[Output](../../../Rule30/PentaCordOutput.lean) verifies these readings without
assuming anything about the unused eastern continuation.

1. Save the phase in another five pairs using 41 early blocks.
2. Reset the register with late 1, early 1, late 1, early 0. One more
   early 0 sets phase 3, representing an empty prefix.
3. For each child on wire b, execute late b, early 1, late 1.
   [The register](../../../Rule30/PentaCordAlarm.lean) stays at 3 while every
   input is low and stays at 2 once any input has been high.
4. Two early zeroes turn 3 into 4 and 2 into 3. On the next plain block,
   X − 1 at T + 8 is high precisely in phase 4. Read that one bit.
5. Reset again. [Five literal copies](../../../Rule30/PentaCordSave.lean) from
   the saved phase recover the original register. Start the next sweep
   using every child slot, even after an empty report.

With n incoming slots, the whole cycle takes
`n(139 + 41m) + 58 + 15n(3 + m)` blocks. The next n is n(3 + m).

## Replay

```sh
make orbit_fast preload_fast
python -m research penta_cord 3 4 3
python -m unittest discover -s tests -p test_penta_cord.py -v
```

A single input digit 4 emits 3 on the first sweep. The second consumes
the 3. The three readings are low, high, high. The AVX runner receives
the entire static event list before emitting any observations. The
permitted extra operation in `orbit_fast auto --wires` is a literal copy.
