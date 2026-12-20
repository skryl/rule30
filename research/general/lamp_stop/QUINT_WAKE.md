# A programmable launch with a recurring wake

[Continue with a second gate](QUINT_WAKE_MEET.md) to use the moving
result in another instruction and signal its output at one fixed site.
[Follow a generated sum](QUINT_WAKE_TOTAL.md) through arbitrarily
many full-adder stages and test one physical cell's causal role.

A **252-cell patch** accepts two independently writable bits and any
two-input Boolean instruction. Rule 30 computes the answer and sends
it west with a copy of the first operand. The pair continues moving
forever. A listener at a fixed site detects its arrival, even when
the starting distance is arbitrarily large.

The [five-phase counter](QUINT_DIGIT.md) led to this construction.
After its first underflow, a longer band of cells behind the moving
front repeats. The launch here uses that band directly. The proof
does not require every earlier counter program to produce that band.

## Build a row

Use the same 60-site periodic field on both sides. Its packed word is
`0xfb864a183c74543`, with the **low bit at the left**. Start the patch
at `j = 60m` for any integer `m ≥ 24`. Load the fixed
[template](../../../Rule30/LampStopQuintWakeAct.lean), flip the
listed command sites, and write the two input bits at offsets 9 and
20. No other initial site depends on either input.

```text
                60m  +9   +20                                +251
                 │    │    │                                   │
... 60-site field│    b    c        fixed plate + opcode        │field ...
                 └──────────── 252 cells ──────────────────────┘
```

The opcode is a four-bit truth table. Bit `2b+c` is the result.

| Code | Function | Flips | Code | Function | Flips |
|---:|---|---|---:|---|---|
| 0 | 0 | 19, 56, 59 | 8 | b AND c | 19, 49 |
| 1 | NOR | 43 | 9 | XNOR | 42 |
| 2 | NOT b AND c | 21, 30 | 10 | c | 21, 26, 56 |
| 3 | NOT b | 25 | 11 | NOT b OR c | 35 |
| 4 | b AND NOT c | 19, 43, 49 | 12 | b | 19 |
| 5 | NOT c | none | 13 | b OR NOT c | 49 |
| 6 | XOR | 19, 56 | 14 | OR | 21, 25, 30 |
| 7 | NAND | 26, 60 | 15 | 1 | 26 |

[Lean checks all 64 combinations](../../../Rule30/LampStopQuintWakeActCheck.lean).
After 1,440 ticks the front is at `j−480`. Its state is
`(b, g(b,c))`. This transition holds for **any** eastern extension.
Every subsequent round takes 90 ticks, advances 30 sites west and
toggles just the second bit.

## What the listener sees

The [fixed station](../../../Rule30/LampStopQuintWakeActRun.lean)
monitors site 0 from the initial row. The first vertical `101` starts
at `180m+4`. On that first row the bit at site 4 is `b` and the
bit at site 69 is `g(b,c)`. A live listener recognizes the event
two ticks later, so it can retain the two earlier samples in a
two-tick buffer.

For example, XOR on `1,0` with `m=24` launches at site 1,440.
The first `101` starts at tick 4,324, when the output pins read `11`.
The receiver sees both `11` and `10` on alternating subsequent
rounds as it follows the moving front.

[Pure stock](../../../Rule30/LampStopQuintWakeSignal.lean) excludes
the event for all time. Every programmed launch eventually reaches
the listener, including a launch whose Boolean answer is zero.
The event here marks arrival. A universal halt alarm also needs
nonhalting computations that never emit it.

## A larger repeated register

The [four-phase form](../../../Rule30/LampStopQuintWakeCycle.lean)
has its own installation of 622 to 630 sites. Besides the retained
bit `b`, it holds `i ∈ {0,1,2,3}`. In each 90-tick round the
register advances modulo four, still moving 30 sites west. All
eight cases preserve an arbitrary exterior east of the patch.

| Offset at the start of a round | Physical value |
|---:|---|
| 7 | b |
| 75 | Low bit of i |
| 314 | High bit of i |
| 376 | High bit after the increment |
| 525 | Carry out of the increment |
| 359 | b AND carry |

Each of the [256 three-input truth tables](../../../Rule30/LampStopQuintWakeGate.lean)
appears at an individual raw cell during the first six rows of
every round. That lookup chooses an observation site and age. It
does not program a 256-way update. The actual update increments i.

The same [stationary arrival](../../../Rule30/LampStopQuintWakeStation.lean)
now takes `2m` rounds from distance `60m`, for any `m ≥ 0`.
By then the phase is `i+2m` modulo four. At the first row of the
vertical `101`, sites 4 and 69 carry b and the original low bit.
Site 352 carries the original high bit XOR the parity of m.
Site 402 is the conjunction of those three current bits.

## Why a generated bit matters

At each visit the physical cells at offsets 62 and 66 both equal
`b AND low`. The [one-cell comparisons](../../../Rule30/LampStopQuintWakeSelect.lean)
follow a separate run after a single change to that generated row.

* Invert offset 62. Ten rounds later the smaller register holds
  `(b, NAND(b, low))`.
* Set offset 66 to d. Twelve rounds later the smaller register holds
  `(b, d ? b : low)`.

The new [two-bit phase](../../../Rule30/LampStopQuintWakePair.lean)
continues indefinitely. The larger high bit is not promised after a
change. The literal 252-cell launch above uses **no** runtime edits.
A [further construction](QUINT_WAKE_TOTAL.md) takes a generated
sum into a finite sequence of independently supplied operand pairs.
Writing new arbitrary commands during execution remains open.

## How the proof handles an unknown eastern suffix

A [band certificate](../../../Rule30/LampStopQuintWakeBand.lean)
stores a known prefix plus one optional fact about the next two
cells. If their OR is high and the last known site is high, the
first unknown site becomes zero at the next tick. That inference
keeps enough of the boundary to verify the full cycle. A
[stock calculation](../../../Rule30/LampStopQuintWakeStock.lean)
covers the infinite western region. The tick calculations use
ordinary Rule 30 and finite integer reductions in the Lean kernel.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.quint_wake --opcode 6 --b 1 --c 0
python3 -m research.general.lamp_stop.quint_wake --phase 2 --distance 7
python3 -m unittest tests.python.general.test_lamp_stop_quint_wake
lake build Rule30.LampStopQuintWakeActRun Rule30.LampStopQuintWakeSelect
```
