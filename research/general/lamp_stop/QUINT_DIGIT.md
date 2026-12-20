# A five-phase unbounded counter

One Rule 30 orbit contains a countdown at a **stationary site**. Each
positive beat lasts 12 ticks. An alternative cut through the very same
rows exposes an increment and gives its output to a different continuation.
The choice of cuts is external. In fact, Lean proves that rearranging them
does not change a single cell of the prepared tape.

## What is stored

At the boundary of ray number `n`, read the cells at sites `t−n+1`
and `t−n+2` on tick `t`. The pairs `00`, `01`, and either `1x`
mean trits 0, 1, and 2. To read successive trits advance one site east
on each tick. There is an ordinary 15-trit sequence `212012121212020`.
The register contains

* `i` complete sequences for an arbitrary natural number `i`
* a prefix of the next sequence with length chosen by a digit `r`
* one end marker that encodes the digit and an extra bit `b`

The numeric value is **5i + r**. The [ten markers](../../../Rule30/LampStopQuintDigit.lean)
are in chronological order.

| r | Prefix length | b = 0 | b = 1 |
|---|---:|---|---|
| 0 | 3 | `21200212212` | `22201220` |
| 1 | 4 | `0202020202020` | `02021201212` |
| 2 | 8 | `000212220212` | `000202020` |
| 3 | 10 | `0200122021212` | `020012122012` |
| 4 | 13 | `121212121212` | `1212120002122` |

The marker starts at the first mismatch with the idle sequence. Reading
the whole number this way needs an external diagnostic whose running time
grows with the quotient. The [stationary first-break
test](../grid_revisit/CLOCK_BEAT.md) needs only one fixed cell.

## Two sampling cuts

| Cut | Elapsed ticks | Extra rays | Shift of physical boundary | Output |
|---|---:|---:|---:|---|
| [Down](../../../Rule30/LampStopQuintDigitDown.lean) | 12 | 12 | 0 | Subtract 1 when positive. Flip b on borrowing from i. |
| [Up](../../../Rule30/LampStopQuintDigitUp.lean) | 33 | 48 | −15 | Add 1. Flip b unless carrying into i. |

Each theorem supplies the new marker, the correct count, a fresh local
clock history, and the requested continuation tape. For example, from
`(4,0)` the following schedule works on an ordinary row, without edits.

```text
elapsed     0       33      66      78      90     102
cut             up      up     down    down    down
count       4        5       6       5       4       3
bit         0        0       1       1       0       0
site shift  0      -15     -30     -30     -30     -30
```

The two routes through this 45-tick region demonstrate a limitation.

```text
         12 ticks                    33 ticks
(2,1) ──────────────→ (1,1) ───────────────────────→ (2,0)
   │                                                    ↑
   └───────────────────────→ (3,0) ─────────────────────┘
             33 ticks                   12 ticks
```

Both use the identical 60-ray word `0xc2a2e3c185261df` and restore the
same suffix. [Digit.same](../../../Rule30/LampStopQuintDigitOrder.lean)
proves this for **every permutation** of a finite cut list, with an
arbitrary continuation. These are two ways to follow a physical counter.
They cannot by themselves express an independently programmable order of
increment and decrement instructions.

## Connection to arithmetic

The [entry and exit adapters](../../../Rule30/LampStopQuintDigitPort.lean)
use [two raw bridges](../../../Rule30/GridRevisitClockRailParityQuint.lean).
A clock-rail marker with count `i` and bit `b` enters digit 4 at tick 348.
Advance through `4−r` more down beats to enter any requested digit while
preserving the quotient and bit. To leave a known digit, spend `r` down
beats then take the 102-tick exit. The new clock-rail marker carries the
whole quotient and the inverted bit. The exit placement requires a
known digit. Neither bridge depends on the incoming quotient or bit.

The remaining challenge is a **generated control choice**. A controller
must select the next operation based on the current value while retaining
an unbounded register and enabling later choices. Reinterpreting the
sampling times would leave that work with an external reader.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.quint_digit --digit 4 --cuts=++---
python3 -m research.general.lamp_stop.quint_digit --program=+ --length 60
python3 -m unittest tests.python.general.test_lamp_stop_quint_digit
lake build Rule30.LampStopQuintDigitPort Rule30.LampStopQuintDigitOrder
```

The optional Guard prefix performs real arithmetic before the entry.
The trace reader prints `None` when the requested observation length omits
the marker. The decrement law requires a positive count before each down
cut.
