# A computed address selects a literal and an instruction

One ordinary Rule 30 row holds two operand tapes, a set of probe
pins and an independent table of instructions and data. A signal
from the east reaches the same 17-cell station at different times.
The delay determines which table entry is crossing the station.
That entry's literal appears at −175, then its own instruction uses
the live bit. Subsequent entries pass in sequence.

For generated register addresses and fully disjoint request masks,
see [two additional sources](INDIRECT.md).

## Two runs on the same table

In these examples only one input operand changes. A probe requests
slot 1. The table at addresses 157 through 159 contains the pairs
`1N`, `0H`, `11`. Here `N` inverts the bit, `H` holds it, and `1`
writes a constant one. The other available instruction is `0`.

| Operand pair | Address | First marker tick | Literal and result | Following entries |
| --- | --- | --- | --- | --- |
| 1, 1 | 157 | 1565162 | 1 → 0 | 0 → 0, 1 → 1 |
| 1, 0 | 158 | 1575128 | 0 → 0 | 1 → 1 |

The station watches sites −175 through −159 at **every tick**. The
first marker begins with the literal. One more instruction later,
at the first tick plus 3742, the operation's result appears at
−1416. The next literal appears at −2657 after a further 3742 ticks.
The moving register keeps going west. A diagnostic that changes
only the cell at −175 on the first report forces the selected
operation to use that new value.

## What chooses the address

The eastern slots are numbered from zero. Each contains a stored
probe bit F and a pair of data bits A, B. At initialization a mask
Z requests probes by clearing one pin per requested slot. This
clear shares a site with F. It is done once regardless of F.
The product operands occupy their own disjoint plates.

* If F and Z have no common 1, neither marker ever appears.
* Otherwise let k be their first common 1. This slot launches a pulse.
  All k earlier slots pass it west. The first pulse needs no guarantee
  about later probes to its east.
* Each earlier slot costs 2482 × 148 ticks, less 2482 if both of its
  operands are high. The launch and header cost 2482 × 10 in total.
  The address J is therefore `10 + 148k − sum(A[i] & B[i] for i < k)`.
* The pulse reaches ray zero after 2482J ticks. Each two-opcode
  entry moves the register 2482 places west in 7484 ticks. Exactly
  J entries bring it to the fixed station at tick `500 + 9966J`.
  The stationary first marker is the literal of entry J. Neither
  marker occurs earlier. There is no need to compute J to detect it.

The order of the physical plates is important. First a write
sets the next literal, then the command assigned to that literal
acts on it. At the station the first write has just finished.
All entries to the west use the same schedule, independently of
their contents. Finite inputs padded by zeros and finite tables
padded by `0H` use common periodic backgrounds of length 169422
to the west and 485418 to the east.

The table is read in order. The delay selects the entry seen at a
fixed location and the remaining suffix. Earlier entries have already
executed. This gives an indirect read with a live continuation.
Rewriting an addressed table entry, revisiting it, and deriving an
unbounded control loop remain open. The all-time silence direction
applies when there is no successful probe. After a successful report
the station makes no promise about later words.

## Proof and replay

* [Query](../../../Rule30/GridRevisitPhaseDelayQuery.lean) proves the
  prefix timing, parity variant and infinite silence criterion.
  [QueryInput](../../../Rule30/GridRevisitPhaseDelayQueryInput.lean)
  installs the slots and proves the one-pin address law.
* [Jump](../../../Rule30/GridRevisitPhaseDelayJump.lean) handles
  arbitrary unary programs. [Lookup](../../../Rule30/GridRevisitPhaseDelayLookup.lean)
  proves the literal, operation, suffix and single-cell intervention.
  [Pins](../../../Rule30/GridRevisitPhaseDelayPins.lean) identifies each
  entry by one raw literal cell and four raw opcode cells. It proves
  common exteriors for zero-extended inputs and finite tables.
* The [station proof](DELAY.md) checks both report words before
  arrival, with all four opcodes allowed. Its
  [silent case](../../../Rule30/GridRevisitPhaseDelaySilent.lean)
  has no time bound.

The [replay](grid_revisit_phase_delay_jump.py) installs the initial
row without computing the address. Each `readings` pair contains
a literal and the result of its operation. These commands reproduced
the two runs in the table with AVX-512. Build `orbit_fast` first.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay_jump 1 1 01 01 --entry 157 1N --entry 158 0H --entry 159 11 --count 3
python -m research.general.grid_revisit.grid_revisit_phase_delay_jump 1 0 01 01 --entry 157 1N --entry 158 0H --entry 159 11 --count 2
python -m unittest tests/python/general/test_grid_revisit_phase_delay_jump.py
```
