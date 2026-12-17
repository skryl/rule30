# An eight-tick NAND register with a growing word

A three-cell detector reads each decision continuously. The same two
register cells supply an input on the next pass. Every pass updates the
entire word and advances its rightmost one by eight sites. Reports do
not interrupt this evolution.

## Replay

    python3 -m research quick_clock --chain 1 0 1
    python3 -m research quick_clock --gate 6 1 0 1
    python3 -m research quick_clock --check --suffix 0x123456789abcdef
    python3 -m research quick_clock --word 0x2061b --rounds 120

The script computes the physical cone one tick at a time, checks both
detectors on every tick and independently updates the finite word.

## The recurring gate

At tick 8n, read sites 1 through 5 in physical order as q, q, A, B, C.
Require A = 0 whenever q = 0. Higher bits of the word are arbitrary.
Call NOT A AND NOT B AND C the operand u. The first two sites both
hold **NAND(q,u)** eight ticks later, and the condition on A is
preserved. A report at tick 8n+7 means that q and u were both one.
There are no reports at other clock phases. The detector is simply
000 on sites 0 through 2. Two consecutive passes cannot both report.

The intermediate ticks give other logic operations. Put R = B OR C.

| Phase | Value at site 1 |
| --- | --- |
| 0 | q |
| 1 | NOT q |
| 2 | q |
| 3 | (NOT q) AND B |
| 4 | q AND NAND(A,R) |
| 5 | (NOT q) AND B |
| 6 | q AND (A XOR R) |
| 7 | 0 |

When q is high, phases 4 and 6 give the complemented carry and the sum
of a half adder. A second detector, 111 on sites −1 through 1, reports
exactly the enabled sum at phase 6.

The initial controller at sites −7 through 0 is 11010101. From site −8
leftward repeat 1011111. Site zero then reads 11111110, repeated
indefinitely. Pack sites 1, 2, ... into a natural number, lowest bit
first, with zeros past the end. Valid starting words have residue
0, 3 or 7 modulo eight. On a word x with clock bit c one update is

    ((2*x) | c) ^ (x | (x >> 1))

A pass consists of eight such updates with the bits above. Every pass
is injective. The fixed-tail encoder places two ones followed by the
literal input starting at site 3. A terminal one after the input can
distinguish lengths. At every pass, the rightmost one advances exactly
eight places if one was present initially.

## Two consecutive NAND gates

Start with the low twenty bits of 0x2060b. Replace sites 5, 12 and 17
with a, b and NOT c respectively. Bits starting at site 21 are free.
Write p = NAND(a,b).

| Tick | Guaranteed physical result |
| --- | --- |
| 23 | Alarm precisely if a AND b |
| 24 | Sites 1 through 5 hold p, p, 0, 0, c |
| 28 | Site 1 holds p |
| 30 | Site 1 holds p AND c |
| 31 | Alarm precisely if p AND c |
| 32 | Sites 1 and 2 both hold NAND(p,c) |

No other alarm can occur before tick 32. The third input is still
available at site 5 when the first result reaches sites 1 and 2. The
ordinary next pass combines them. With a = 1, b = 0, c = 1 and a zero
suffix, the first twenty passes report at ticks 31, 71, 111 and 159.

## A programmable first gate

Choose one of sixteen layouts. The low 69 bits use the corresponding
entry of `Program.base` and three input cells. Set sites 22, 23 and 5
to a, b and c respectively. The bits from site 70 onward are arbitrary.
For opcode g, let p be bit a+2b of g. At tick 64, sites 1 and 2 both
hold p, and sites 3 through 5 give operand c. At tick 72, sites 1 and
2 both hold NAND(p,c). The detector reports at tick 63 exactly when p
is zero, and at tick 71 exactly when p AND c is one. These layouts may
also report earlier. For opcode 6, inputs 1, 0, 1 and a zero suffix,
the early reports occur at ticks 15 and 31.

The layout theorems also apply at any later pass where the relevant
prefix is present. The proofs do not show that an arbitrary sequence
of layouts is reachable.

## Lean

Import [QuickProgram](../../../Rule30/QuickProgram.lean). The main namespace
is `Rule30.Quick`.

* [QuickClock](../../../Rule30/QuickClock.lean) proves the phase update,
  reusing the one-tick word operation of [Watched](../../../Rule30/Watched.lean).
  [QuickLogic](../../../Rule30/QuickLogic.lean) proves closure, intermediate
  operations and exact whole-row recurrence.
* [QuickAlarm](../../../Rule30/QuickAlarm.lean) proves `Ready.cascade`,
  `Ready.reports`, `Ready.sums` and `Ready.separation`. Its `machine`
  gives the simulation of the word update and comparison.
* [QuickMemory](../../../Rule30/QuickMemory.lean) proves the fixed-tail encoding,
  growth, injectivity and eventual-report equivalence.
* [QuickCone](../../../Rule30/QuickCone.lean) tracks guaranteed agreement through
  OR updates. This permits a twenty-bit short layout with arbitrary
  suffix.
* [QuickChain](../../../Rule30/QuickChain.lean) proves `Chain.apart`, `staged`,
  `result`, `signals` and `reached`. [QuickProgram](../../../Rule30/QuickProgram.lean)
  proves `Program.apart`, `staged`, `output`, `readouts` and `reuse`.

The eight-tick clock continues through positive and negative results.
How to feed an unbounded program to these gates, or realize universal
computation in this word dynamics, remains open.
