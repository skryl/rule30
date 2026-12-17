# Two writable bits on one Rule 30 orbit

A finite program chooses **any function of two bits with two output
bits** at each instruction. The resulting two cells supply the next
instruction. Both survive independently. After the program ends, each
update copies the second bit into the first and writes the NAND of the
old pair into the second. The two periodic backgrounds stay fixed across
all programs, input pairs and execution lengths.

[Physical theorem](../../../Rule30/Dual.lean) · [Packet invariant](../../../Rule30/DualOrbit.lean)
· [Arithmetic](../../../Rule30/DualAdder.lean) · [Replay](dual.py)

The [one-register machine](../twin_relay/README.md) takes its second operand from
the initial program. Here both operands can come from the previous
result. A third, fresh cell can select a write, take part in a full
adder, or supply the right input to a Rule 30 gate.

## Following the two cells

Pair `ab` means first register `a` and second register `b`. In an
opcode byte the two bits at positions `2j, 2j+1` give the new first
and second registers for `j = a + 2b`. So `A0` clears only the first,
`EE` sets only the second and `7A` performs the repeating update.

```sh
python3 -m research dual --start 10 --ops A0EE7A --more 2
```

| Input rays | Input | Byte | Four writes on the next pair | Next pair ready at tick |
| --- | --- | --- | --- | --- |
| 12, 32 | 10 | A0 | 00, 10, 11, 00 | 2²⁹⁶ − 6 |
| 82, 102 | 00 | EE | 00, 10, 01, 01 | 2⁴⁴⁰ − 12 |
| 152, 172 | 01 | 7A | 00, 10, 01, 11 | 2⁵⁸⁴ − 18 |
| 222, 242 | 11 | 7A | 00, 10, 11, 10 | 2⁷²⁸ − 24 |
| 292, 312 | 10 | 7A | 00, 10, 01, 01 | 2¹⁰¹⁶ − 30 |

Ray `i` means site `t−i` at physical tick `t`. Number instructions from
zero. At stage `k` take `i = 70k`. Read the input at offsets 12 and 32,
the 30 instruction cells at offsets 40 through 69 and the two outputs
at offsets 82 and 102. These outputs become the next inputs.

The [clock](../../../Rule30/DualClock.lean) uses tick zero for sample zero, then
tick `2^(152+24r) − r` for sample `r`. Stage `k` starts at sample
`6k`. If the answer is `cd`, samples `6k+3` through `6k+6`
[write](../../../Rule30/DualWrites.lean) exactly `00, 10, (!d)1, cd`.
Each sample follows from the prefix return of the right-moving frame.
The replay computes the corresponding [inverse scans](../ring_scan/README.md).
The dates are fixed independently of the data and grow exponentially.

## What allows repetition?

A block of three scans has a triple of incoming carries, each cold,
warm or hot. Write these as 0, 1 or 2. The first three scans round
off the old instruction. The next three generate the new pair.

1. The active 40-cell register word may be any of four output labels
   with just its two register cells set to the input values. For every
   one of the 27 incoming triples it produces the same `current` triple
   for that pair. The label and all earlier history can vary.
2. The [opcode table](../../../Rule30/DualWords.lean) supplies 256 distinct
   30-cell words. Starting at `current`, each word exits in 020. Its
   emitted 30 cells steer the second group of scans from **any**
   incoming triple to `next` for the computed answer.
3. At this cut the first three scans have exposed the fixed 40-bit
   word 630571666023, least significant bit first. Starting at `next`,
   the second three scans write the corresponding label and exit
   in 100. That shared exit lets one initial encoding of the remaining
   program work for every possible answer.

| Pair | current | next | Output label as an integer |
| --- | --- | --- | --- |
| 00 | 002 | 212 | 28418207376 |
| 10 | 020 | 221 | 28418207822 |
| 01 | 221 | 020 | 30743053234 |
| 11 | 202 | 202 | 30743049723 |

The kernel [checks the table](../../../Rule30/DualCheck.lean) with
[256 parallel bit positions](../../../Rule30/DualPack.lean) and verifies the
[label properties](../../../Rule30/DualHand.lean). The [transfer](../../../Rule30/DualBlock.lean)
restores the whole unused instruction stream. Induction then proves
the result for every stage. Each instruction adds 70 rays to the
layout. Preparing six scans of its tail uses at most twelve preceding
rays. Consequently a list of length `n` needs changes only in the
first `40+82n` rays of the standard background. The infinite default
stream has a finite recurrence of order 82, so a repeat can be found
by storing successive 82-bit windows. Its onset plus period is at
most `2^82`, before adding the 40-cell register. See
[the recurrence](../../../Rule30/DualPeriod.lean),
[the fixed tail](../../../Rule30/DualStock.lean) and
[the finite encoding](../../../Rule30/DualEncoding.lean).

## Selecting an instruction with one raw operand

For each row of the table the two 30-bit words differ at **one**
cell of the sampled instruction. Its value is `x`. The indicated
offset is measured from the beginning of the 30-bit word.

| Operation | Offset | Byte if x = 0 | Byte if x = 1 | New pair |
| --- | ---: | --- | --- | --- |
| Write first | 17 | A0 | F5 | x, b |
| Write second | 23 | 44 | EE | a, x |
| Shift right | 23 | 50 | FA | b, x |
| Shift left | 20 | 88 | DD | x, a |
| Conditional NAND | 11 | B5 | E4 | if x then a else NAND(a,b), b |
| Add | 20 | C1 | BC | complement of sum bit, carry bit |
| Rule 30 | 13 | 8D | 9C | b XOR (a OR NOT x), a |

At instruction `k` a change of this operand is confined at initialization
to its ray and at most `12k` further rays. At execution it changes just
that operand throughout the observed prefix. [Two switches](../../../Rule30/DualPanel.lean)
at word offsets 2 and 13 also choose four maps with 28 common bits.

For addition, alternate a write of A into the first register and an
addition using a fresh bit of B. The second register carries between
digits. The next label at offset 9 gives the uncomplemented sum bit.
[Adder.total](../../../Rule30/DualAdder.lean) proves the integer equation for
every width. The sum bits are sampled at successive stages.

```sh
python3 -m research dual --add 347 829
```

The ten low bits are 0010011000 and the carry is one, giving 1176.

## Ordinary runs and diagnostic changes

The transition equations use ordinary, unedited runs.

* To compare ordinary runs, [change the starting patch](../../../Rule30/DualPatch.lean)
  on rays `70k+12` through `70k+32+12k`. At stage `k` just the two
  register cells can differ in the observed prefix. Every later
  instruction uses the substituted pair and the original program.
  In the default loop the three nonzero choices remain
  [pairwise distinct forever](../../../Rule30/DualCycle.lean).
* In a [diagnostic copy](../../../Rule30/DualTouch.lean) change either or both
  registers at stage `k`. One can also [replace the single operand](../../../Rule30/DualPorts.lean)
  at the same sample. Any prescribed number of subsequent updates can
  be tested by enlarging the clock exponent by `72h` in advance for
  a horizon of `h+1` instructions. This changes observation times only.

## Independent checks

```sh
python3 -m research dual --check --more 0
python3 -m research dual --set 3 01
python3 -m unittest discover -s tests -p test_dual.py
g++ -std=c++17 -O3 tests/native/dual_replay.cpp -o /tmp/dual_replay
python3 -m research dual --cases | /tmp/dual_replay --direct
lake build Rule30.Dual
```

For all 1,024 byte/input combinations the [C++ check](../../../tests/native/dual_replay.cpp)
solves the forward equation on 110 rays and checks all four writes.
The optional direct check runs **8,589,934,592 ordinary forward ticks**
for byte 3A and input 00. The first 103 rays return at that time.
The check compares the entire prefix at each of the last six ticks
and at return. The output six ticks before return is 01. This
shorter return works for that example. The Lean proof supplies the
uniform schedule.

## Remaining limitation

The live pair is two bits. After a finite program, the nonzero pairs
cycle `11 → 10 → 01 → 11`, and `00` enters that cycle. The next
instruction is prearranged. Universality requires access to a growing
amount of stored data under control of the running computation.
