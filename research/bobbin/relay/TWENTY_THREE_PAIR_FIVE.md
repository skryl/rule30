# Five physical labels and a one-bit command

The five labels below are **register values**. They do not mean
five Bobbin rules or five states of a universal Turing machine.
This construction acts on a real Rule 30 row. Its finite formula
compiler takes the Boolean formula as a program. Each input assignment
only changes designated cells, with tradeoffs in the number of copies
and spacing between instructions.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_five tables CCSCCMS
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_five lever 01011001
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_five fast 10
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_pair_five*.py'
```

The first two modes are compact. The compiler prepares later words
through earlier inverse carry histories. A change to a later command
can therefore change many initial cells. The last mode includes
explicit spacers. Try short words first as each extra command
increases the elapsed time by about a factor of ten. The tests replay
every generator and every old label in each compact mode, check the
whole finite transformation closure, and vary the two spaced controls
independently. The orbit sampler chooses the available accelerated
backend automatically.

## Physical labels

Ray `n` is site `t−n` at tick `t`. At a cut `n`, read successive
cells on ray `n−1`. The proof uses a three-symbol encoding of
neighboring raw cells, with symbol 2 denoting a high on that ray.
The four markers are the [meter](TWENTY_THREE_PAIR_METER.md) labels.
Label 4 places one complete pulse `Q = 200212201220` in front of
another marker.

| Value | Chronological marker | Raw bits on ray n−1 |
|---|---|---|
| 0 | 12202122 | 01101011 |
| 1 | 200212200020 | 100101100010 |
| 2 | 20020201222 | 10010100111 |
| 3 | 202121212 | 101010101 |
| 4 | Q then the specified marker | 100101100110 |

At the scheduled output cut one single raw cell is low exactly
for label 0. The longer traces above are diagnostics to identify all
five labels. All examples start at label 2 on the 16-ray header
`0xf47f`, with the low bit at ray zero.

## Complete five-label tables

In `tables`, label 4 is Q followed by marker 3. Each column gives
the new label for one old label. The pulse is part of the data.
Every row of this instruction set delivers the prescribed remaining
stock, independently of the previous label.

| Command | 0 | 1 | 2 | 3 | 4 | Ticks | Rays |
|---|---|---|---|---|---|---|---|
| S | 0 | 2 | 1 | 3 | 4 | 53 | 80 |
| C | 1 | 0 | 4 | 2 | 3 | 432 | 660 |
| M | 1 | 0 | 3 | 2 | 2 | 83 | 122 |

S and C generate all 120 permutations. M identifies just the last
two labels. Conjugating one directed merge by permutations lets us
identify any desired pair. Lean constructs each of the 3,125 functions
one output at a time and proves that an injective target uses no M.

## One bit chooses a permutation

In `lever` and `fast`, label 4 is Q followed by marker 1. This
change makes two different permutations available through one cell.
The stock after a single 354-ray lever has no dependence on the choice
when presented at the entry cut. Only its first ray holds that bit.
After 232 ticks the next cut receives the specified suffix exactly.

| Control | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| 0 | 4 | 1 | 0 | 3 | 2 |
| 1 | 2 | 0 | 1 | 4 | 3 |
| 001 | 1 | 0 | 3 | 4 | 2 |
| 101 | 2 | 3 | 0 | 1 | 4 |

The last two rows use three levers, in the displayed order. This
makes their 696-tick duration a multiple of the twelve-tick pulse.
These two permutations also generate the full symmetric group S₅.
The three modes have separate instruction sets. A bare transition
between the two encodings of label 4 is not assumed.

## Independent instructions and formula evaluation

The Lean compiler adapts a width-five Barrington program. It translates
a source command `X` into `000X001X0X0`, where each character selects
one triple. Constants and three copies of a source bit suffice. A
fixed prefix `01` initializes the control and a final `0` puts a false
result in label 0 and a true result in label 1. At the scheduled tick
one ordinary Rule 30 cell equals the Boolean answer. The same cut,
time and initial support apply to all assignments of that formula.

There are two independent input layouts.

* **One unsigned site per triple.** A sufficiently long passive spacer
  restores the entire remaining finite word, through a power-of-two
  return. Repeating that construction backwards gives iterated
  exponential growth in the script length. This is a proof of existence.
* **Singly exponential with signed copies.** After the triple, let
  `T` be the total elapsed time from the start. Put `T` 14-ray
  passive tiles before the next control. These tiles drive every
  possible earlier carry history into the same Q history, then the
  elapsed time is `10T`. Thus each slot of the initial word can depend
  only on its own command bit. Its first ray holds that exact bit.
  Other cells may contain more copies, the complement, or constants.
  The last triple needs no spacer. This is `fast` in the replay.

For the latter formula construction let `k = 2 + 11L`, with `L`
the length of the compiled Barrington program. The final tick `t`
satisfies `9t + 696 = 6960 × 10^k`, and at most `16 + 2t` cells
are needed. Both initial exteriors are blank. This large overhead
matters. Compact unspaced simulations give no single-site independence
guarantee for later controls.

The [three-label stream](TWENTY_THREE_PAIR_TRIO.md) has a linear-cost
one-site input interface and a live pulse count. It lacks the full
five-label permutation group used here. Neither construction implements
an unbounded, self-directed computation or a fixed halt alarm.

## Proof map

All filenames begin with
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPair`.

* `Five`, `FiveSwap`, `FiveCycle`, `FiveCycleRun` and `FiveProgram`
  establish the physical commands. `FiveTransposition` and
  `FiveCompile` prove completeness and the permutation specialization.
* `FiveLever`, `FiveLeverRun`, `FiveLeverTriple` and
  `FiveLeverGenerate` establish the second table and generate S₅.
* `FiveWash`, `FiveLeverPad`, `FiveLeverLiteral`, `FiveLeverScript`
  and `FiveLeverBoard` isolate all controls at time zero.
  `FiveLeverBoolean` compiles formulas.
* `FiveLeverFast`, `FiveLeverFastProgram`, `FiveLeverFastBoard`
  and `FiveLeverFastFormula` prove the faster layout, signed literal
  isolation, exact clock and finite blank-exterior formula theorem.
