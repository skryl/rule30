# Three writes survive an arbitrary older stream

The cyclic tag table is **(1, 01, 11, ε, 01, 0)**. Supply three bits
`abc` followed by any number of six-bit blocks `d00000`. Choose each d
independently. A one appends the current word to the back. A zero simply
departs. Each deletion advances the phase.

[Toggle](../holly_toggle/README.md) computes the first three write
decisions at site 1,184. Their ticks are 66,987, 136,524 and 206,061.
The writes wait behind every original block. After the original input
is consumed, eight different generated tapes are possible. A fixed
local test identifies actual exhaustion on every run.

| abc | Generated tape | Further steps until empty |
| --- | --- | ---: |
| 000 | ε | 0 |
| 001 | 11 | 7 |
| 010 | 01 | 7 |
| 011 | 0111 | never |
| 100 | 1 | 1 |
| 101 | 111 | 13 |
| 110 | 101 | 4 |
| 111 | 10111 | 10 |

## The crossing

Let P = 69,537 ticks. The three slots at turn k are the complement
of site 4 and the values at 6 and 7, read at tick Pk. Read the
admission pin at site 1,184 on tick Pk + 66,987. Each return shifts
the slots and adds the new admission. Start with `a b (NOT c)`.
The first three admissions are exactly `a b c`.

On turn 3 + 6j the slots are again `a b c`. The pin computes
`a XOR d` using the free bit of block j. Three turns later the slots
are `(a XOR d) b (NOT c)`. A second use of d restores a. The original
d lies under the empty appendant and the other five original bits are
zero. Together they issue nothing. The three earlier writes survive
the whole block on the same trajectory.

With n blocks, turn L = 3 + 6n begins the generated tape. The same six
Boolean tables repeat from there on every run, independent of abc, d and
n. They are masks `e0 d0 52 4a 34 02` in hexadecimal, using Toggle's
bit ordering. A phase and three-bit code determine the entire generated
tape. The live cycle is

```text
slots  011 → 110 → 101  → 010  → 100  → 001 → 011
tape  0111 → 111 → 1101 → 1010 → 0101 → 101 → 0111
```

## A fixed alarm independent of the decoder

Before L a zero triple can represent three pending decisions. A single
missing high would give false reports. Test the 18,080-tick vertical
Holly word at site −850 twice, with starts 208,611 ticks apart. The same
two observations can instead use Holly's spatial pattern at those ticks.
Both tests accept exactly the starts Pk + 965 where the actual cyclic tag
tape is empty at turn k. The two-window test can start at any tick.
It uses neither the stream length nor a phase counter.

The reason is local. To see 000 again after three shifts from 000, all
three admissions must be zero. Before L every such interval includes
a mandatory inversion before the original tape ends. Once the generated
code takes over, 000 is exactly empty and remains empty.

## What scales

The old input can be arbitrarily long. Its free digits enter through
the initial controller, each encoded at two positions. The simulation
stores **three independent generated decisions**. The generated queue
has a finite codebook. Increasing the old input length does not increase
the number of newly generated choices that can be retained. For each
older stream the eight inputs share periodic exteriors. The western
exterior can depend on that stream. Universality remains open.

## Check the construction

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_span 011 1 --extra 6
python -m research hidden_tile_holly_span 000 --extra 4
SPAN_FULL=1 python -m unittest discover -s tests -p test_hidden_tile_holly_span.py
```

The finite replay compares one raw Rule 30 cone with an ordinary cyclic
tag interpreter. It scans the entire sensor column and reports starts for
which both windows have finished. The infinite proof is in Lean.

- [Source](../../../Rule30/HiddenTileHollySpanSource.lean) proves the older blocks
  pass and identifies every resulting suffix.
- [Code](../../../Rule30/HiddenTileHollySpanCode.lean) checks each reachable
  phase and slot transition against the ordinary tag update.
- [Control](../../../Rule30/HiddenTileHollySpanControl.lean) proves retention
  for arbitrarily many blocks and the repeated six-table controller.
- [Alarm](../../../Rule30/HiddenTileHollySpanAlarm.lean) proves both local tests
  at all times and equivalence with source halting.
- [Orbit](../../../Rule30/HiddenTileHollySpanOrbit.lean) proves the three writes,
  the crossing, the live cycle and periodic installation.
