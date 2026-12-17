# A mixed, growing cyclic tag tape with a fixed spatial alarm

[Growth.certificate](../../../Rule30/PentaTollEastStrikeGridFifoGrowth.lean)
proves a `CTS.Certificate` for **every finite input word** to the
two-rule program `1111000, ε`. On any even phase a high appends
`1111000`. Odd phases and low symbols produce nothing. The rule
advances after every command. The block length seven changes the
phase seen by the next block.

The same proof handles any positive even number of phases. Each even
phase has its own positive number of copies of `1111000` to append.
[Growth.grows](../../../Rule30/PentaTollEastStrikeGridFifoGrowthLaw.lean)
shows that a surviving tape has length at least `7*(n+1)` after
`m+7*n` commands, where `m` is the original length. The singleton
input `1` already gives unbounded growth on one fixed Rule 30 orbit.
The input `0` differs at exactly one initial cell and halts.

## What the fixed sensors see

All programs and words share a 728-bit western period, the all-zero
eastern period and the same physical [Plate](../../../Rule30/PentaTollEastStrikeGridFifoAlarm.lean).
It checks a single word on sites −118687 through 7 at every tick.
There is no external trigger. The head can separately be read at a
command boundary by a three-site Boolean function.

    if x(−1) then x(−16) else x(7)

Let `B = 524288` and let `N = 7*(floor(m/7)+1)`. The command starts
are at slot `k` for `k ≤ m` and at slot `N + (k−m−1)` thereafter.
Each slot lasts B ticks. The first generated symbol lasts one to
seven slots. All other symbols last one slot.

| Input outcome | Complete list of raw Plate hits |
|---|---|
| No high at an even input position | `B*k+69537` for `m ≤ k < N` |
| Some high at an even input position | None |

The first hit is strictly after the queue empties, including on the
empty input. There are exactly `N−m` hits, hence one to seven total.
A listener arriving after the final hit will miss the report.

[Uniform.certificate](../../../Rule30/PentaTollEastStrikeGridFifoUniform.lean)
also establishes the earlier program `11, ε` on the very same
installation with the two-site head `x(−1) OR x(7)`. Its physical
command starts are at slot `k` for every k.

## Installation and causality

The logical prefix uses the next literal, the parity of its position,
and an end marker. The initial first bit goes directly to site 7.
An occupancy flag at site 2 is updated by a physical OR on even slots.
[Spool](../../../Rule30/PentaTollEastStrikeGridFifoSpool.lean) prepares the
west by inverse Rule 30 synthesis of those commands followed by enough
reference slots to reach N. This procedure has no source-run or
halting test. The inverse synthesis is a separate calculation from
the finite transduction that lists the commands.

At slot N the whole negative half-line is the protected
[Siren field](../../hidden_tile/siren/README.md) translated by 88 sites. Its right
edge at site −1 is high at every subsequent slot boundary. The
[carrier check](../../../Rule30/PentaTollEastStrikeGridFifoGrowth.lean)
proves that site −16 then cycles through `1110001`, giving the rest
of the first generated block followed by complete blocks. The common
initial west follows from the synchronizing `010` in every phase of
the field. The finite patch has at most `34603008*(m+7)+824` cells.
The [anchor proof](../../../Rule30/PentaTollEastStrikeGridFifoAnchor.lean)
also excludes every false alarm during the transition and thereafter.

[Warm.correct](../../../Rule30/PentaTollEastStrikeGridFifoWarm.lean) and
[Growth.warm](../../../Rule30/PentaTollEastStrikeGridFifoGrowth.lean) tolerate
arbitrary initial data from site 8 all the way to the east. All head
values and all alarm times persist. The default installation places a
single extra high at site 8 for the optional reconstruction below.

## Exact data and the remaining limitation

[GrowthRecord](../../../Rule30/PentaTollEastStrikeGridFifoGrowthRecord.lean)
proves that the entire tape and phase at every generated command
can be recovered from the current strip

    [454724, 8+B*r]

where `r` is the current raw slot, identifiable from the rightmost
high at `8+B*r`. Every former packet bit can be recovered from a
finite portion of the east by the [triangular inverse](../../../Rule30/PentaTollEastStrikeGridFifoLedger.lean).
A [finite instruction test](../../../Rule30/PentaTollEastStrikeGridFifoInspect.lean)
identifies the end of the input. The decoder reconstructs the
original word and obtains the exact block multiplicity using the
chosen rule table. Neither earlier rows nor the initial word need to
be supplied. The detector and head test do not run this decoder.

The reachable generated tapes are repetitions of one fixed word
with possibly a partial leading block. The order of production does
not affect the generated stream. The same orbit supports different
multiplicities under different interpretations. After the handoff
the physical head cycles independently of multiplicity. This is a
growing decoded queue with literal physical heads, a finite control
bit and a fixed alarm. It leaves open feedback in which the order
or number of pending generated symbols changes a future decision.
The family is decidable by inspecting the original even positions.

## Replay

```sh
python -m research penta_toll_east_strike_grid_growth 1 --steps 37
python -m research penta_toll_east_strike_grid_growth 00101 --weights 3 1 2
make orbit_fast preload_fast
python -m research penta_toll_east_strike_grid_growth 1 --steps 37 --raw
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_growth -v
lake build Rule30.PentaTollEastStrikeGridFifoGrowthRecord
```

The [replay](penta_toll_east_strike_grid_growth.py) compares the literal
queue with the head sequence. Raw mode evolves each exact Grid light
cone through the last reference slot. It then uses the independently
generated 14-tick column table for the protected field. The
[tests](../../../tests/python/penta_toll_east/test_penta_toll_east_strike_grid_growth.py) check both
weight patterns for every input of length at most eight, the field
updates, and all 14 possible alignments of the short terminal test.

The [noncommuting extension](../strike_grid_order/README.md)
covers `1010,000`. The order of generated blocks can then determine
whether the same fixed spatial detector fires.

[Echo](../strike_grid_echo/README.md) gives a separate
five-sample periodic prompt test and two moving readouts that can
join arbitrarily late on the same orbit.
