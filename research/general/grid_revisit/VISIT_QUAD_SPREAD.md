# From a live result to two later register cells

A four-bit register reads an unbounded incoming pulse count. During a
positive run it writes a Boolean result into one cell. After two full
operations that result is present in C. After three it is present in D
and participates in the E update. The remaining countdown and terminal
marker are still in place.

## Direct test

The initial row is finite with blank exteriors. It has a 16-cell header
that selects the terminal bit H, `8193+u` copies of the same 56-cell
record and a 42-cell register preparation. Here u is any nonnegative
integer. H is the initial cell at site −9. The first register read
at tick 8 gives BCDE = B, C, 1, 0 and command K=2. As in the
[four-bit register](VISIT_QUAD.md), relative ray j means ordinary site
`t − n − j` at tick t with `n = 16 + 56(8193 + u)`.

| Tick | Relative ray | Cell |
| --- | --- | --- |
| 54 | 39 | Z = B XOR C |
| 196616 | 39 | Z |
| 294920 | 40 | Z |
| 294920 | 41 | Z XOR (¬B AND C) |

In the natural execution, the last value simplifies to B AND ¬C. A
separate intervention changes only the generated cell at tick 54. All
three later readings then flip. The incoming count is independent of
the flip. Three full operations have consumed 24,576 pulses. At tick
294912 exactly `3(u+1)` full pulses remain before the same marker H.

The [second gate](VISIT_QUAD_SECOND.md) can supply this test. Whenever
its first computed value is low and its gap is at least 24,576, these
same three operations run using the count it generated.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_spread
python -m research.general.grid_revisit.grid_revisit_visit_quad_spread --flip
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad_spread.py
```

The native tests cover all eight HBC assignments and both natural and
edited runs. For HBC=010 and u=0 the observed BCDE words are as follows.

| Tick | Ordinary | Invert only Z |
| --- | --- | --- |
| 8 | 1010 | 1010 |
| 98312 | 1011 | 1100 |
| 196616 | 0110 | 0010 |
| 294920 | 0011 | 0100 |

## Arbitrary visits and a later handoff

The longer family preserves the same register and the next r cells of
an independent operand. It uses a conservative spacing of
`L = 2^(192+r)` pulses. This is a sufficient return time from the
triangular action of one pulse on a finite strip. It is much larger
than the small direct replay above.

Start with `L·i+1` copies of the 56-cell supply, a fixed western
preparation and blanks on both sides. After 12 setup ticks the field
contains `3i·L+2` pulses and marker H. At any visit j with `0 ≤ j < 3i`
the raw result at `12+12Lj+54` feeds all three later readings in the
table. The natural run ends the count with a new standard marker

```
M[C XOR (H AND B)]
```

and the first r requested cells of the next operand intact. Assigning
the value z to the one generated cell at this visit gives

```
M[z XOR (¬H AND B)]
```

with exactly that same next operand. This assignment is only a causal
test. No input changes are needed for the ordinary result.

The reason is local. The 46 trits driving the strip at ray 39 agree
across a continuing train and its terminal marker, except possibly the
last trit. On a low marker with B high its final change flips ray 39
while leaving every later ray alone. The entire finite prefix recurs
under L pulses, including in the diagnostic run. Consequently an early
single-site change reappears at the eventual terminal read.

## Lean and limits

* [Copy](../../../Rule30/GridRevisitVisitQuadPulseCopy.lean) gives
  the effect of an assignment on every later operation within the
  pulse budget.
* [Spread](../../../Rule30/GridRevisitVisitQuadPulseSpread.lean) and
  [SpreadLoad](../../../Rule30/GridRevisitVisitQuadPulseSpreadLoad.lean)
  give the causal formulas, independent remaining count, finite input
  and connection to the previous generated gate.
* [Recall](../../../Rule30/GridRevisitVisitQuadPulseRecall.lean)
  proves the 46-trit comparison and the action of a full return.
  [RecallEdit](../../../Rule30/GridRevisitVisitQuadPulseRecallEdit.lean)
  follows a single-site change through that return.
* [RecallRun](../../../Rule30/GridRevisitVisitQuadPulseRecallRun.lean)
  proves the later contact and terminal handoff from any active visit.
  [RecallLoad](../../../Rule30/GridRevisitVisitQuadPulseRecallLoad.lean)
  supplies the finite rows.

The register has a fixed command sequence. Every complete operation
spends an externally supplied number of pulses. The handoff follows
exhaustion of that count. A dynamically chosen next unbounded arithmetic
operation and a universal-machine reduction remain open.
