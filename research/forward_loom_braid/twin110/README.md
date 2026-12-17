# Two live inputs to a Rule 110 gate

A 12-cell station stores two data bits **A and B** at offsets 11 and
7. Each new instruction uses the cells that the preceding instruction
produced. One Rule 30 orbit can run any mixture of the two kinds of
instructions below.

| Instruction | Next A | Next B | Ticks | Shift |
| --- | --- | --- | ---: | ---: |
| AND | B | A AND B | 16 | −8 |
| NAND | B | A NAND B | 16 | −8 |
| COPYc | Rule110(A,B,c) | c | 32 | −19 |
| NOTc | Rule110(A,B,c) | NOT c | 32 | −19 |
| ORc | Rule110(A,B,c) | B OR c | 32 | −19 |
| NORc | Rule110(A,B,c) | B NOR c | 32 | −19 |

Here c is a bit on the control tape. For example, `NOR1` exposes a
third input equal to one, then computes both Rule110(A,B,1) and
B NOR 1. The cells for A, B and c can each be replaced independently
in a diagnostic rerun. Both answers then follow the assigned triple
for all eight choices, and the rest of the tape remains usable.

## Feeding two computed bits into Rule 110

```sh
python -m research forward_loom_braid_twin110 00 NAND NAND NOR1
python -m research forward_loom_braid_twin110 00 NAND NAND NOR1 --index 2 --replace 0--
python -m unittest discover -s tests -p 'test_forward_loom_braid_twin110.py'
```

Starting from 00, the first NAND computes 1. The next NAND moves that
answer to A and computes 1 in B. At tick 32 the two earlier answers
are now at sites −5 and −9. At tick 52 the third input is at site
−22. At tick 64 the Rule 110 result is zero at site −24. Changing
any one of those three cells makes that result one. These interventions
are causal tests. The ordinary run proceeds without intervention.

The same western tape also works with different starting bits. After
**3k+2** NAND instructions, for any k ≥ 0, one final `NOR1` has the
following behavior.

| Initial pair | Earlier NAND answers | Rule 110 inputs | Rule 110 output |
| --- | --- | --- | --- |
| 00 | 11 | 111 | 0 |
| 01 | 10 | 101 | 1 |
| 11 | 01 | 011 | 1 |

The two input registers now carry computed answers, and both matter.
The three reachable pairs above are correlated. A fixed two-NAND
prefix cannot supply four independent combinations. Any pair can still
be installed directly at the start, or assigned at a physical contact.

## Physical layout

At tick T with origin J the word at J through J+11 is
`16+2048*A+128*B`, lowest bit first. The first turn starts at T=J=0.
For a long instruction the third input is at (T+20,J−6), the Rule 110
answer at (T+32,J−8), and the second answer at (T+32,J−12).
Both answers are the next station's physical input cells.

Each short instruction uses a 24-bit command over 16 ticks. The words
for AND and NAND are 12241524 and 12241622. Each long instruction
starts with command 7673154, width 23 over 13 ticks. It then takes
the indicated 28-bit command over 19 ticks.

| Command | c=0 | c=1 |
| --- | ---: | ---: |
| COPY | 97102713 | 121400185 |
| NOT | 97102752 | 121400224 |
| OR | 88648790 | 128046513 |
| NOR | 88648857 | 128046439 |

Start y at zero. For each command of width w, duration t, and word q
set `y = _evolve((y << w) | q, t)`. If W is the sum of widths and D
is the sum of durations, install `preload(word(y, W), D, (0,), "auto")`
at sites −W through −1. Both exteriors are free. The tape depends on
the instructions alone.

## Proof map and remaining gap

The Lean files `Rule30/ForwardLoomBraidTwin110*.lean` use the namespace
`Rule30.ForwardLoom.Braid.Twin110`.

- `Gate` and `Check` prove all finite transitions and western guards.
- `Turn` and `Pins` establish independent substitutions and both outputs.
- `Program` permits arbitrary mixed instruction sequences on one orbit.
- `Period` proves finite installation and a common periodic western
  tail for eventually periodic commands. Its period may depend on the
  commands.
- `Feed` proves `Program.replaced`, `Program.ruleAt` and `twoNands`.
  Any suffix still runs after changing the three cells at a long
  instruction. The two NAND answers feed the same physical Rule 110 gate.

This is a two-bit moving computer with one remaining preloaded input
to each Rule 110 operation. It needs a way to bring in a third
computed input, preserve arbitrarily much data, and route earlier
outputs across unbounded layers. Universality and a universal physical
halt signal remain open.
