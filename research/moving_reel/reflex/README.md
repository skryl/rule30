# A selected word feeds a second gate

[Reed](../reed/README.md) sends a physically selected counter
word to site 6. Here **every selected bit directly drives another
selection**, on the same Rule 30 trajectory. A complete pair of X
tests can use this path. The second result is a canonical counter
word and its alarm is exact at all times.

## Two tests

Take a table with the following three entries. The four final
targets are unrestricted, including halts, loops and repeated labels.

| Current label | Instruction | Positive exit | Zero exit |
| --- | --- | --- | --- |
| Q | Test and decrement X | N | Z |
| N | Test and decrement X | A | B |
| Z | Test and decrement X | C | D |

The input is the [Needle](../needle/README.md) word
`X^M Y^K Q`, with `M = 2^x` and `K = 2^y`. Each X independently
becomes one X and each Y becomes four Ys. The installer looks up
the two levels of exits at the final label Q and writes them in
the order `A C B D`. It supplies both veto clocks and the halt
flag of every possible exit. There is no supplied register test,
branch choice or successor configuration.

The first veto alternates by frame. Its surviving letters are
exactly the **raw input to the second instruction**.

| Initial X | Surviving X tokens | Surviving Y tokens | Exit pair | Final label |
| --- | ---: | ---: | --- | --- |
| 0 | 1 | 2K | C D | D |
| 1 | 1 | 2K | A B | B |
| At least 2 | M/2 | 2K | A B | A |

When X was zero, the single raw X reverses the phase for all
following symbols. Only C and D survive. On a positive X the first
test leaves A and B. The second veto alternates every two raw
frames, so it alternates on the survivors of the first gate.
Both vetoes are implemented by cell evolution. Both outputs can
be read by taking every present frame, without a parity filter.

## Where the bit goes

Each slot takes 77 ordinary ticks and restores the western
continuation and the eastern interface. In the diagram `b` is
the input bit, `c` the first veto and `u` the second veto.

```text
Tick         Site 5             Site 6                Site 7
 32            b
 36            c
 41            1                R = b AND NOT c         1
 42            u                0                       NOT R
 43            1                R XNOR u                NOT R
 44                             R AND NOT u
```

At tick 41, for a fixed second veto and continuation, the entire
row through site 5 is identical across the four choices of b and c.
[The relay proof](../../../Rule30/MovingReelReflexRelay.lean) derives the
next value directly from local Rule 30 updates. In a separate
diagnostic, clearing only a selected high at tick 41 when the
second veto is low also clears the second output. Ordinary runs
use no edits.

The alarm looks for the 24-bit word `0xd55554` (low bit first)
at site −17 twice, 77 ticks apart. It is triggered exactly by a
surviving flagged label. This can also be read from a single
fixed window covering sites −94 through 83. No timer, moving reader
or instruction index is part of the detector.

## Verification and scope

[Reflex.handoff](../../../Rule30/MovingReelReflexFork.lean) proves the
intermediate spelling. [Reflex.intermediate, uses, successor and
halt](../../../Rule30/MovingReelReflexRun.lean) prove the two live outputs,
their bitwise dependence and the alarm criterion. The same file
proves injectivity through an archived copy of the input in erased
frames. [Reflex.exactTimes](../../../Rule30/MovingReelReflexAlarm.lean)
classifies all possible alarm times, including after exhaustion.

An input of n letters needs at most `8n+4` frames. With m program
labels each frame uses `2*(floor(log2(m+2))+2)+3` slots. For L
slots the initial patch lies within `[−17−2464L,16]` between fixed
period-143 backgrounds.

The example program halts after the pair exactly when X started
at one. With Y initially zero, that case takes 30,030 ticks for
the full pair and the alarm starts at tick 28,072.

```sh
lake build Rule30.MovingReelReflexRun
python3 -m research moving_reel_reflex --x 1 --edit
python3 -m unittest discover -s tests -p test_moving_reel_reflex.py
```

The native replay samples every tick through the requested
interval. Use `--full` to reconstruct the full proven patch. The
optional edit checks one separate counterfactual trajectory.
Permanent silence on live exits follows from the proof.

This is a pipeline with two prepared veto clocks and two levels
of table lookup. It does not yet recirculate the final word for
a third instruction, or handle an unknown number of tests.
