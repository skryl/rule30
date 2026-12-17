# A signed timing counter and a recurring two-cell zero test

A single finite patch can now add to and subtract from an unbounded
integer. At a nonnegative count the same two data cells receive a
different operation according to whether the count is zero. A second
read on the same Rule 30 orbit uses the modified data. A finite
instruction list runs into a fixed periodic continuation which grows
the count without bound.

The instruction sequence here is supplied in advance. In particular,
the zero branch selects a local write, while the ordinary probe sends
a NOR of its programmed pair to the arithmetic unit. This leaves open
how to redirect a program indefinitely on the basis of the count.

## Encoding

Use ray coordinates throughout. Ray `j` at tick `t` means physical
cell `j+t`. Its update is

```text
H(x)[j] = x[j] XOR (x[j+1] OR x[j+2]).
```

Each card occupies 2,524 consecutive rays. A marker at ray `j` is
followed toward the left by the next card starting at `k = j−2524`.
The six cards are the four probe pairs, gain and spend. The compiler
uses paths through the [period-23 hidden tape](../hidden/README.md).
Every waiting card has the same two-cell seam clock of period 23 and
a body repeating every 46 ticks. The low marker is a 38-bit word
and the high marker a 33-bit word. Rays above the marker are arbitrary.

At a launch with marker bit `q` the entire waiting half-line is in
phase `23q`. Each remaining card has a literal copy of `q` at offsets
2,435 and 2,467. A passage emits a new marker `v` at `k` and leaves
every later card in phase `23v`. Waiting cells oscillate even before
contact with the marker. Arrival time selects their phase. It would
be incorrect to infer a signal reaching all distant cells immediately.

| Card | Outgoing v | Counter change d |
| --- | --- | --- |
| Probe A B | NOR(A,B) | 0 |
| Gain | 0 | q |
| Spend | 1 | q − 1 |

The passage lasts exactly `1932 + 23(v−q) + 46d` ticks. The two
23-tick terms cancel over a full instruction. Each instruction
begins and ends with marker zero.

| Instruction | First card | Second card | Change |
| --- | --- | --- | --- |
| `inc` | Probe 00 | Gain | +1 |
| `dec` | Spend | Probe 10 | −1 |
| `tAB` | Probe AB | Probe 10 | 0 |
| `sAB` | Probe AB | Gain | NOR(A,B) |

The initial marker starts at ray 0. A list of length `L` occupies
rays `−5048L` through `−1`. The right background above the marker
is blank. Below the list, even absolute instruction indices supply
`s01` and odd ones `s00`. This fixes both period (10,096) and phase
of the left background for every program. The bit patterns encoding
different A,B pairs can differ at other sites too.

## What the zero test reads and writes

Let `i` be a zero-based instruction index, `n` the signed sum of
earlier changes, and `j = −5048i`. The physical marker arrives at
`T = 3864i + 46n`. This holds through negative counts too.
For a probe at `n ≥ 0`, inspect the ordinary orbit at each time
`t = 3864i + 46r`, where `0 ≤ r ≤ n`. Write `z = [r = n]`.

| Tick | Ray | Value |
| --- | --- | --- |
| t | j − 1379 | A |
| t | j − 1380 | B |
| t + 2 | j − 3 | z |
| t + 2 | j − 2 | 1 |
| t + 1081 | j − 1379 | A XOR z |
| t + 1081 | j − 1380 | B XOR (NOT z) |
| t + 1081 | j − 1381 | z OR (NOT B) |
| t + 1082 | j − 1381 | A AND (B XOR z) |

At the nominal sample `r = 0` this is an exact zero test. Positive
counts select the lower cell for complementation. The upper cell is
selected at zero. The next tick uses both resulting cells. The
observations overlap in time and refer to the same two rays.
There is no externally inserted reset. For each finite initial list,
arbitrarily many consecutive positive observations followed by a zero
observation occur at a single later instruction on that very seed.

For `n > 0`, the last positive observation writes at `T + 1035`.
Call the two resulting cells `U = A` and `V = NOT B`. At `T + 1102`
the bit at `j−1412` is `(NOT U) AND V`. Its value agrees with the NOR
on the outgoing marker. The zero observation and this second read
are parts of one evolution.

## Causal checks

The following are separate intervention experiments. None is used
by the unedited run.

* Changing only the zero output at nominal tick `3864i+2` from 0 to 1
  selects the other cell at the first observation. The next marker
  arrives as if the count had been zero. All following cards remain
  usable.
* Replacing only U,V at the last positive write gives the same
  two-input rule `(NOT U) AND V` 67 ticks later for every one of the
  sixteen original and replacement pairs.
* On `s01`, changing just V from 0 to 1 changes that read to 1,
  selects the high marker, and adds one at the next gain. The later
  program is left intact. The full arithmetic redirect is proved for
  this case.
* On an enabled increment the next gain has a literal control copy
  which changed from 0 to 1. Clearing just this copy at gain launch
  suppresses the increment. On spend, changing the other copy
  toggles between a decrement and no change.

These results connect a computed delay to a physical address choice
and a written operand to a later arithmetic action. They do not yet
provide two independently controlled unbounded registers or general
access to old records behind the passing marker.

## Reproduction

```sh
python3 -m research quad_tally inc t10 s01 dec t01 s00 dec
python3 -m unittest discover -s tests -p test_quad_tally.py
lake build Rule30.Quad.GliderTallyReply
```

[The replay](quad_tally.py) builds the seed from the hidden-tape paths
and checks literal windows using the native light-cone runner when
available. [Tests](../../../tests/python/quad/test_quad_tally.py) include arbitrary upper
bits, a 24-unit delay, signed arithmetic and the interventions.

All proof names below are in `Rule30.Quad.Glider.Tally`.

* [Layout](../../../Rule30/Quad/GliderTallyLayout.lean) and
  [paths](../../../Rule30/Quad/GliderTallyPaths.lean) give the packed words
  and kernel-checked crossings. [Machine.step and Machine.memory](../../../Rule30/Quad/GliderTallyMachine.lean)
  establish marker handoff and the phase of the full waiting bank.
* [Machine.run and Machine.visit](../../../Rule30/Quad/GliderTallyProgram.lean)
  give the infinite execution and the fixed-time tests.
  [initial, left_period, tails, growth and unbounded](../../../Rule30/Quad/GliderTallySeed.lean)
  establish the finite input and unbounded family of observations.
* [Machine.increment, Machine.keep and Machine.charge](../../../Rule30/Quad/GliderTallyControl.lean)
  cover the arithmetic controls.
  [Pending.redirect](../../../Rule30/Quad/GliderTallyZero.lean) changes the zero output.
  [Pending.last and Machine.relay](../../../Rule30/Quad/GliderTallyReply.lean)
  cover the late read and the redirected addition.
