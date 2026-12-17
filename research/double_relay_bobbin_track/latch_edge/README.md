# A right-edge marker makes two high pulses sufficient

[Edge.Script.pair](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeScript.lean)
proves a two-pulse halting test for **one fixed eight-rule program**.
The input alone specifies an arbitrary two-counter table, program
counter and two starting counters. Listen to any two consecutive
high Walker samples. Their time difference modulo seven must be
**5** on the prepared Queue or **3** on the literal finite seed.
A match implies a halt. Every halt produces matches arbitrarily late.

There is also a fixed-phase test. With delay divisible by seven,
look for phases **1 then 6** on the prepared Queue, or **4 then 0**
on the literal seed. For a known common delay, add it to both phases.
`Edge.Script.hits` and `Edge.Script.persists` prove those statements,
including an arbitrary start time.

The high dates refer to actual cells of Rule 30 read by an external
Walker. This requires the moving reader, including its work on low
commands. The recipient must receive every high in order with common
delay, even across arbitrarily long gaps. The proof does not connect
the Walker to an autonomous receiver.

## Why a second pulse is enough

The [Duo padding](../latch_duo/README.md) isolates
one particular transition of the original eight-phase Latch. A match
forces an original high in phase 4, then the next high fourteen
commands later. [Edge.witness](../../../Rule30/DoubleRelayBobbinTrackLatchEdge.lean)
then forces the final bit of a selected sweep to be **zero**.
Nonhalting runs of this compiler have a **one** there on every
selected sweep.

The distinguishing bit comes from inside the changing tape. Let B be
the compiler base, N the bank length and D the stride selected by the
current word length. Mark every bank position congruent to 2B modulo
4B with a one. [Edge.same](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeMark.lean)
shows that each previously assigned site on this progression already
carried a one. Ordinary frame reads therefore remain valid. The bank
ends in a zero, which the Latch supplies automatically when expanding
its last payload bit.

Append **one complete marked bank** after the final frame of the
initial word. At every subsequent macro step there is a nonempty
sequence of such banks. Its length is a multiple of the stride and
cannot affect the choice of the next sweep. At the frame boundary
the selector is exactly D/4 from the first selected position inside
the first trailing bank. The relevant reads per bank are

| Sweep | D | Read positions inside bank | Value | Bit at N − D/4 |
| --- | ---: | --- | :---: | :---: |
| Ordinary | 8B | 2B mod 8B | 1 | 1 |
| Broadcast with flag | 16B | 4B mod 16B | 1 | 1 |
| Halt | 2B | B/2 mod 2B | 0 | unused |

[Edge.stripe and Edge.flag](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeStripe.lean)
check these positions. On either live sweep, every trailing bank
produces N/D further banks. On a halt, the same region produces
only zeros, just like the ordinary frames. The length of the train
is never supplied by the input or by an outside clock.

For D = 2^(h+2), the full length is D·t + D/4. After h+1 halving
sweeps, the final bit in the selected word came from D/4 places
back from the right edge, hence from the last marked bank. The
[simulation](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeSimulation.lean)
both preserves the controller step and retains that exact bit.
[Edge.safeLast](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeLast.lean)
propagates the argument through arbitrarily many live steps. On
a halt the old all-zero convergence theorem applies, giving the
two-high signal repeatedly.

## Size and replay

Script uses B = 4,096 and N = 12,885,098,496. With the Duo padding
the eight appendant lengths are

```
20  20  24  24  20  206161575940  0  0
```

The total is 206,161,576,048 bits. The new input tape length is
three times the old `Latch.Script.tape` length plus 309,242,363,904
bits. The counts include the extra trailing bank, which is present
even on an immediately halting input.

```sh
python3 -m research double_relay_bobbin_track_latch_edge --limit 8
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_edge.py'
```

The replay stores repeated banks and concatenations symbolically.
Each sweep through n X records costs 44n commands plus sixteen per
extra payload record in the Y generation. On the one-instruction
halt example, the last retained bits are 1, 1, 1, 1, 0, 0 through
the singleton. The example reaches that singleton after
2,584,388,300,991,362,439,726,104,828,267,434,563,720 padded cyclic
commands. A one-instruction increment loop keeps producing marked
banks. The tests also materialize small banks and check all legal
projections and the actual uncompressed selector. The symbolic
counts measure cyclic commands, not elapsed Rule 30 ticks.
