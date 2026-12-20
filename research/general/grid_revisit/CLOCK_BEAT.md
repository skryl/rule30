# A register that reports through a break in its heartbeat

Put a counter program on a Rule 30 row. From tick zero, read the cell
at **site 0**. Until the answer arrives its output repeats
`100010011001`. The first appearance of **101** marks the answer.
Save the value at **site +4** from the *start* of those three ticks.
The receiver can do this with a two-tick delay.

With the ordinary meter, **every legal finite program reports**.
There is also a [threshold alarm](CLOCK_BEAT_GATE.md) using the very
same three ticks. Its prepared western patch blocks the report
altogether when the final number is too large. Both receivers
require a finite program with a prearranged endpoint.

## Run it

Build `orbit_fast` with `make` and run from the repository root.

```sh
python3 -m research.general.grid_revisit.grid_revisit_clock_rail_beat '~E~O' 1
python3 -m research.general.grid_revisit.grid_revisit_clock_rail_beat '+' 1 --second
python3 -m research.general.grid_revisit.grid_revisit_clock_rail_vertical parity '~' 1
```

Each meter replay asks the native runner for the five cells from 0 to 4
on every tick in a single run. The program length gives the time limit.
It checks the entire heartbeat through the middle bit of the first
`101`. The two input values of a fixed program differ at one site only.

Consider the first program. Starting from 1, the first toggle gives 0,
the even addition gives 2, the next toggle gives 3 and the odd addition
gives 5. The AVX-512 replay gives these results.

| Initial bit | First 101 starts | Site +4 then | Decoded result |
| ---: | ---: | ---: | ---: |
| 0 | 47,084 | 1 | 0 |
| 1 | 47,204 | 0 | 5 |

## What physically changes

The [eight instructions](CLOCK_RAIL_PARITY.md) operate on a train of
15-tick pulses and a live parity marker. The quotient by two is the
number of pulses. Every instruction occupies 905 sites and takes 645
ticks. Subtractions must be legal. The loader adds up to three hold
instructions to make the length a multiple of four. This makes the
entire half-line at and west of the receiver identical over all legal
programs. The eastern background is zero.

A fixed coupler sends the quotient and parity into a
[five-phase countdown](../lamp_stop/QUINT_DIGIT.md). The digit starts at
4. Each full pulse adds five beats. Each beat takes 12 ticks on a field
of period 60. The read position stays fixed. A borrowing step flips
the marker. At the end of the countdown the next seven ticks begin
`1001101`, where an ordinary beat would begin `1001100`.

```text
site 0    ... 100110011000 100110011000 1001101
                                            ^^^
site +4                                     b
                                            T
```

In the diagram, b is the marker at the beginning of the first 101.
In a pure [periodic field](../../../Rule30/GridRevisitClockRailBeatIdle.lean),
the clock runs forever without this word.

## What an observer computes

Let L be the padded program length, D = 352 + 645L, and
m = floor((5D + 75)/60). The setup and distance contribute a fixed
time B = D + 180m + 52. If the result is q = 2i + r, with r in {0,1},
the first match starts at T = B + 60i. At that tick the cell at +4
is b = (1 − r) XOR (i mod 2). An **external** observer with a timestamp
and knowledge of L can therefore recover the complete number.

There is a simpler question we can ask with no timestamp. Append
`O`, which adds two only on odd numbers. Now b is **low exactly when
bit 1 of the original result was set**. This works for unbounded
results. The option `--second` uses that extra instruction. Its decoded
number is the value after the extra instruction.

## Proofs

* [A positive beat and the break](../../../Rule30/GridRevisitClockRailBeat.lean)
* [All decrements on the same run](../../../Rule30/GridRevisitClockRailBeatCount.lean)
* [No earlier signal during initialization](../../../Rule30/GridRevisitClockRailBeatStation.lean)
* [The transported bit](../../../Rule30/GridRevisitClockRailBeatData.lean)
* [Full loader and first match](../../../Rule30/GridRevisitClockRailBeatMeter.lean)
* [Common absolute phase](../../../Rule30/GridRevisitClockRailBeatExterior.lean)
* [Second bit and full timing decoder](../../../Rule30/GridRevisitClockRailBeatRead.lean)
* [Eight-tick parity zero test](../../../Rule30/GridRevisitClockRailEightParity.lean)
