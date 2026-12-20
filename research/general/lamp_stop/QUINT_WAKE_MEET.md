# A moving result meets a second instruction

Write two input bits. Choose two four-bit truth tables, independently.
Start Rule 30. The first result travels with a copy of one input.
The second gate uses both. To see whether its answer is 1, watch just
**site 0 for 10010001001**, in time order from the initial row onward.

For example, XOR followed by AND accepts input 10. The first gate
returns 1 and AND receives two ones. Change the second input to 1.
XOR now sends 0 and the detector stays quiet forever.

## Run it

Build the native forward and inverse runners with
`make orbit_fast hidden_tile_pin`. From the project root run

```sh
python3 -m research.general.lamp_stop.quint_wake_meet 6 8 1 0
python3 -m research.general.lamp_stop.quint_wake_meet 6 8 1 1
python3 -m research.general.lamp_stop.quint_wake_meet --add 1011 0111 0
python3 -m research.general.lamp_stop.quint_wake_meet --all
```

The final command checks 16 × 16 opcode pairs and four input pairs.
Of those 1,024 boards, 512 first report at ticks 190432 through
190442. The other 512 stay quiet through the replay. Lean proves that
each of these negative runs remains quiet at **every** later time.

## Where the answer comes from

The [opcode table](QUINT_WAKE.md) numbers outputs by bit `2b+c`.
Opcode 6 is XOR, 8 is AND and 9 tests equality. The following coordinates
are for the default spacing. They show the path of an actual signal
on one unedited row.

```text
tick 0         receiver at 0    western command          b at 63429, c at 63440
                                                         │
  6840                                     61215 reads f(b,c)
                                                ↙
 10440                   contact at 59940, 60015 reads f(b,c)
                                    ↙
 11880             new pair at 59460
                           ↙
190260     arrives at 0
190266     101 ends, site 64 reads g(b,f(b,c))
190442     first 10010001001 ends at 0 if and only if the answer is 1
```

The first launch uses the [full register](../../../Rule30/LampStopQuintWakeActFull.lean).
Only the two input sites vary when the opcodes are fixed. The western
command is a 28-bit mask applied to the shared portion of the arriving
patch. Its initial cells are prepared backwards using the phase of
the stock and five common boundary samples. This preparation never
asks for either input or either result.

There are two output formats.

* The [uncapped program](../../../Rule30/LampStopQuintWakeMeetProgram.lean)
  executes the exact two opcodes. Both tails have the same 60-cell
  period. The first 101 at site 0 marks **arrival for either answer**.
* The [stationary test](../../../Rule30/LampStopQuintWakeMeetDecision.lean)
  needs the first register high. For an equality instruction only,
  it complements the first truth table and uses XOR as the second.
  This preserves the requested function. The compiler makes this
  choice from the opcodes alone.

A patch far to the west leaves the entire report window intact. It
uses the reference trace of a zero answer. With a zero, it closes the
column into a repeating field that never contains the target word.
With a one, the traces separate before the closure. The
[first occurrence proof](../../../Rule30/LampStopQuintWakeMeetFirst.lean)
also excludes false positives during the incoming signal.

## The same receiver detects overflow

A separate [ripple adder](../../../Rule30/LampStopQuintWakeRipple.lean)
consumes one digit pair at a time, starting with the low digits. The
incoming carry arrives on the moving register. Each stage emits a raw
sum bit and sends the next carry to the following stage. The local
command depends only on the two operand bits.

| Digit pair | Sum cell | Outgoing carry | Ticks |
|---|---|---|---:|
| 00 | incoming carry | 0 | 2160 |
| 01 or 10 | inverted carry | incoming carry | 2340 |
| 11 | incoming carry | 1 | 2160 |

Every stage travels 780 cells west. The [receiver](../../../Rule30/LampStopQuintWakeRippleAlarm.lean)
compensates for the different stage lengths. For width n, start the
register at `60 × (208n + 1 + number of equal pairs)`. The launch point
uses the number of equal pairs. It needs neither their values nor the
incoming carry. All rows of width n have **identical initial cells
at every site at or west of zero**. The positive report starts at
`180 × (208n + 1) + 172` for every overflow and never appears otherwise.

The same [physical row](../../../Rule30/LampStopQuintWakeRippleOutput.lean)
also supplies the individual sum cells. For `1011 + 0111` with carry
zero, the result including carry is `10010`. Reading every digit
requires scheduled taps. The overflow test requires just the one
stationary word.

These are finite computations with a planned endpoint, at arbitrary
chosen width. A universal halt signal would have to work without
choosing a bound on how long the simulated program runs. The
construction gives a way to report the result of a completed stage.
It leaves open how an unbounded computation can choose that stage.
