# Serial zero tests and a recurrent two-bit controller

An exact zero test can drive a new command tape on the same Rule 30
orbit. A different endpoint keeps an unbounded delay available for
repeated tests at the same moving register. These are finite program
constructions. Neither realizes an unbounded simulation of the fixed
eight-rule source.

## Counting on a real command tape

Use coordinates `frame x t i = run x t (i+t)`. All ray indices are
relative to that frame. An ordinary site moves one to the right per
tick on a fixed ray. A word is stored with its least significant bit
at the westernmost ray.

A controller bit `b` is the complete 16-cell trit word q0 or q1.
Each record carries a four-bit Boolean truth table `f`, a literal
`d`, and a sign in −1, 0, +1. The state changes by

```
b = (f >> (2*b + d)) & 1
c = c + sign*b
```

Each block starts with count zero. The [signed meter](spindle_axle_dial_meter.md)
uses delay to store the full signed sum. All branch blocks require
a **nonnegative final sum**, with no such condition on intermediate
sums. For example, a blank-sign constant true record at the end makes
the zero test independent of the last arithmetic payload.

## Exact serial branch

For a block of `n` records starting at ray `j`, set
`r = j − 3296n − 346` and `T = 2184n + 228`. The payload is a q1
or q2 pulse at ray r at age `T + 12c`. Every twelve ticks through that
date, rays r−24 through r−1 show the ordinary 24-site seam `0x1c4071`.
At T the next 26 rays to its west contain `0x17734b2`.

| Actual arrival | Word at r−50, age T+24 | New bit |
|---|---|---|
| On time, q1 | q0 | 0 |
| On time, q2 | q1 | 1 |
| At least 12 ticks late | q0 | 0 |

This measures **exact** zero. Counts 0 and 4 with payload 1 give
different controllers. With c ≥ 2 there is also still an incoming
pulse at r with remaining delay `12(c−2)`. The serial test uses only
the Boolean result. The recurrent design below makes use of a pending
pulse again.

Every ray west of r−50 can hold an arbitrary requested continuation
at T+24. A finite inverse computation prepares the initial tape. Its
inputs are T, the stock seam, the 26-site mask and the continuation.
No actual sum, payload or arrival date enters this computation.
Thus the next tape can itself be a serial test. On an initial row
with a fixed eight-rule source, a zero-record adapter first transfers
the selected generated indicator. A block of n records then takes
exactly `2184n+252` ticks and advances `3296n+396` rays west.
All registers start from ordinary cells left by the preceding block.

## Repeated control on one register

For the final block, each Boolean record is followed by sixteen copies
of its signed timing pair. This changes the pitch from 12 to 192 ticks
without duplicating any operands. The endpoint now has
`r = j − 13076n − 346` and nominal age `T = 8664n + 228`.
At T, thirty rays r−54 to r−25 hold a two-bit preload and a 28-bit
receiver. Its two initial masks are `0xf736b90` and `0xf736a4b`.
Both are prepared using the same seam clock.

At **every** visit i from 0 through c, the residual count c−i is
the remaining physical delay of the original pulse at r, in units of
192. At age `T+192i+29`, read p from rays r−54 and r−53, high bit
first. The actual control pin is r−44. It equals the mode bit XOR
`(i == c and payload)`. In mode 0 the 16 rays at r−52 are the complete
q0 or q1 controller. Mode 1 flips its bit 8.

| Mode | Update after 7 ticks | Data at next visit while waiting |
|---|---|---|
| 0 | XOR both bits with the pin | 3 − p |
| 1 | XOR both bits with the pin | (p + 1) mod 4 |

Increment toggles the high bit exactly when the low bit was one.
The 30 rays return to their corresponding next-state seeds after
192 ticks if the pulse is still pending. The end effect on the pin
requires a true final payload. A false final payload does not provide
a positive end marker in this readout.

A causal test changes **just the pin** at age 29 of any visit. The
seven-tick data update is complemented. All subsequent visits through
the original deadline execute the opposite mode, preserving the
two-bit value at the intervention and the original pending pulse.
The initial mode and program are unchanged in this counterfactual.
The pin flip is an intervention test, never part of normal execution.

## Replay

From the repository root, build `orbit_fast` and run

```sh
python -m research.track.spool.spindle_axle_dial_meter_cycle 00100 1 c0+ c0+ c0+ --test c0+ f0. --test 30.
python -m research.track.spool.spindle_axle_dial_meter_cycle 00100 1 c0+ c0+ c0+ --test c0+ f0. --test 30. --switch 0
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_cycle
```

Each `--test` is one exact branch. Positional records form the final
recurrent block. A record consists of one hexadecimal opcode, one
operand and one sign character (`+`, `-` or `.`). The first command
produces controller bits 1, 0, 1 and the data sequence 0, 3, 0, 3.
The edit in the second command changes the sequence to 0, 1, 2, 3.
The printed pin at the intervention tick is its pre-edit value.
The replay prints a fixed horizon based on the record count. Only
visits through the actual sum, inclusive, have the proved meaning.
For a false payload a quiet pin does not distinguish the terminal
visit from an earlier one.

## Lean entry points

All modules below start with `Rule30.TrackSpoolSpindleAxleDialMeter`.

* `ZeroRun.signal` (theorem `Zero.signal`) and `ZeroUnit.step` give
  a controlled word and the remaining physical count.
* `ZeroSerial` proves `Zero.Loaded.scan`, `Zero.serial` and the fixed
  alternating western exterior.
* `CycleRun`, `CycleGate` and `CycleSwitch` prove `Visit.epochs`,
  `Show.changed`, `Visit.future` and `Visit.resume`.
* `CycleBoard` and `CycleSerial` load the receiver from physical
  Boolean commands. `CycleProgram` and `CycleFixed` specialize the
  construction to the generated letter indicator of one projected
  eight-phase command. `Cycle.Fixed.active` exposes every branch
  boundary and the recurrent controller. The western tail has period
  two and the eastern tail is blank.

The branch script is finite and uses fresh arithmetic records for each
test. The last pulse controls an arbitrarily long countdown on the
same register, but the register cannot yet extend the delay or supply
the next full eight-rule queue. The register moves in space, so it is
also distinct from an all-time fixed-site halt alarm.
