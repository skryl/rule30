# Reassigning two physical bits through arithmetic

A 64-tick instruction takes a [canonical two-bit panel](spindle_axle_dial_meter_west_quad.md)
from (L,H) to (NOT H,L). Both independent values survive an
arithmetic operation, and the output panel accepts another command
on the same orbit. Combining this with the shorter triangular operations
implements every function on four states in 240 ticks.

## Crossing

Ray j at tick t denotes physical site j−t. Taking the input origin
as ray 0, the same six sites suffice for every input. Here the
tick and ray are relative to the beginning of a turn.

| Tick | Ray | Site | Value |
|---:|---:|---:|---|
| 0 | 8, 10 | 8, 10 | L |
| 0 | 16 | 16 | H |
| 29 | 28 | −1 | H in the arithmetic carry |
| 38 | 30 | −8 | NOT H as the digit sum |
| 44 | 34 | −10 | NOT H as the next carry |
| 44 | 39 | −5 | L retained separately |
| 64 | 42, 44 | −22, −20 | NOT H in both low positions |
| 64 | 50 | −14 | L in the high position |

In 29 ticks, the first pulse word moves H to the low channel while
making room for L farther east. A standard 15-tick [one-bit addition](spindle_axle_dial_meter_west_loop.md)
with operands 0 and 0 inverts the incoming carry and emits the
nonzero flag. The old L survives in a side cell. Two more pulse
words lasting 13 and 7 ticks reform the complete 16-site panel.
The Lean proof allows every possible continuation of the command
stream and every eastern cell beyond the initial panel.

Here are the actual control words. D is the inverse two-ray control
operation from the [pulse compiler](spindle_axle_dial_meter_west_loop.md).
Concatenation prepends the literal digits to the indicated stream.
Reading from the last line upward gives the construction from a
requested continuation p.

```text
turn(p)     = D³(33332033122122021310031233312 D⁷(invert(p)))
invert(p)   = D³(333331030310030 release(p))
release(p)  = 0200220010012 D⁴(0310300 p)
```

The controller is independent of L, H and every intermediate answer.
The two-bit signal moves west by 30 physical sites per turn.
Four turns restore both bits in 256 ticks.

## A byte per update

Number the states 0 through 3 by L+2H. Encode an operation as a
byte, with the output on input i stored in bits 2i and 2i+1.
For instance 0xd8 swaps the two bits, and 0xe4 is identity.
For each byte the compiler selects five short commands separated
by two crossings. Their durations are 28, 14, 64, 28, 14, 64
and 28 ticks. The resulting state is observed at sites −116 and
−108 relative to the previous origin. Repeat using a new origin
124 sites west.

A finite n-command run needs 364n+16 cells on a blank background.
The command byte table is constant. Generating the literal western
prefix takes quadratic time and linear space in n via pairwise
inversion. Changing the input state changes only sites 8, 10 and 16.
An indefinitely repeating block is possible with an ultimately
periodic western background. The proved bound on preperiod plus
period is 2·4^(240n) sites before a source delay. The finite crop
avoids constructing that full period.

## Replay with the ordinary Rule 30 runner

Build `orbit_fast` and, for the linked cases, `hidden_tile_pin`.

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_quad_cross turn --cycles 4
python -m research.track.spool.spindle_axle_dial_meter_west_quad_cross 0xd8 0xe4 0xa1 --initial 2
python -m research.track.spool.spindle_axle_dial_meter_west_quad_cross turn swap --initial 1 --linked 00000 1
python -m research.track.spool.spindle_axle_dial_meter_west_quad_cross turn swap --initial 1 --linked 00100 1
python -m research.track.spool.spindle_axle_dial_meter_west_quad_cross turn swap --initial 1 --linked 00100 1 --flip source
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west_quad_cross
```

`turn` explicitly uses the 64-tick crossing. `swap` is the
240-tick byte 0xd8. Each four-entry transfer report gives the raw
sites at ticks 29, 38, 44 and 44. The linked rows supply H from
a generated mark at tick 55 and site −25374. With L=1 the two
input cases give these states.

| Generated bit | Initial | Turn | Swap |
|---:|---:|---:|---:|
| 0 | 3 | 2 | 1 |
| 1 | 1 | 3 | 3 |

The optional `--flip source` intervenes on the generated mark.
The original run requires no intervention, value decoding or
runtime reloading. The observer reads designated cells on a known
schedule. It does not implement a stationary alarm.

## Lean and scope

Under `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuad`,
the following suffixes supply the proofs.

| Module | Entry points |
|---|---|
| `Frontier`, `CrossPath` | `Cross.certify`, `Cross.travel` for a deterministic prefix with arbitrary upper cells |
| `Cross`, `CrossTurn` | `Cross.transfer`, `Cross.cycle`, `Cross.channels` for the two surviving bits |
| `CrossTable` | `Cross.exactPlan`, `Cross.perform` for every function on two bits |
| `CrossRun` | `Cross.finiteRun`, `Cross.bounded`, `Cross.answer` |
| `CrossRepeat` | `Cross.repeated`, `Cross.linked` combined with `Fixed.first` |

This is a four-state controller. The finite program may be arbitrarily
long, and both bits can affect the next operation. Still missing are
a growing set of accessible data positions and a way to keep feeding
freshly generated tag decisions back into that store. The
eight-phase link supplies an initial generated value.
