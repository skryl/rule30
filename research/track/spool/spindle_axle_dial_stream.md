# An unbounded stream of in-place writes

The [finite command bank](spindle_axle_dial.md) can be extended forever
using a periodic western tail. One row carries the fixed eight-rule
source's first command, its next-letter signal and every subsequent Boolean
operation. No length bound is supplied to the initializer. The unbounded
version uses the west for commands and omits the finite bank's detector cap.

## A free-running one-bit controller

Set every record to `61`, meaning XOR with one. The western background then
has spatial period 2644 and the eastern background is all zero. The source
determines the initial state `b`. Record `i` receives `b XOR (i mod 2)`.
If it receives zero it leaves its one unchanged. If it receives one it
writes a zero. A later part of the record consumes that computed bit and
delivers it as the next register.

| Event in record i | Local time | Moving coordinate |
|---|---|---|
| Read incoming register | 0 | j + 8 |
| Observe stored one | 816 | j − 1227 |
| Write the new bit | 821 | j − 1227 |
| Observe outgoing register | 1752 | j − 2644 + 8 |

Record `i+1` starts where record `i` finishes. Moving coordinate `j` at
tick `t` means ordinary site `j+t`, so successive register reads travel
**892 ordinary sites west** every 1752 ticks. This alternating signal
moves across the line. It does not serve as a stationary halt alarm.

Flip just the computed cell in any record. Every later register and every
later computed write becomes the opposite of the original run. The incoming
operand is still one in all those later records. The proof includes every
future return of each of those records, with no further edit.

## What is proved

* [Stream](../../../Rule30/TrackSpoolSpindleAxleDialStream.lean) defines the
  initial row by literal addressing. Any periodic instruction cycle of
  length `k` following an arbitrary finite prefix has a western period of
  `2644*k` sites. No incoming register value appears in those instructions.
* [StreamRun](../../../Rule30/TrackSpoolSpindleAxleDialStreamRun.lean)
  proves the full infinite sequence. Any individual record agrees on
  its entire causal cone with a finite truncation. These truncations
  serve only in the proof. The physical initial row stays fixed.
* [StreamEdit](../../../Rule30/TrackSpoolSpindleAxleDialStreamEdit.lean)
  tracks a single computed-cell change through all later records for
  any schedule using the 16 tables. [StreamToggle](../../../Rule30/TrackSpoolSpindleAxleDialStreamToggle.lean)
  proves the permanent reversal for the uniform `61` stream.
* [StreamSource](../../../Rule30/TrackSpoolSpindleAxleDialStreamSource.lean)
  also proves the alternate execution after a single change to the
  original generated control bit. [StreamProgram](../../../Rule30/TrackSpoolSpindleAxleDialStreamProgram.lean)
  and [StreamFixed](../../../Rule30/TrackSpoolSpindleAxleDialStreamFixed.lean)
  connect the concrete source and the two fixed periodic backgrounds.

The first passage uses a fresh operand at every step. Each individual
record also repeats on a power-of-two time scale set by its distance from
the eastern blank boundary. These return periods grow with the address.
The state selected at that address is restored on each such return.
There is no theorem here that the first passage produces a new instruction
stream or a new input queue for the next cyclic tag command. The Boolean
controller has one bit of working state. An arbitrary nonperiodic schedule
would supply additional data externally and is unnecessary for the clock.

## Accelerated replay

```sh
python -m research.track.spool.spindle_axle_dial_stream 00100 101
python -m research.track.spool.spindle_axle_dial_stream 00100 101 --change 3
python -m research.track.spool.spindle_axle_dial_stream 00100 101 --prefix 80 91 --cycle 61 A0 F1 --count 32
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_stream
```

The first run reads register states `1010101010101`. A switch at record
three gives `1010010101010`. Readings at tick 821 precede any change
at that tick. The [runner](spindle_axle_dial_stream.py) creates a periodic
row independently of `--count`. That option determines how many first
pass observations to make. The very long returns are proved in Lean.
