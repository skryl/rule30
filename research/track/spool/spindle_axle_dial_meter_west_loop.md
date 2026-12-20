# A conditional arithmetic program that can repeat forever

One ordinary Rule 30 orbit can run a finite block of variable-width
instructions any number of times. Every instruction uses a live flag,
outputs the individual bits of a modular sum and generates the flag
for the next operation. The repetition count is absent from the
infinite board. The only mutable information handed from one
instruction to another is **one bit**. The width of the arithmetic
and the number of commands can grow independently.

## Instructions

Write `width:A:D:invert`, omitting the optional last field for zero.
For an incoming flag h, compute

```text
c       = h XOR invert
S       = (A + D + c) mod 2^width
new h   = [S ≠ 0]
```

This allows a modular comparison by feeding A, the width-limited
complement of D, and c = 1. A following command can invert the
nonzero flag to add a conditional unit exactly on equality.

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_loop 3:6:1 4:8:7 3:2:5 2:1:1:1
python -m research.track.spool.spindle_axle_dial_meter_west_loop 3:6:1 4:8:7 3:2:5 2:1:1:1 --flip 2
python -m research.track.spool.spindle_axle_dial_meter_west_loop 3:6:1 4:8:7 3:2:5 2:1:1:1 --linked 00000 1 --crop
python -m research.track.spool.spindle_axle_dial_meter_west_loop 3:6:1 4:8:7 3:2:5 2:1:1:1 --linked 00100 1 --crop
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west_loop
```

| Run | Initial h | Four sums | Four generated flags |
|---|---:|---|---|
| Compact | 0 | 7, 0, 7, 2 | 1, 0, 1, 1 |
| Change flag entering instruction 2, counting from 0 | 0 | 7, 0, 0, 3 | 1, 0, 0, 1 |
| Generated source bit 0 | 1 | 0, 15, 0, 3 | 0, 1, 0, 1 |
| Generated source bit 1 | 0 | 7, 0, 7, 2 | 1, 0, 1, 1 |

Only the second row uses a manual intervention. It flips one physical
cell just after the unedited value has been recorded. In the two linked
runs the [eight-phase sign interface](spindle_axle_dial_meter_west_adder.md)
delivers its negated source mark to the first operation. For these
small demonstrations the source tick and site are 55 and −25382.
The first operation begins at tick 53484. Omit `--crop` to include
the full finite patch.

## Watch the handoff

A ray i is site i − t at absolute tick t. The first instruction has
base j = 0. Each subsequent instruction advances j by 6. For a
width-W instruction starting at t the raw reads are

| Tick | Ray | Meaning |
|---|---:|---|
| t | j+8 | Incoming flag |
| t+9 | j+14 | New nonzero accumulator, initially 0 |
| t+9+6k | j+10 | Sum bit k, from least significant through W−1 |
| t+9+6W | j+14 | Outgoing flag, ready for the next instruction |

The nine-tick handoff physically converts the old flag into the
least significant bit of the next sum. The rail choice depends on
`invert XOR A₀ XOR D₀`, entirely local operand information. Flipping
the flag flips that sum bit, nine ticks later and seven sites west.

A six-tick digit cell then takes the current sum bit S and a running
nonzero flag H. It writes `H OR S` and the next digit. For the current
pair A,D the carry is A if A=D, otherwise 1−S. XOR that carry with the
next pair's parity. Thus the new digit is one of four unary functions
of S. In order of the table index f(0)+2f(1), the six pulse words are
`310030`, `000230`, `000000` and `310300`. At the final digit choose
constant zero to clear the sum lane. This consumes the generated S
within the orbit. No external reader supplies the flag, the carry or
the next sum.

A finite program of m instructions and W total bits costs T = 9m+6W
ticks after launch. The compact row has a fixed period-36 west and
a blank east outside a patch of at most 36T+7 sites. Its construction
uses O(T²) time and O(T) space, including the inverse pulse encoding.
The observer needs W+2m+1 cells and, on a linked board, the extra
source cell. Its addresses depend only on widths and launch time.

## Repeat one block without a reload

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_loom 1:0:0 --cycles 12 --flag 1
python -m research.track.spool.spindle_axle_dial_meter_west_loom 1:0:0:1 --cycles 12
python -m research.track.spool.spindle_axle_dial_meter_west_loom 1:0:0:1 --cycles 12 --flip 5
python -m research.track.spool.spindle_axle_dial_meter_west_loom 3:6:1 4:8:7 --cycles 20 --crop
```

The first two examples have a western period of 5322 sites. The
prefixes before that period, counting from ray 0 westwards, are
996 and 3344 sites respectively. Hold and toggle take 15 ticks per
operation. Changing the initial flag changes only site 8. The third
run is a diagnostic intervention in cycle 5. The fourth requests just
the finite cone of a longer repeating program. Tests using
`orbit_fast` run 600 cycles on the actual periodic hold and toggle
boards, including a change to a generated flag in cycle 413.

The reason an infinite row exists is a recurrence on the two-ray
boundary stream p. Let D(p) be the next controlling pair-stream two
rays west. It is determined one pulse at a time by successive p values.
Each instruction moves the controller six rays, so one repeated block
satisfies

```text
p[T:] = D^(3m)(p)
```

Each finite block fixes at least T−3m leading pulses independently
of the continuation. Iteration determines the infinite stream uniquely.
Since T ≥ 15m, its first T entries also determine each next western
pair's T entries by the displayed recurrence. Only 4^T such states
exist. A repeated state yields an ultimately periodic west whose
preperiod plus period is at most 2·4^T sites. The infinite installation
can therefore be expensive. The period depends on the chosen program,
and is shared by both possible initial flags. The finite-program
quadratic bound above does not bound the infinite period search.

The block repeats indefinitely on its own. It does not write a new
multi-bit operand for a later cycle or select an arbitrary instruction
address. Steering a larger register from generated answers remains open.

## Launch the recurring block from a generated sign

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_loom 1:0:0:1 --linked 00000 1 --cycles 4
python -m research.track.spool.spindle_axle_dial_meter_west_loom 1:0:0:1 --linked 00100 1 --cycles 4 --crop
python -m research.track.spool.spindle_axle_dial_meter_west_loom 1:0:0:1 --linked 00100 1 --cycles 4 --crop --flip source
```

The first board contains the full startup and repeating wallpaper. It
issues flags 1,0,1,0,1 from tick 53484. The second is the opposite
source and begins 0,1,0,1,0. The third is a separate causal test.
The earlier single-site change reverses every displayed flag.

The proof for arbitrary nonempty blocks allows any finite initial
delay n. The first n+T pairs determine the subsequent boundary
history, so the general preperiod plus period bound becomes
2·4^(n+T). For fixed timing and program the western background is
independent of the source answer. The Lean result still applies when
the replay program cannot find a short period.

The hold and toggle examples admit a smaller installation. Their
5322-site periods consist of two copies of a 2661-site word.
After 15 ticks the periodic portion shifts by six rays. The Python
loader checks this law and all four possible inverse seeds in parallel
at every position of every phase. After at most 43 digits all seeds
yield the same pair. Each inverse startup tick therefore extends the
nonperiodic prefix by at most 43 sites. These numerical bounds come
from the executable checks. The Lean proof uses the coarser bound.

## Lean entry points

Use prefix `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdder`.

| Module suffix | Result |
|---|---|
| `Joint`, `Scan`, `Compare`, `Difference` | Digit update, comparison and a second arithmetic operation |
| `Route`, `Round`, `Loop` | Handoff, arbitrary finite sequence, all scheduled reads |
| `LoopTrial`, `LoopCause` | Change one entering flag and test its downstream effect |
| `LoopSource`, `LoopFixed` | Generation of the initial flag on the same finite program orbit |
| `LoopLoom`, `LoopLoomPeriod` | Infinite stream and western period bound |
| `LoopLoomFlow`, `LoopLoomRun`, `LoopLoomBoard` | `Loom.runAll`, `Loom.outside`, `Loom.test` |
| `LoopLoomPreamble`, `LoopLoomBridge` | `preperiod` and `common` for the signing preamble |
| `LoopLoomTrial`, `LoopLoomSource`, `LoopLoomFixed` | `Live.output`, `Live.west`, `Fixed.first` on the infinite block |
