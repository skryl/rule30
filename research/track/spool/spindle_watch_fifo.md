# A two-slot cyclic tag queue in Rule 30

A seven-state packet represents every binary tape of length at most
two. A fixed program consumes a bit and conditionally appends its rule
word. The next instruction uses the generated tape. In one live loop
a single generated **second bit** can travel an arbitrarily long
distance before the next instruction moves it to the head.

This is a bounded queue. It runs indefinitely on inputs whose tapes fit.
The general eight-rule simulation needs space to grow. Its longer tapes
do not fit in this carrier.

## Try a live loop

```sh
python -m research.track.spool.spindle_watch_fifo
python -m research.track.spool.spindle_watch_fifo --delay 2 --edit 3 --hold 2
python -m research.track.spool.spindle_watch_fifo --rules 01 - --steps 4
python -m research.track.spool.spindle_watch_fifo --rules 01 - 0 1 --steps 5
python -m unittest tests.python.track.test_track_spool_spindle_watch_fifo
```

The first two runs use a short implementation of the specific
trajectory for rules `[01, ε]`, starting at `1`. In the first phase,
reading 1 appends 01. In the second phase the head is 0, so popping
it leaves the generated 1 for the next instruction. The ordinary run
needs only the initial row. The edit is a separate causal test.

| Step | Default tick | Tick with two transports | Ordinary tape | Tape with the diagnostic |
| ---: | ---: | ---: | --- | --- |
| 0 | 0 | 0 | 1 | 1 |
| 1 | 34 | 62 | 01 | 01 |
| 2 | 68 | 124 | 1 | 1 |
| 3 | 102 | 186 | 01 | 01 |
| 4 | 136 | 248 | 1 | 0 |
| 5 | 170 | 310 | 01 | ε |
| 6 | 204 | 372 | 1 | ε |

The diagnostic example flips site −130 at tick 214 after measuring
it. The second slot becomes zero. The head and full flag stay the
same. At tick 248 the bit has become the new head. After one more
read the tape is empty forever. The proof covers every generated 01
and every boundary in its transport interval, including both ends.

The last two simulation examples use the full compiler, with `-` for
an empty appendant. The program `[01, ε, 0, 1]` consumes the same first
two symbols, then produces 0 and empties. The simulator checks the
observed tape at every step and rejects overflow.

## Read the raw cells

The 15 sites are shown in order of increasing position. At each
scheduled packet start J the following offsets suffice.

| Offset | Meaning |
| ---: | --- |
| +9 | Head, zero if absent |
| +13 | Second bit, zero if absent |
| +12 | Low exactly when both slots are full |
| +9 and +14 | Both low exactly when the tape is empty |

One compact step with n optional transports takes 34 + 14n ticks and
moves J west by 21 + 10n sites in ordinary coordinates. Each transport
takes 14 ticks and moves 10 sites west. The empty test is local on this
moving schedule. It does **not** prove a fixed-site alarm or exclude
accidental matches off schedule.

## Generate the first tape with a Boolean gate

```sh
python -m research.track.spool.spindle_watch_fifo --signal 10
python -m research.track.spool.spindle_watch_fifo --signal 10 --switch
python -m research.track.spool.spindle_watch_fifo --signal 6 --drive 1 --resident 1
```

The [Watch](spindle_watch.md) contact supplies two bits, the waiting
bit at contact and the Forward sweep result. Number their pair
q = 2a + b. A 26-site plate takes 15 ticks to put bit q of the supplied
mask into the second slot of `0_`. All sixteen Boolean functions have
the same footprint. Mask 10 copies the sweep and mask 6 gives XOR.

The default sweep arrives with one at tick 1638. The resulting 01
starts the live loop at tick 1653. The switch changes just the
generated Watch bit at tick 41. The same program now starts from 00
and produces 0 and then ε. Either trace can be reproduced without
intervention by choosing the appropriate drive at initialization.

## Why the full compiler works

Order the states as ε, 0, 1, 00, 01, 10, 11. Each digit of a table
gives the next state for that input. Six small plates suffice.

| Plate | Table | Sites | Ticks |
| --- | --- | ---: | ---: |
| A | `1064352` | 26 | 15 |
| C | `0124356` | 30 | 18 |
| D | `0163452` | 34 | 21 |
| E | `4136205` | 34 | 21 |
| M | `1123456` | 30 | 18 |
| I | `0123456` | 24 | 14 |

A, C, D and E generate all permutations. M identifies two values.
Scripts of at most 15 plates exchange any two states or identify
any directed pair. I pads a short script. A normalization procedure
applies seven such scripts for any function, so the physical compiler
uses exactly 105 plates per table. Each command takes 1470–2205 ticks
and 2520–3570 sites. The compact implementation uses a separate pair
of plates and promises only the displayed trajectories.

A periodic instruction schedule has an ultimately periodic western
encoding. The east background is zero. The tails for a fixed program
work for all input tapes, with the tape in a single 15-site record.
The theorem allows the western period to depend on the program.
The Python replay generates only the finite prefix needed by the
requested observation window.

## Lean results

- [Raw packet and gates](../../../Rule30/TrackSpoolSpindleWatchFourRailFifo.lean),
  [exchanges and merges](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoLocal.lean),
  [normalization](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompiler.lean)
  and [command costs](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoRoute.lean)
- [Infinite controller](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoLoop.lean),
  [cyclic tag projection and capacity condition](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoTag.lean)
  and [permanent loss after a one-site edit](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoBranch.lean)
- [Compact plates and transport](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompact.lean)
  and [arbitrary delayed intervention](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactEdit.lean)
- [Watch truth tables](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactGate.lean),
  [ordinary board](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactSignal.lean)
  and [early intervention](../../../Rule30/TrackSpoolSpindleWatchFourRailFifoCompactCause.lean)

## Entry from the eight-rule machine

A [generated high-phase Z bit](spindle_watch_fifo_tap.md) can steer
the delayed loop directly. The two-slot tape begins with `0b` where
b is the selected physical output of the eight-rule serialization.
