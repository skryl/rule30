# A thirteen-phase clock on a growing register

An ordinary Rule 30 row contains a clock with thirteen distinct phases
beside the period-two source of a growing carry register. At every
32-tick strobe exactly one of thirteen designated rays holds its bit
on the next tick. The other twelve flip. One fixed ray also presents
all thirteen tests in sequence before the next strobe.

A suitable encoding makes this a twelve-entry instruction index at
the launches of successive queue operations. Each launch has a
physical marker independent of the remaining queue and of the
appendant. Finding the next launch still requires a timing rule.

## Physical row

Use right-moving coordinates. At time `t`, ray `j` is the actual
cell at `t+j`. Each tick sends

```text
x[j] ← x[j] XOR (x[j+1] OR x[j+2]).
```

The seed has zeros to the left of 0, then `1010000` at sites 0
through 6. From site 7 on, repeat the 143 bits of
`0x67ed771fce0944681cc7dbab09da122a6792`, least significant bit first.
The upper exterior rotates by 110 sites per tick in these coordinates.
All rays at and above 0 reset together every 26 ticks. The proof
checks the finite cone of 202 cells that determines the first 150
outputs, then uses the spatial period on the entire remaining tail.

Ray 0 alternates and the OR of rays 0 and 1 is always high. Thus
every ray through 0 has exactly the same evolution as with a
`1010…` right exterior starting from site 0. This holds at every
tick, including between strobes. All carries of the reference
board survive. The odd component of the clock has no influence
on the lower half-line.

Let `live s` be the whole row in the moving coordinates at time
`t = 32s+1`. It advances to `live (s+k)` after exactly `32k` ticks
in the same coordinates. To start at any such row, use the same
blank left exterior and the same 143-bit right exterior. Only
the finite patch on

```text
[-2t, 7 + ((33t) mod 143))
```

depends on the input. The patch comes from finite Rule 30 cones.
The far endpoint compensates for the rotation, so there is no
restriction on the initial residue. Large ranks can require very
large patches.

## Three ways to read the same clock

Each row of the table gives the five-bit number on rays 7 to 11,
with ray 7 least significant. The indicated pin has two zero
neighbors on its right. Its hold is a literal Rule 30 update.
For the serial reading, sample ray 2 at the indicated delay after
the strobe. All twelve other samples of that ray are zero.

| Strobe mod 13 | Number | Pin that holds | Delay of high bit |
|---:|---:|---:|---:|
| 0 | 31 | 44 | 0 |
| 1 | 23 | 23 | 20 |
| 2 | 18 | 11 | 14 |
| 3 | 4 | 66 | 8 |
| 4 | 13 | 45 | 2 |
| 5 | 27 | 33 | 22 |
| 6 | 17 | 12 | 16 |
| 7 | 12 | 67 | 10 |
| 8 | 1 | 55 | 4 |
| 9 | 16 | 34 | 24 |
| 10 | 30 | 22 | 18 |
| 11 | 0 | 16 | 12 |
| 12 | 8 | 56 | 6 |

In particular ray 2 itself tests residue zero at the strobe. Its
even sample offsets are `2*((10i) mod 13)` for residues `i`. Ray
3 carries the complement at those same offsets. All samples lie
within the first 25 ticks of a 32-tick window.

## A twelve-entry example

Encode binary queue symbols as seven-bit numbers 78 and 104.
Both are multiples of 13. Put the first symbol at the low end
of the word. Write the payload as `13h` and use launch rank

```text
E(j,h) = 2^(7j) (13h + 1).
```

At every such launch the marker reports `2^(7j) mod 13`. This
cycles through `1, 11, 4, 5, 3, 7, 12, 2, 9, 8, 10, 6`, so a
single preselected sample of ray 2 tests any given entry modulo 12.

Suppose the current payload is `x + 128·13h` with leading symbol
`x` equal to 78 or 104. Wait `2^(7j) (127 − x)` strobes. The
entire physical row is now `live E(j+1,h)`. Waiting another
`2^(7(j+1)) · 13 · extra` strobes produces `live E(j+1,h+extra)`,
which includes an extension at the high end for an appropriate
choice of `extra`. In both cases the marker advances one entry.

These equations prove the physical coincidence of the marker and
the queue launches. The marker alone cannot select an appendant
or cause a stop. Intermediate strobes have markers too, and every
higher rank occurs when evolving from any lower rank. An autonomous
mechanism still has to distinguish the actual instruction boundaries
and use the selected information to control subsequent operations.

## Verification

The Lean modules under `Rule30/` prove these statements in
`Rule30.HeadPilot`.

| Module | Main results |
|---|---|
| `WatchHeadPilot` | `reference`, `advance`, `step` |
| `WatchHeadPilotClock` | `reset`, `drive`, `lower`, `surrogate`, `read` |
| `WatchHeadPilotEncode` | `rotate`, `encoded` |
| `WatchHeadPilotPins` | `selected`, `pinRule`, `unique` |
| `WatchHeadPilotSerial` | `trace`, `serial`, `zero`, `pulse`, `aligned` |
| `WatchHeadPilotCycle` | `Twelve.counter`, `Twelve.entry`, `Twelve.transfer` |

Run the full-row replay and tests with

```sh
python3 -m research watch_head_pilot 0 --steps 13
python3 -m unittest discover -s tests -p test_watch_head_pilot.py
```

The Python `seed` function prepares the complete launch. The
faster `panel` shortcut constructs only the upper half and is
suitable for checking residues at large ranks. Independent AVX-512
runs checked 39 starting phases through 14 samples each, compared
the lower drive on 97 rays at all ticks through 128 and checked
the upper panel, hold tests and serial readings over a 2,048-step
strobe run. Those finite checks complement the all-time proofs.
