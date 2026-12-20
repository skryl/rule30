# Two live bits with all 256 update rules

A [64-tick crossing](spindle_axle_dial_meter_west_quad_cross.md)
reassigns the two bits, keeping both through an arithmetic instruction.
Combining it with the simpler gates below gives all 256 functions
on four states in synchronized 240-tick slots.

## The 64 shorter gates

At a command boundary, read L and H. Every command updates both
bits simultaneously in 84 ticks. The control tape specifies a unary
function f and a binary function g. Rule 30 does the update

```text
L' = f(L)
H' = g(L,H)
```

There are four choices for f and sixteen for g. All 64 choices
have the same duration and displacement. For example, choosing
`f(L)=L` keeps the low bit and gives any desired Boolean gate on
the two bits in H. Choosing `f(L)=NOT L` and `g(L,H)=L XOR H`
increments L + 2H modulo 4.

## Replay

```sh
python -m research.track.spool.spindle_axle_dial_meter_west_quad dec xor inc nor and hold --initial 1
python -m research.track.spool.spindle_axle_dial_meter_west_quad dec xor inc nor and hold --initial 1 --linked 00000 1
python -m research.track.spool.spindle_axle_dial_meter_west_quad dec xor inc nor and hold --initial 1 --linked 00100 1
python -m research.track.spool.spindle_axle_dial_meter_west_quad dec xor inc nor and hold --initial 1 --linked 00100 1 --flip source
python -m research.track.spool.spindle_axle_dial_meter_west_quad inc --cycles 12 --flip 5
python -m unittest tests.python.track.test_track_spool_spindle_axle_dial_meter_west_quad
```

Build `orbit_fast` and, for the linked runs, `hidden_tile_pin`.
The two linked rows use a small instance of the [eight-phase source
interface](spindle_axle_dial_meter_west_adder.md). The source bit at
tick 55, site −25374 supplies H through a physical inversion. The
additional input `--initial 1` supplies L. Arithmetic begins at tick
53484. The larger fixed program is connected by `Quad.Fixed.first`.

| Source bit | Initial | DEC | XOR | INC | NOR | AND | HOLD |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 2 | 2 | 3 | 1 | 1 | 1 |
| 1 | 1 | 0 | 0 | 1 | 1 | 1 | 1 |

The `--flip` examples are diagnostic runs. A number k changes the
high register just after k gates. The argument `source` changes the
earlier generated mark at its own site. The observer only receives
the row and clock geometry, and samples before any requested edit.

Other gate names include `toggle`, `not`, `or`, `nand`, `zero`
and `drop`. A number from 0 through 63 selects an arbitrary gate.
Its two least significant bits are f(0), f(1), followed in order
by g(0,0), g(1,0), g(0,1), g(1,1).

## Layout and costs

Ray i means physical site i − t at time t. The canonical 16-ray
panel has the following bits, in increasing ray order.

```text
ray   1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16
bit   0 0 0 0 1 1 0 L 0  L  1  1  1  1  0  H
```

Only the two low copies and one high cell change with the initial
registers. In a finite, unlinked program of n gates the entire patch
is [1−132n,16] on a blank background. At gate boundary k the raw
bits are at time 84k, sites 8−48k and 16−48k. The redundant copy
is at 10−48k. All output sites depend solely on k.

The compiler first converts each gate's six-bit truth table into
three pairs of commands using a fixed lookup. This lookup is
checked on all 256 combinations of inputs and tables. The commands
become the initial west half of the patch by triangular pulse
substitution. The reference loader takes O(n²) time and O(n)
space. Its pulses and the entire west half are independent of the
two initial input bits. The linked variant pays additional source
and timing costs. The tests replay the exact finite cones.

## What the pulses accomplish

The first six rays relay a stream of pairs at the western boundary.
A basic command starts with the three pair digits 333. The
subsequent digits update the two-bit state. Each complete basic
command advances by six rays, or eight physical sites west, in
14 ticks. The Lean calculation checks every combination of stored
bits, command, and all 64 assignments to the six previously
unconstrained rays entering the active panel.

| Pulse digits | New L | New H |
|---|---|---|
| 33321202320030 | 0 | 0 |
| 33321303222030 | 0 | H AND NOT L |
| 33321202310300 | 1 | 0 |
| 33321303203000 | 1 | H AND NOT L |
| 33311130010300 | L | NOR(L,H) |
| 33313010332030 | L | H XOR NOT L |
| 33311130032030 | NOT L | NOR(L,H) |
| 33313010310300 | NOT L | H XOR NOT L |

Besides a pair of basic commands there are two special 28-tick
paths through a temporary panel. The 17+11 path decrements once.
The 14+14 path clears L while retaining H. These resolve a timing
restriction on the basic commands and enable all 64 maps in
three 28-tick slots. `Slot.diagnostic` proves that a single edit
to the high cell at any gate boundary sends the altered state
through the same suffix. `Slot.switch` gives the exact condition
for that edit to change the next high bit.

An arbitrary nonempty gate block can also repeat forever on an
ultimately periodic west with blank east, using the [pulse
recurrence](spindle_axle_dial_meter_west_loop.md). The west
preperiod plus period is at most 2·4^(84n) sites, or 2·4^(d+84n)
with a source delay d. The finite command cost does not give a
polynomial construction of that infinite background. Replaying
`--cycles` draws the finite light cone.

## The two-way connection

The selector can clear L and write any g(L,H) to H. In 17 further
ticks the generated H moves into the carry of an arbitrary
[conditional arithmetic program](spindle_axle_dial_meter_west_loop.md).
That program's nonzero answer b then feeds a new two-bit panel.
The return constructs (b,b) or (b,NOT b) in 21 ticks, or (b,0)
or (b,1) in 22 ticks. The last fourteen cells consumed by this
return may initially contain anything. Earlier register data and
fresh space need no clearing between rounds.

```text
(L,H) ── selector ──> (0,g) ── 17 ticks ──> arithmetic carry g
  ↑                                                │
  └── (b,reply(b)) <── 21 or 22 ticks <── nonzero b ┘
```

This complete operation can repeat autonomously. The handoffs
in the diagram each transmit **one** mutable bit. The new high
and low bits are functions of the same b. A separate [crossing
route](spindle_axle_dial_meter_west_quad_cross.md) keeps both
independent bits through a one-digit inversion. A general
variable-width arithmetic instruction carrying both bits is still
open. The 64 short maps are triangular, so L cannot read H directly
in one 84-tick slot. Neither result establishes universality.

## Lean entry points

Use prefix `Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuad`.

| Module suffix | Result |
|---|---|
| `Check`, `Run`, `Alt`, `Stage` | Elementary and alternative physical routes |
| `Gate`, `Program`, `Repeat` | `correct`, `Slot.gate`, `repeated` |
| `Finite`, `Cause` | `finiteRun`, `answer`, `Slot.diagnostic`, `Slot.switch` |
| `Source`, `Fixed` | `Live.output`, `Fixed.first` |
| `Pass`, `Reach`, `Return` | `Slot.down`, `Known.sweep`, `fromCarrier` |
| `Circuit`, `Forever` | `Task.cause`, `Task.reread`, `Task.continuous` |
