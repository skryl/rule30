# A pulse counter drives fresh operands

[Generated zero test and count restart](PULSE23_RESTART.md) covers the
physical one-cell transfer into a fresh arithmetic block.

A single input cell at site −79 supplies zero or one. A finite program can
add one, hold, or subtract one from a positive count. Its output K drives
a bank of 372-cell words. Two different receivers use this interface.

* The **marker receiver** sends the actual last-pulse signal into a
  half adder with an independent stored bit. It also has a gate where
  changing just one generated control cell affects the next result
  exactly when the operand enables it.
* The **parallel receiver** broadcasts the parity of K to two operands
  in every word. One cell updates on successive ticks, first using the
  AND of its operands and then producing their sum with the parity bit.
  All 256 three-input truth tables have observation locations in the
  first eight rows. The sum and carry also appear in adjacent cells
  at tick 14.

Both receivers are autonomous after initialization. They use moving
sites and scheduled reads. Only the first receiver tests for the live
end marker. For the parallel receiver the theorem specifies which
epoch to observe from K. Its gate values also occur at nonterminal
epochs with the corresponding clock phase. The construction has no
proof that an end marker reaches the far side of the array in a
reusable form. There is no all-time physical halt alarm here.

## Run the checks

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_pulse23 --program '++.-'
python -m unittest discover -s tests/python/general -p test_grid_revisit_pulse23.py
```

The two runs on each layout differ initially only at site −79.
The parallel receiver example has operand pairs 00, 01, 10, 11 in that
order. Each four-character string below gives the raw values in order.

| Pin | K | Offset 203 at arrival | One tick later | Two ticks later | Carry and sum at tick 14 |
| --- | ---: | --- | --- | --- | --- |
| 0 | 1 | 0000 | 1110 | 1001 | 0111 and 1001 |
| 1 | 2 | 1111 | 0001 | 0110 | 0001 and 0110 |

The replay prepares all candidate epochs without knowing the final count.
It samples the raw end marker to locate the result. An exact finite
rewind followed by an ordinary Rule 30 run, AVX-accelerated when
available, makes the calculation short. Epochs appear in reverse order in
the short replay. The proof places the values on the original forward
orbit at exponentially separated dates. The diagnostic mode changes one
cell in a separate copy and measures the immediate physical consequence.

## How the clock counts

Ray r at tick t means site t−r. Two adjacent cells, on rays n−1 and
n−2, determine a trit. In that order 00 gives 0, 01 gives 1, and 1x gives
2. In the inverse-time description a counter at boundary n consists of
K copies of `02002121212121212121212` and one of three end words
`102`, `121`, `212`. The end word may change during transport. The
three-word set is closed. Its first trit is always nonzero.

A 13-ray word adds the four known trits `1212` in front of this description,
preserving all complete pulses and the marker class. Six such pieces
at successive clock phases give 24 known trits, one extra trit followed
by one complete pulse. This makes a compact increment possible.

| Command | Raw rays | Inverse ticks consumed | Count change |
| --- | ---: | ---: | --- |
| + | 78 | 1 | +1 |
| . | 13 | 4 | 0 |
| − | 13 | 27 | −1, requires positive count |

Each instruction restores the exact remaining material at its own
boundary. Installation uses the program and operand words before
setting the input cell. Finite operand lists, padded with zeros, give
a period-372 western exterior and a blank eastern exterior.
The commands use different lengths and durations. In fact each
change equals `(4 × rays / 13 − inverse ticks) / 23`. Thus the program
determines the net displacement before execution. No conditional
jump among arithmetic commands is implied.

## What actually controls the gates

Let epoch j range from 0 through K. In the first receiver put
`A = (j == K)` and `z = stored XOR (j mod 2)`.
At the first tile the following raw cells have fixed behavior at
each epoch. Offsets are measured from the boundary after the program.

| Relative tick | Offset | Raw value |
| --- | ---: | --- |
| 0 | 17 | A |
| 0 | 18 | NOT A |
| 0 | 19 | NOT z |
| 0 | 20 | A equals z |
| 0 | 12 | A AND (NOT z) |
| 1 | 12 | A XOR (NOT z) |
| 1 | 20 | A OR z |
| 1 | 21 | NOR of A and z |

The two values at offset 12 are the carry and sum of the half adder.
The Rule 30 update at offset 20 uses the previous cells at offsets
18, 19 and 20. In the diagnostic, flipping just offset 18 changes
that output if and only if z is high.

In the second receiver at the selected epoch `s = K mod 2`. Every
tile has two operand bits a and b. Offsets 201, 202 and 203 contain
`NOT a`, `NOT b` and `NOT s`. The next update writes
`s XOR (a AND b)` at 203. The new cells at 201 and 202 have OR equal
to `a OR b`. The second update at 203 therefore writes
`s XOR a XOR b`. A separate cone at offsets 141 and 142 contains
carry and sum after 14 ordinary ticks. Selecting any other Boolean
table changes only the read position and delay.

## Physical schedules and proof map

Write N for 80 plus the total command width, C for the total inverse
ticks, and m for the requested number of simultaneous tiles. Let
`D(j,m) = C + N + 24j + 372m + 16`.
The parallel read begins at `2^D(K,m) − C − 23K`.
Tile i begins at ray `N + 372i`. The first receiver's epoch j begins
at `2^(D(j,1) + 1) − C − 23j − 3`. Its read locations are independent
of the initial count. The marker and control statements are guaranteed
through j = K, with no restriction on later matches.

All theorem names below are in `Rule30.Grid.Revisit.Pulse23`.

* [transit](../../../Rule30/GridRevisitPulse23.lean) proves closure of
  the three markers. [Op.run](../../../Rule30/GridRevisitPulse23Command.lean)
  handles each update with an arbitrary suffix.
* [Release.gate](../../../Rule30/GridRevisitPulse23Release.lean) checks a
  compact receiver. [Bank.partialUpdate](../../../Rule30/GridRevisitPulse23Bank.lean)
  extends the toggling phase to arbitrary data.
* [ready and write](../../../Rule30/GridRevisitPulse23Run.lean) cover
  the whole program. [snapshot, release and periodic](../../../Rule30/GridRevisitPulse23Physical.lean)
  give forward coordinates and the exterior.
* [Door.pre](../../../Rule30/GridRevisitPulse23Door.lean) locates the
  physical control cells. [Door.arithmetic and Door.enable](../../../Rule30/GridRevisitPulse23DoorAdder.lean)
  give the half adder and the selective intervention.
* [Logic.broadcast](../../../Rule30/GridRevisitPulse23Logic.lean) covers
  both operands. [Logic.sample and Logic.pin](../../../Rule30/GridRevisitPulse23LogicRun.lean)
  locate every tile and the single input.
* [Logic.chain and Logic.adder](../../../Rule30/GridRevisitPulse23LogicAdder.lean)
  prove the successive updates and full addition.
  [Logic.every](../../../Rule30/GridRevisitPulse23LogicTable.lean)
  checks all 256 truth tables.
