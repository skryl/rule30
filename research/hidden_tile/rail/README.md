# A compact permanent bit

A 40-cell seed transports one bit forever. The eastern tail
is zero. The western tail is the ordinary period-26 tile
0x1ca53f4. Its bit 25 abuts the seed. Write the number
0xa0a9ca53f4 in little-endian order at sites 0 through 39,
then choose the value at site 11. For every nonnegative m,

~~~text
run(seed, 68m, 11 − 10m) = seed(11).
~~~

[Rail.input, reads and written](../../../Rule30/HiddenTileRailCode.lean)
prove that site 11 is the sole difference between these initial
rows. Start with a zero and choose any sample n. In a separate
diagnostic run, change just the sampled site to one. All readings
from the changed row onward are one.

## How the bit persists

An early pulse encodes one. A pulse running 17 ticks later encodes
zero. At either phase the ordinary western carrier remains intact
up to a precise moving boundary. Each 68 ticks replace 78 sites
of this carrier with a new live pulse state and move that boundary
ten physical sites west. The [transfer proof](../../../Rule30/HiddenTileRailTravel.lean)
accepts arbitrary eastern continuation after one of a family of
finite prefixes. The [single-site change](../../../Rule30/HiddenTileRailWrite.lean)
on a delayed prefix produces a standard early pulse at the next
sample. This uses [a kernel-checked transition table](../../../Rule30/HiddenTileRailCheck.lean).

## Store a calculated result

The same two fixed tails support a variable-length program of
[carry commands](../buffer/README.md). The input includes one
independent carry-in bit e. Each command updates it to
(e OR data) AND enable. For k commands define

~~~text
L = k + 16 − (k mod 17)
D = 48 + 830L
~~~

A suffix of L − k Propagates aligns the clock. The carry-in site
is 141L + 22. At every tick D + 68 + 68m, site 1 − 10m holds
the complement of the final carry. At any sample the separate
one-cell write test also works for this calculated bit.
[Rail.formula, sum and order](../../../Rule30/HiddenTileRailMachine.lean)
give the resulting nested Boolean expression, addition overflow
and integer comparison. [Rail.pivotal](../../../Rule30/HiddenTileRailEffect.lean)
also proves the effect of clearing a candidate cell within the
program. At a Generate or Propagate command this changes every
storage sample exactly when the candidate is one and every
remaining command propagates.

The installer prepares lower strips by inverse XOR and OR
operations, as in the carry construction. It never propagates
the logical carry. [Western synchronization](../../../Rule30/HiddenTileRailWest.lean)
bounds the entire initial patch to the interval

~~~text
[−D − 26(6D/17 + 1), 141L + 57).
~~~

This interval and the sample coordinates depend only on the
number of commands. The proof covers unlimited storage time
without increasing the initial patch.

~~~sh
python3 -m research hidden_tile_rail 0 16 --write 4
python3 -m research hidden_tile_rail 0 16 --commands GPKG --clear 3
python3 -m unittest discover -s tests -p test_hidden_tile_rail.py
~~~

The replay samples each tick before the optional diagnostic
change. The main orbit always uses unmodified Rule 30.
The readout moves west. The stationary detector is a separate
construction in [Buffer](../buffer/README.md). The stored
result does not yet control an indefinite sequence of subsequent
writes or an unbounded queue.
