# Two successive writes from a travelling bit

A four-cell word `110c` travels west through blanks forever. Two prepared
destinations can change its bit in succession. The second operation receives
the value actually written at the first, with no intermediate edits. All
five input bits vary independently.

## Where the writes occur

Let `F(t,j)` be the cell at physical position `p−t−j` after `t` ticks.
The four visible bits, in increasing site order, are `F(t,3)…F(t,0)`.
The local rule gives

```
F(t+1,j) = F(t,j+2) XOR (F(t,j+1) OR F(t,j)).
```

In the blank corridor west of the four bits, the entire pattern advances
one site west and toggles `c` every tick. In coordinates moving **east**
at unit speed, the output at tick `t` is on ray `2t` and supplies the
next write on ray `2t+2`. The old bit on that next ray is always 1.
[Marker.forever and Marker.chain](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarker.lean)
prove this for every tick, with any eastern exterior.

## Two conditional destinations

Install a 24-cell word at positions `p−23` through `p`, in this order.

```
[3 closing bits] b a [10 bridge bits] y x 000110c
```

The bridge depends only on the first pair `(x,y)`. In order 00, 01, 10,
11 its ten-bit binary values are 0, 325, 731, 438. The closing bits depend
on both pairs. Neither table takes the incoming control as input.

| Tick | Visible word |
| ---: | :--- |
| 0 | 110c |
| 4 | 110f |
| 5 | 110(1−f) |
| 6 | 110f |
| 7 | 110(1−f) |
| 10 | 110g |

Here `f = y XOR (c AND NOT x)` and `g = b XOR (f AND NOT a)`.
The first write updates the ray initially holding `y` at offset 8.
The second updates the ray initially holding `b` at offset 20.
For instance, with `a = 0` the second destination toggles exactly
when the first result is 1. With `a = 1` it keeps its original value.
The correction bits may change when the operands change.

[Marker.twoWrites](../../../Rule30/BobbinLogicTailPrimeEpochSwitchMarkerPair.lean)
checks the finite table in the Lean kernel and lifts it to every exterior
and every translation by exact causal cones. It includes the locations of
all five input cells. The closing table appears in `Marker.closure`.

## Replay and scope

Run `make orbit_fast` and then
`python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_marker`.
The [regression](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_marker.py)
replays 32 assignments on three exterior and translation choices each,
and samples every tick of both blank-corridor controls through tick 4,096
using the native runner. The Python fallback shortens the corridor test.

Only the blank corridor has an infinite repetition proof here. The two
destinations use initially prepared operands. Restoring four cells does
not imply restoration of all future operand blocks. The calculation
provides no general memory loop or halting detector.
