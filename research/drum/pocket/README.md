# Two deliveries with quiet intervals

A pair of bits can now stay in the [ThreadPair](../../moving_reel/thread_pair/README.md)
register without appearing at the Drum pins. A finite western program
specifies exactly which blocks emit a bit. The same program works for
all four initial pairs, with a fixed period-143 western exterior and
blank east. After startup, **all other early and late pins are low**
for the entire installed program.

Take any launch blocks u and u+1 and any two later blocks v and w,
where u+1 < v < w. Program four emissions there and holds elsewhere.
The ordinary orbit emits a, b, a, b. The gap between deliveries is
arbitrary. In particular, for v = 3u+K and w = 3(u+1)+K the two copies
meet the [Tern](../../penta/tern_window/README.md) timing law exactly.

## One run

For u = 4, K = 7 and 30 blocks, put two ones at the input sites.
The table lists **every high** at the early and late pins after
startup within these 30 blocks.

| Block | Early tick | Late tick | Site | Value |
| ---: | ---: | ---: | ---: | --- |
| 4 | 251 | 259 | −116 | a |
| 5 | 290 | 298 | −134 | b |
| 19 | 836 | 844 | −386 | a |
| 22 | 953 | 961 | −440 | b |

The early tick is 95+39k and the site is −44−18k. Seven ticks later
one site east the complement is present. The positive late tap is eight
ticks after the early pin, at its original site.

In a **separate diagnostic copy**, flip only the late tap of block 4.
The high at block 19 disappears. Block 22 still delivers a one. Flipping
the second tap instead changes only the second delivery. Both flips
can be combined. The [affine theorem](../../../Rule30/DrumPocketAffine.lean)
proves these dependencies for every pair of legal dates.

## Instructions

Each instruction takes 39 ticks and shifts the register 18 sites west.
The three hex columns specify the western trace, initial arm and
conditional neighbor trace of the [block](../../../Rule30/DrumPocket.lean).

| Command | West | Arm | Neighbor | Early and late | New pair |
| --- | --- | --- | --- | --- | --- |
| E, emit | 767cf7fff7 | 372ac | 103000008 | a | b,a |
| H, hold | 766cf5fe77 | 3da65 | 182000180 | 0 | a,b |
| S, silent swap | 767ce777f7 | 2678 | 102100008 | 0 | b,a |

The [kernel check](../../../Rule30/DrumPocketGate.lean) allows both eastern
neighbors at every step, including the spare encoding of 10.
[Advance](../../../Rule30/DrumPocketStep.lean) restores the entire remaining
program. [Startup](../../../Rule30/DrumPocketLoad.lean) uses literal sites
5 and 1. The [port](../../../Rule30/DrumPocketPort.lean) and
[clock](../../../Rule30/DrumPocketClock.lean) theorems allow any finite command
string. The [exterior](../../../Rule30/DrumPocketFixed.lean) is independent of
that string beyond its finite patch.

[Timed](../../../Rule30/DrumPocketDelay.lean) gives all three pin values for
every programmed block. The two bits remain available after delivery.
The construction still needs a way to store arbitrarily many independent
pending bits and admit them to the interpreter on the same orbit.
The program length is chosen at installation. Quiet pins during the
program give no guarantee about pins beyond it or other sites and ticks.

## Replay

```sh
make orbit_fast
python3 -m research drum_pocket
python3 -m unittest discover -s tests -p 'test_drum_pocket.py'
lake build Rule30.DrumPocketAffine
```
