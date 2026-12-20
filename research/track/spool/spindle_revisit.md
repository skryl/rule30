# Rewriting the same X byte

An eight-cell [Spindle](spindle_reel.md) letter can be read, changed
and reread indefinitely on the **same eight right-moving rays**. A
second register uses this literal byte as the low digit of a three-bit
counter. Both run in ordinary Rule 30 with fixed periodic stock to the
east. Every site west of the displayed register is free.

```sh
python -m research.track.spool.spindle_revisit 0 0
python -m research.track.spool.spindle_revisit 0 0 --edit 1 control
python -m research.track.spool.spindle_revisit 5 1 --counter --cycles 9
python -m research.track.spool.spindle_revisit 5 1 --counter --cycles 9 --edit 3 high
python -m unittest tests.python.track.test_track_spool_spindle_revisit
```

The replay samples ordinary Rule 30 light cones, using AVX-512 where
available. The optional diagnostic edit flips a single cell immediately
after sampling the specified tick. The arithmetic in the tests generates
expectations separately. Nothing feeds those expectations into the run.

## One controlled letter

Frame position `j` at tick `t` is ordinary site `j+t`. For the examples
the block starts at frame position zero. A byte is printed in tag order,
east to west, so `X(0)=10000000` and `X(1)=01000000`. Each integer below
stores its westernmost site in bit zero.

```text
L(a) = 128 >> a
seed = 256 (0x54fa + 0x2000 c) + L(a)     23 cells
east = repeating 0x304d                    14 cells per copy
```

Only positions 6 and 7 depend on the initial data bit `a`. Position 21
is the independent control `c`. The block performs `a' = a XOR (NOT c)`
every 1536 ticks. All the surrounding bits within the 23 cells return
to their original values. The control is preserved between turns.

| Tick within turn | Frame positions | Content |
| --- | --- | --- |
| 0 | 0 through 7 | X(a) |
| 1 | 21 | NOT c |
| 1132 | 8 through 15 | X(c) |
| 1534 | 7 | a' |
| 1536 | 0 through 7 | X(a') |

Flipping position 21 one tick into any turn changes the displayed X(c)
and the choice of operation on this and **all later turns**. Flipping
position 7 two ticks before the end of a turn changes the emitted
letter while leaving the control intact. Either way the resulting block
enters the same invariant again. Both interventions test causality.
Ordinary runs need no interventions.

## Three-bit register

The other circuit occupies just 22 cells. Its independent enable
`c` at position 19 selects addition of one modulo eight when high and
a hold when low. Write `v = 4 h + 2 m + a` with three ordinary bits.

```text
seed = 1024 (0x4ec + 512 c) + 4 L(a) + 2 (a XOR m) + h
east = repeating 0x14b2ad3                 26 cells per copy
```

After every 544 ticks the same layout encodes `(v+c) mod 8`. Positions
2 through 9 contain the complete new X(a). Positions 0 and 1 contain
the high bit and the XOR of the lower two bits. For example the enabled
register starting at five reads `5 6 7 0 1 2 3 4 5`. Flipping the high
pin at the third return changes the following readings to
`5 6 7 0 5 6 7 0 1`. The zero at the edited return is sampled before
the intervention. An edit to the enable changes the mode and preserves
all three bits of data at that instant.

## Proof and limits

The east side supplies a repeating pair of boundary sites in the moving
frame. The respective temporal periods are 12 and 17. One update of a
packed register with those two sites attached to its east is
`x XOR ((x >> 1) OR (x >> 2))`, trimmed to the register width. Lean
checks one full return for every register state, proves the boundary
for every tick, and inducts on the number of returns.

| Module | Main results |
| --- | --- |
| [Revisit](../../../Rule30/TrackSpoolSpindleRevisit.lean), [Check](../../../Rule30/TrackSpoolSpindleRevisitCheck.lean) | Boundary, exact one-turn checks |
| [Run](../../../Rule30/TrackSpoolSpindleRevisitRun.lean), [Cause](../../../Rule30/TrackSpoolSpindleRevisitCause.lean) | `forever`, `Live.select`, `Live.write` |
| [Byte](../../../Rule30/TrackSpoolSpindleRevisitByte.lean), [ByteRun](../../../Rule30/TrackSpoolSpindleRevisitByteRun.lean) | Three-bit register, `Live.turn`, `Live.select`, `Live.toggleHigh` |

The repeated computation stays finite-state. The eight values of the
counter and the eight rules of the tag source are different objects.
These registers alone provide neither a queue of growing length nor
a halt signal for the universal source. Their observations move east
by one site per tick, so a stationary detector would require a further
physical connection.
