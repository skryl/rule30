# A one-cell NAND return and a conditional counter reload

[Executable replay](spindle_portal_shade_latch_rotor_nand.py) ·
[Reference tests](../../../tests/python/track/test_track_spool_spindle_portal_shade_latch_rotor_nand.py) ·
[Eight-state processor](spindle_portal_shade_latch_rotor.md)

The [return proof](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandLoop.lean)
identifies every NAND operation on one ordinary Rule 30 orbit. A generated
bit expands into a 35-ray register. A single command cell selects a
write. The result returns to a one-cell input that can start the next
operation. A counter can also supply this input and receive a new count.

## Where the bit goes

Ray `r` at tick `t` means site `t−r`. Start with the incoming bit
`a` on ray `n`. The table uses offsets from that tick and ray.

| Tick | Ray offset | Reading |
| ---: | ---: | --- |
| 0 | 0 | Incoming bit |
| 81 | 113 through 147 | Phase 5, marker 2 for zero, or phase 1, marker 0 for one |
| 81 | 123, 125, 151 | `a`, `NOT a`, command bit `c` |
| 161 | 249 through 283 | Phase 1, marker 1 or 2 |
| 161 | 256 | `a AND c` |
| 180 | 286 | `NAND(a,c)`, used by the next operation |

At the write cut the 16 cells following the register hold `0xf676 + 8c`
with the low bit first. Both possible outputs denote a set marker in
the older Boolean encoding. Their difference at the seventh offset
stores the product. A three-ray plate converts this distinction into a
single complemented output. An alternative 197-ray plate takes 136
ticks and restores the whole register with that phase bit and marker
zero. On a separate holding row, a period-four `0111` continuation
retains the two marker representations at the sampled laps.

The command pin is a literal cell **at the write cut**. Changing a
later command can change many initial cells during preparation. The
compiler takes the command sequence and dimensions. It never reads
the running value. The optional `--flip` is a separate intervention
after sampling one command pin.

## Two counter branches

A command `c,h,l` uses the incoming nonzero bit as `a`. The NAND
result sets the speed of a fresh counter. The next `h` records
increment only at high speed and the next `l` only at low speed.
The resulting count supplies the next nonzero bit on the same orbit.
A command takes `195 + 495(h+l)` ticks and advances `327 + 713(h+l)`
rays. A separate terminal supply of period 713 tests continued growth.

The AVX-512 replay gave these readings for `1,3,0 1,2,0`. Only site
−2 differs between the two initial rows. All samples come from forward
evolution. The count reader measures the number of high samples
15 ticks apart before the first low.

| Initial bit | First count | Second count | Count after four terminal records |
| ---: | ---: | ---: | ---: |
| 0 | 3 | 0 | 0 |
| 1 | 0 | 2 | 4 |

The alternative closed row tests for eight successive bits `01101101`
at site −6. For the single command `1,1,0`, input 1 produced the first
match at tick 139,789. On input 0 the replay saw no match through
141,934. A finite run alone cannot establish all-time silence.

## What holds for all time

[Pin](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandPin.lean)
and [Loop](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandLoop.lean)
prove every stage of the 180-tick operation and its reuse. The
compiler prepares the command supply independently of the incoming
bit. An eventually periodic command stream has an eventually periodic
physical supply.

[Count](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandCount.lean)
uses the result to choose the next count.
[Cycle](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandCycle.lean)
proves the repeated case. For every positive k, repeating the command
`1,k,0` from a low input alternates k and zero indefinitely.
The two possible incoming bits share the same periodic exterior
for this fixed command. The period can depend on the command.

After any finite script,
[Flow](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandFlow.lean)
uses its last nonzero test to choose between growth and zero for
every subsequent visit on a common periodic tail. On the separate
closed layout,
[Alarm](../../../Rule30/TrackSpoolSpindlePortalShadeLatchRotorMemoryNandAlarm.lean)
proves that the eight-bit word occurs at site −6 **if and only if**
the script ends with a false bit. This includes all-time silence
on the other branch. The script length is fixed at installation.

```sh
lake build Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNandAlarm
make orbit_fast hidden_tile_pin
python -m research.track.spool.spindle_portal_shade_latch_rotor_nand 0 1,3,0 1,2,0 --visits 4
python -m research.track.spool.spindle_portal_shade_latch_rotor_nand 1 1,3,0 1,2,0 --visits 4
python -m research.track.spool.spindle_portal_shade_latch_rotor_nand 1 1,1,0 --alarm
python -m unittest tests.python.track.test_track_spool_spindle_portal_shade_latch_rotor_nand
```

The branch **discards the old magnitude**. Its two quotas are chosen
in advance. No result here recycles the whole eight-rule word,
preserves an arbitrary positive count across a branch, or supplies a
halting detector for an unbounded program.
