# A westbound sender that can keep listening

[Lock](../solo_lock/README.md) shows that a complete quiet
Solo trial rules out a later launch. Two different active states A
and B can instead keep listening. They move **one site east every
eleven ticks**. Real eastern bits can change the state, end listening
permanently, or send a packet west. The detector is stationary at
site zero. It reports the first disagreement with that same cell
137 ticks earlier.

[Lean](../../../Rule30/WatchHeadCanalSoloArmedResult.lean) verifies three
autonomous runs from one common layout. Two runs make the **same
nineteen consecutive active observations**. At tick 198 a generated
cell differs. One run sends the westbound packet, the other continues
for two more active observations and stays quiet forever. Changing
that one generated cell on the first run suppresses the alarm forever.

**Scope.** The sender listens to a physical eastern suffix. We have
no construction yet supplying those bits from the eight-rule Track
computation. The general receiver theorem has no time limit. The
natural examples establish finite waiting lengths, with no proof of
arbitrarily long active waits. Some incoming data can also close the
sender permanently. A fixed-site halt detector for a universal program
is still open.

## Two live states

At a site J put 32 bits with the low bit first, preceded by the
[Steer](../../quick_library/steer/README.md) plate aligned at J. Every bit farther
east is arbitrary. The following table counts the 4,096 possible
12-bit continuations for the next step. The counts are local
possibilities. Successive continuations need not be independent.

| Current word | Return A | Return B | Lock quiet | Launch C | Launch D | Launch F |
|---|---:|---:|---:|---:|---:|---:|
| A = `0x2a9c7f2a` | 559 | 1928 | 1609 | 0 | 0 | 0 |
| B = `0xea9c7f2a` | 1364 | 752 | 1468 | 264 | 24 | 224 |

After eleven ticks the plate is intact up to J+1. The 32 cells from
there belong to one of these six classes. [Choices](../../../Rule30/WatchHeadCanalSoloArmedChoices.lean)
exhausts every eastern case. The quiet word `0xaa9c7f2a` runs east
forever. The [launch words](../../../Rule30/WatchHeadCanalSoloArmedRoute.lean)
C = `0x9e9c7f2a`, D = `0xde9c7f2a`, F = `0x5e9c7f2a` all produce
the four-cell west entrance `0010` after six or seven more laps.
That entrance becomes the usual westbound `0001` after another
65 ticks, nineteen sites farther west. Nothing to the east can
reverse this launch.

## A fixed alarm with no hop alignment

For every J ≥ 137 and every eastern continuation,
[Following.station](../../../Rule30/WatchHeadCanalSoloArmedStation.lean) proves
that the stationary alarm fires **if and only if** some live lap
requests a launch. The detector does not know J, the lap number, or
the packet's arrival time. It does not even need J modulo 19.

A live return or a quiet lock keeps the site on the plate. The first
137 ticks fix the waiting waveform. If a westbound marker could cross
site zero without disrupting it, the reference rhythm at zero and
the original plate farther west would force every site to its west
to stay on the plate. The marker eventually supplies a contradiction
at one of those sites. [Clock](../../../Rule30/WatchHeadCanalSoloArmedClock.lean)
proves this crossing argument. The alarm can equivalently be checked
as a fixed predicate on a single 275-cell row by evolving its center
for 137 ticks.

## Three runs and one causal check

All rows have the same 137-periodic western plate, a 284-bit record
starting at J, and a completely free eastern continuation. An initial
bit offset is measured from J. The receiving dates in the table are
raw accelerated observations at J = 137. Lean proves occurrence or
permanent absence at every allowed distance.

| Initial row | First exit from A or B | Tick of exit | First site-zero disagreement |
|---|---|---:|---:|
| Early, flip bit 87 of the late input | C | 165 | 764 |
| Late | F | 209 | 816 |
| Quiet, flip bit 100 of the late input | Lock | 231 | Never |
| Late with diagnostic edit at tick 198 | Lock | 209 | Never |

At tick 198 both the late and quiet runs have B starting at J+18.
The cell at **J+51** is low on the late run and high on the quiet run.
Seven bits after B read `0011100` on the late branch. Set only the
second one to high, producing `0111100`. Eleven ticks later the
sender locks quiet regardless of every more distant bit. [Veto](../../../Rule30/WatchHeadCanalSoloArmedVeto.lean)
proves this separate intervention and [Records](../../../Rule30/WatchHeadCanalSoloArmedRecords.lean)
checks the actual earlier history from the initial patch.

## Reproduce

```sh
make orbit_fast
python -m research watch_head_canal_solo_armed
python -m unittest discover -s tests -p 'test_watch_head_canal_solo_armed.py'
lake build Rule30.WatchHeadCanalSoloArmedResult
```

The tests compare scalar and accelerated histories, enumerate both
12-bit input tables, and try every starting residue modulo nineteen.
