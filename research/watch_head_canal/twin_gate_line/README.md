# A generated result reaches a distant clock

The [Twin Gate](../twin_gate/README.md) writes two bits, runs
a small cyclic tag program and either empties its tape on one of two
laps or keeps going. The same Rule 30 orbit now sends the result
west through arbitrarily many [Canal stations](../overview/README.md).
**No bit is changed during an ordinary run.** At site −3 watch for
the first four consecutive readings 1001, starting at tick zero.

For a distance parameter n ≥ 0 put D = 451 + 533n. The sender lives
near D. This table uses n = 0. Increasing n by one adds 1,677 ticks
to the final column and leaves all the other dates unchanged.

| Input uv | Generated AB | Tape at 17 | First empty and first 1001 at D−3 | D−21 at ticks 386, 399 | Packet at D−41 | First 1001 at −3 |
| --- | --- | --- | ---: | --- | ---: | ---: |
| 00 | 00 | 0110 | 71 | 11 | 465 | 1,763 |
| 11 | 00 | 0110 | 71 | 11 | 465 | 1,763 |
| 10 | 10 | 1110 | 84 | 01 | 478 | 1,776 |
| 01 | 11 | 1100 | Never | 00 | Never | Never |

All four inputs have **the same upper padding**. The only variable
cells are u at D+35, v at D+31 and the complement of u at D+25.
At tick 17 the two results are A = u XOR v and B = v AND !u.
The cyclic program (0, 1, 01) reads A1(!B)0. The tape display
uses fixed data and occupancy cells as in Twin Gate.

## Four tests after the possible first-empty dates

The result appears at D+7 on tick 87 and D−22 on tick 129. At both
sites a high means the unedited tape empties. The two later samples
at D−21 distinguish the two finite dates.

On separate runs, flip **one** of the four cells in spacetime. Each
flip reverses whether the remote detector ever reports. This is true
for all four inputs. The complete orbit through tick 84 is unchanged.

| One flip | If uv = 00, 10 or 11 | If uv = 01, packet at D−41 | First remote 1001 on edited 01, n = 0 |
| --- | --- | ---: | ---: |
| D+7 at 87 | Silent forever | 244 | 1,542 |
| D−22 at 129 | Silent forever | 205 | 1,503 |
| D−21 at 386 | Silent forever | 465 | 1,763 |
| D−21 at 399 | Silent forever | 478 | 1,776 |

On input 01, raising the cell at D−21 one lap later reproduces the
later of the two natural arrival dates. On input 10, that cell is
naturally low at 386. Raising it at that time cancels the later
report. The surrounding state matters. A high at that site alone
does not suffice to launch a packet on every input.

These edits test causal dependence. The theorem does not require
them for computing or detecting the ordinary outcome. On edited 01
the source tape agrees with the endless run through tick 84. The
post-edit source need not continue that computation.

## How far the result travels

Start with the [Twin Gate installation](../twin_gate/README.md)
shifted by D. Write `0x682D119033FC8A` low bit first in the 505 cells
D+36 through D+540, padding the high end with zeros. Everything
farther east is free. The western medium starts in phase 4 at D−164.
The initial patch has 704 cells at every distance.

On every active branch, the station at D−41 first receives the standard
16-bit packet `0x0ADB` after preparation. There are 10 + 13n further
crossings, each 41 sites west in 129 ticks. Site 0 sees its first
spatial 01 eight ticks before site −3 completes 1001. All previous
samples at −3 follow the same 13-tick rhythm. The inactive branches
follow it forever.

[Check](../../../Rule30/WatchHeadCanalTwinGateLineCheck.lean) verifies the
finite part of every route and the individual cell values.
[Flow](../../../Rule30/WatchHeadCanalTwinGateLineFlow.lean) proves ordinary
delivery or entry into a permanent quiet set.
[Travel](../../../Rule30/WatchHeadCanalTwinGateLineTravel.lean) extends this
across any distance. [Alarm](../../../Rule30/WatchHeadCanalTwinGateLineAlarm.lean)
and [Result](../../../Rule30/WatchHeadCanalTwinGateLineResult.lean) cover both
receiver types, the source tape, the four tests and their timing.

The number of receiving stations is unbounded. The sender has four
inputs, two possible first-empty dates and four fixed diagnostic
times. Coupling this kind of return to an arbitrarily late queue
decision remains open.

```sh
make orbit_fast
python -m research watch_head_canal_twin_gate_line
python -m research watch_head_canal_twin_gate_line 01 --flip early
python -m research watch_head_canal_twin_gate_line 01 --flip late
python -m unittest discover -s tests -p test_watch_head_canal_twin_gate_line.py
lake build Rule30.WatchHeadCanalTwinGateLineResult
```
