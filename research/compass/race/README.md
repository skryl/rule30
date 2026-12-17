# Finding a pop by the longest contact

On the exact [Queue](../../compass_queue/overview/README.md) and [Ring](../ring/README.md)
initial patches, a fixed number of two-cell flights identify the
true pop. Each flight starts at the first firing of a stationary
gate. No tap positions, clear-band tests, or stored rows are needed
to identify a pop.

**This is an external observer.** It places gates at a growing
spacing, follows moving pairs, compares flight lengths, and arms
the next contest. A pop is confirmed after its actual occurrence.
The calculation preserves the original command boundaries. These
tests do not identify marked launches without tracking the run.

## Openings and contacts

Take spacing U, initially P on Queue and 32 on Ring. Count ordinary
ticks and positions relative to the given command launch.

| Layout | Station offsets in units of U | Gate at offset a | Next spacing |
| --- | --- | --- | --- |
| Queue | 1, 3, 7 | First one at site a + header length + 1 | 8U |
| Ring | 1, 3, 5, 7, 9 | First difference between a + 6 and a + 149 | 16U |

The header length is the bit length of Queue's table. Ring emptiness
is visible immediately at ray 2 and needs no contest. Each station
opens exactly at tick a. At each opening a pair starts traveling
west. After d more ticks the pair is

```
(a − d − 3, a − d − 2).
```

Read it until the first departure from 01. Score 2d for a zero on
the right and 2d+1 for 11. Compare scores, including this final
parity bit. The highest score wins.

On a nonempty Ring launch the winner is exactly the pop. On Queue
a win by 1 means a one and a win by 3 means a zero. The winning
opening is again the pop. A win by 7 denotes empty. This is a
later confirmation of the original Queue empty test at 3U and has
no subsequent command.

## Why the scores work

At a current launch whose stream index is 2^k times an odd integer
r, the unit is P · 2^k. An opening at multiplier n has stream index
2^k · (r+n). The first departure measures the distance to the
nearest lower one. These distances strictly increase with the
exponent of two in that index.

For Ring, exactly one candidate b makes r+b an odd multiple of
16. For Queue the analogous multiplier is eight. If this multiplier
is M, all other candidates have a smaller exponent and hence a
smaller score. The proof uses these facts without evaluating an
exponent or stream index in the observer.

All contacts finish strictly before tick (b+M)U. For the winner
this follows from the flight bound. For another competitor let
D be the largest power of two dividing r+n. Its flight lasts less
than DU. Also D divides b+M−n, which is positive, so n+D ≤ b+M.
Even with no append the observer can arm the next contest in time.

## Recovering the past pop from the current geometry

Continue a winning pair's right coordinate p westward after contact.
The coordinate stays available to the observer, even when that pair
stops spelling 01. At any later tick t the position is p = −2+2a−t.
Let L be the current leftmost one and R the current right front.
Write R₀ for the initial right front.

```
Width at the pop = p − L
Pop origin       = (p + R + 2 − R₀) / 2
```

The width equals twice P times the stream index of the surviving
tape. The formulas follow because the left edge and the tracked
coordinate travel west at equal speeds. On Ring the measured width
is exactly the one used in [Beam](../beam/README.md).

At confirmation, all five earlier Ring control bits can be read
from the current row. For each former ray j in 15, 69, 85, 119, 142,
read

```
h = ((R − p − 8) mod 26) / 2
R + 1 + ((j − 7 − 110h) mod 143).
```

This corrects the periodic carrier phase using the distance modulo
26. It never reads outside the current 143 cells beyond R.

## Proof and replay

[Contact](../../../Rule30/CompassRaceContact.lean) and
[Station](../../../Rule30/CompassRaceStation.lean) identify the physical
events. [Order](../../../Rule30/CompassRaceOrder.lean) proves the general
winner and deadline. [Ring](../../../Rule30/CompassRaceRing.lean) and
[Queue](../../../Rule30/CompassRaceQueue.lean) specialize it.
[Read](../../../Rule30/CompassRaceRead.lean) proves the Boolean tests give
the original pop relations. [Next](../../../Rule30/CompassRaceNext.lean)
proves the time bound for every subsequent set of gates.
[Relay](../../../Rule30/CompassRaceRelay.lean) and
[Stamp](../../../Rule30/CompassRaceStamp.lean) prove current-row recovery.

```sh
lake build Rule30.CompassRaceStamp
python3 -m unittest discover -s tests -p 'test_compass_race.py'
python3 -m research compass_race ring 10
python3 -m research compass_race ring 11
python3 -m research compass_race ring 01
python3 -m research compass_race queue 00
python3 -m research compass_race queue ''
```

The replay uses complete patches and checks every sensor bit
against independent light cones. Queue examples use a one-entry
program with an empty appendant. The AVX-512 runs give

| Layout | Tape | Scores in opening order | Winning tick | Confirmation | Width |
| --- | --- | --- | ---: | ---: | ---: |
| Ring | 10 | 23, 13, 14, 13, 22 | 32 | 299 | 207,872 |
| Ring | 11 | 13, 14, 13, 23, 13 | 224 | 294 | 209,920 |
| Ring | 01 | 22, 13, 14, 13, 23 | 288 | 299 | 209,920 |
| Queue | 00 | 13, 22, 14 | 96 | 231 | 2,560 |
| Queue | Empty | 13, 14, 22 | 224 | 235 | 512 |

The final width on an empty Queue belongs to its confirming
opening. Scores 22 and 23 take the same number of ordinary ticks.
Their final right bits distinguish them.
