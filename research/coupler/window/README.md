# A fixed marker two ticks before contact

Read the four specified cells of `111??0` at sites −2 through 3
on every tick. The two question marks can have either value.

Start a Canal station at site 0 with the usual western medium in phase
11. Give sites 1 through 5 the word `01101` in increasing order
(`0x16`, low bit first). Everything farther east is free.

**The first marker at tick t is equivalent to the first 01 at the
station at t+2.** Either both events happen or neither happens.
The three highs identify phase 9 physically as long as the station
is intact. At that phase a low at site 3 alone decides the report.
The marker needs no external phase counter or schedule.

This gives a target for a moving source. The open problem is making a
general cyclic tag computation produce the marker exactly on termination.

## Input conditions for every phase

The following table applies at an intact station after 16 quiet ticks,
even with an arbitrary initial eastern half. It also applies immediately
with the five-cell header above. Each expression guarantees the first
station 01 after the stated delay if the station has been quiet so far.
From phase 4 through phase 11 each expression is also necessary for
that arrival time.

Use `a b c d e f g h` for the current bits at sites 1 through 8,
`!` for negation, `&` for AND and `|` for OR.

| Phase | Input condition | Ticks to 01 |
| ---: | --- | ---: |
| 12 | `!e & (f \| !g)` | 12 |
| 0 | `(!d & e) \| (!f & (!d \| !e))` | 11 |
| 1 | `d XOR e` | 10 |
| 2 | `!d & (e \| f)` | 9 |
| 3 | `(c & (d \| e)) \| (!d & e)` | 8 |
| 4 | `!d \| (!e & !f & (g \| h))` | 7 |
| 5 | `c \| (e & (f \| g))` | 6 |
| 6 | `b \| (!e & !f)` | 5 |
| 7 | `!c \| e` | 4 |
| 8 | `b \| !d` | 3 |
| 9 | `!c` | 2 |
| 10 | `b` | 1 |
| 11 | `a` | 0 |

The [phase proof](../../../Rule30/CouplerWindow.lean) combines the five-bit
[quiet-history bound](../../../Rule30/CanalAncestryDepth.lean) with a one-tick
implication for each expression. The [marker proof](../../../Rule30/CouplerWindowMarker.lean)
derives the phase from the western cells and handles every possible
first occurrence.

## Why the fourth-site test needs more preparation

The [two-slot test](../wake/README.md) predicts the report earlier on
the same two example rows. Its first qualifying low comes at tick 30
on `0x1316` and tick 36 on `0xf316`. Both produce `111??0` first at
tick 37, followed by 01 at tick 39.

Shortening the eight-bit header to seven preserves those seven bits
on the seed `0xe496` with a zero tail. The fourth site has a qualifying
low at tick 17, yet the station stays quiet forever. The four-cell
marker stays absent. [WindowContrast](../../../Rule30/CouplerWindowContrast.lean)
proves the counterexample and both positive examples.

```sh
lake build Rule30.CouplerWindowContrast
python3 -m research coupler_window
python3 -m unittest discover -s tests -p 'test_coupler*.py'
```
