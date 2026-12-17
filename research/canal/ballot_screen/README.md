# How much of a generated signal must remain protected?

For the [Ballot gate](../ballot_gate/README.md) on input **111**, only
the initial half-line through **d+85** is needed. Every cell farther
east can be arbitrary. The same first empty tape and first stationary
**1001 at −3** occur at **229 + 1677n**, with d = 533n. The initial
half-line is the natural phase-11 medium with only d+54 set high.

This is sharp. Keeping the first 84 eastern cells allows an ordinary
continuation that blocks d and all western stations permanently.

## The protected strip shrinks

The proof also allows fresh arbitrary changes outside the boundary
on every transition. At each tick in this table, only cells through
the listed site need to follow Rule 30 when computing the next row.

| Ticks | Last protected site | Entry word | Next event |
|---|---|---|---|
| 0–62 | d+85 | `0x17825883f2e863e6e22f16` | Tape 8 at 63, site d+50 high |
| 63–85 | d+67 | `0x5e1ee713f683f2b4d` | Tape 9 at 86, site d+44 high |
| 86–119 | d+56 | `0x8ac8de7ede719c` | Common 44-site word at 120 |
| 120–220 | d+44 | `0x1fb415bdee6` | First 01 at d and packet `0x0adb` at 221 |
| 221+129k through 349+129k | d−41k+16 | `0x0adb` | Same packet 41 sites west |

Entry words begin at the site immediately east of the indicated
station and use low-site-first order. Leading zero bits count toward
the listed width. For the first four rows the station is d. In the
last row it is d−41k. Use the last row with k = 0, 1, 2 and so on.

Each entry can also be used independently with a fresh Canal western
field in the appropriate phase. The phases are 11, 9, 6, 1 and 11
respectively. The second decision needs just **12 cells of guard**
east of d+44 on this positive history. The 44-site entry at 120 is
shared by all eight positive assignments of the two inputs and the
two diagnostic flips under the original Ballot gate assumptions.
The earlier reduced guards in the table are for the ordinary 111 run.

## Shortening the strip

The first three widths are individually necessary for these entry
words. With one fewer cell, a zero-tailed eastern continuation can
lock the station forever before it reports. The following words give
witnesses. Start the western medium at the phase of the corresponding
row. Count ticks from that entry.

| Agreed sites | Eastern witness | Lock by tick |
|---|---|---|
| 84 | `0x7825883f2e863e6e22f16` | 334 |
| 66 | `0x1e1ee713f683f2b4d` | 219 |
| 55 | `0xac8de7ede719c` | 230 |
| 42 | `0x25fb415bdee6` | 188 |

The last 44-site entry separates local contact from transmission.
Its first **43** sites force the same first 01 at d after 101 ticks.
But the eastern word `0x3d9fb415bdee6` followed by zeros agrees on
those 43 sites, yields `0xf6fb` on contact, and keeps d−41 and all
farther western stations silent forever. The 44th site is necessary
to force the canonical delivery. With 42 sites the final witness in
the table can prevent even the local report.

## Method and checks

[Screen](../../../Rule30/CanalBallotScreen.lean) recomputes a set of possible
eastern words at each tick, allowing either next unknown bit. To
bound the computation, it retains a common low prefix and a list of
six-bit endings. When necessary it drops one more high bit. The
kernel verifies that both successors of every retained word are
included in the next set. [ScreenFacts](../../../Rule30/CanalBallotScreenFacts.lean)
contains the short input certificates for all four steps, the
43-site contact and a full 129-tick crossing.

[ScreenPath](../../../Rule30/CanalBallotScreenPath.lean) proves delivery along
the shrinking strip. [ScreenSharp](../../../Rule30/CanalBallotScreenSharp.lean)
checks the shorter counterexamples. [ScreenRead](../../../Rule30/CanalBallotScreenRead.lean)
and [ScreenTag](../../../Rule30/CanalBallotScreenTag.lean) connect the guard
to the cyclic tag tapes and alarm. The [replay](canal_ballot_screen.py)
independently enumerates the projections and supplies pseudorandom
fresh bits just beyond the protected part of an actual light cone.

```sh
python3 -m research canal_ballot_screen --distance 3 --seed 17
python3 -m unittest discover -s tests -p test_canal_ballot_screen.py -v
lake build Rule30.CanalBallotScreenTag Rule30.CanalBallotScreenSharp
```

The result concerns a specific positive interface. The bare negative
history can still be interrupted by a signal from farther east. A
general sender would have to form the protected positive prefix at a
data-dependent time while preserving silence on all nonhalting runs.
