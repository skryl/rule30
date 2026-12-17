# Three misses are possible. A fourth is impossible at this spacing.

The [Retry](../solo_retry/README.md) launch check looks for
B followed by 001. At an empty check it sees B followed by 000.
Take consecutive checks **22 ticks and two sites east apart**.
Three empty checks can precede a real launch on the fourth try.
There is no fifth consecutive opportunity after four misses.

[Lean proves the limit](../../../Rule30/WatchHeadCanalSoloLimitFourBound.lean)
for every Rule 30 row, starting at any site and time. It needs no
western plate or other assumption outside the 35 observed cells.
The result concerns this precise empty word and cadence. It leaves
room for a different spacing, different intermediate words or
nonconsecutive checks.

## Why the limit is three

The 32-cell marker B is `0xea9c7f2a`, least significant bit first.
Read the five sites immediately after the 35-cell empty check as
a little-endian integer p. Give it a score.

| p | Score |
|---|---:|
| 14, 22 or 30 | 2 |
| 16 | 1 |
| Anything else | 0 |

If another empty check occurs 22 ticks later, the score **strictly
decreases**. Three consecutive misses therefore have scores 2, 1, 0.
No fourth score remains.

[Drop](../../../Rule30/WatchHeadCanalSoloLimitFourDrop.lean) uses a
[finite table](../../../Rule30/WatchHeadCanalSoloLimitFourTable.lean)
checked in the Lean kernel. Starting at J, keep the 38 bits at
J+2 through J+39. The first 33 are known from the empty check.
The other five are p. For every possible eastern continuation
compute the 28 sites from J+13 at tick 11. For each resulting word,
let the eastern continuation be free again and compute the 18 sites
from J+24 at tick 22. If the next check is empty, these 18 sites
end with the next score's five input bits. Every allowed transition
passes the strict comparison. Freeing the continuation can introduce
extra possibilities, so the comparison also covers actual histories.

## A patch that reaches the limit

For four independent bits a, b, c, d use the following 69-cell patch
from site J ≥ 137. Put the [Steer plate](../../quick_library/steer/README.md)
to its west. Everything east of the patch is free.

```
0x7b4d547f0ea9c7f2a XOR (a << 34) XOR (b << 35) XOR (b << 37)
                    XOR (c << 48) XOR (d << 68)
```

| First success | Check tick | Marker start | First site-zero disagreement in replay at J = 137 |
|---|---:|---|---:|
| a = 1 | 0 | J | 554 |
| a = 0, b = 1 | 22 | J+2 | 578 |
| a = b = 0, c = 1 | 44 | J+4 | 604 |
| a = b = c = 0, d = 0 | 66 | J+6 | 633 |
| a = b = c = 0, d = 1 | Quiet lock at 66 | J+6 | Never |

[Control](../../../Rule30/WatchHeadCanalSoloLimitFourControl.lean) proves the
all-time stationary decision for all assignments and continuations.
On the last attempt, site J+43 reads d at tick 55. Forcing only this
generated cell low sends the packet. Forcing it high suppresses the
clock break. The intervention theorem starts monitoring from the
edited row.

## Why the second input uses two cells

Compare any row giving three empty checks with any row giving an
empty check then a high check 22 ticks later. Even with arbitrary
surrounding data the rows differ in **at least two** of the eleven
sites J+35 through J+45. Changing b flips just J+35 and J+37.
[Result](../../../Rule30/WatchHeadCanalSoloLimitFourResult.lean) proves both
the lower bound and the matching two-cell example.

The two unusual cases in the proof are initial p = 14 and 30.
If one changed site could suffice, it would have to be J+35.
The next six sites after p would remain unchanged. The
[additional table](../../../Rule30/WatchHeadCanalSoloLimitFourAdvice.lean)
and [middle-word check](../../../Rule30/WatchHeadCanalSoloLimitFourDistance.lean)
show that for every assignment to those six sites, at least one of the
two required trajectories is impossible.

These are four programmed controls. A physical source supplying
arbitrarily many authenticated queue visits remains open.

## Reproduction

```sh
make orbit_fast
python -m research watch_head_canal_solo_limit_four
python -m research watch_head_canal_solo_limit_four --table
python -m unittest discover -s tests -p test_watch_head_canal_solo_limit_four.py
lake build Rule30.WatchHeadCanalSoloLimitFourResult
```

The tests regenerate the Lean table, compare scalar and accelerated
histories and check a flip at tick 55 for all 19 starting alignments.
