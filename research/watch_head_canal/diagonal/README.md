# How long can two moving Canal columns conceal a tap?

The [Fork alarm](../fork/README.md) reads two absolute sites.
Here we study a different question. Could a pair of columns moving
with a Queue head keep following the Canal background? This would
let a receiver keep pace with the head until a disturbance arrives.

Write F(t,i) for site i+t of a Rule 30 run. The update is
F(t+1,i) = F(t,i) XOR (F(t,i+1) OR F(t,i+2)).
The [Canal wall](../overview/README.md) in these coordinates has
B(i) = WALL[−i mod 533]. It advances by −40 per tick. The condition
`Track x r p A D` means that at every tick t in [A,D],

~~~text
F(t,r−2) = B(p−40t−2)
F(t,r−1) = B(p−40t−1).
~~~

## Right beside a tap

Let r be a tap whose strobe is H. At every time t the moving rows
F(t) and F(t+H) disagree at r and agree everywhere to its east.
For a Fast Queue, tap j has H = P 2ʲ. Then

~~~text
D < A + H + 22.
~~~

This [Lean result](../../../Rule30/WatchHeadCanalDiagonalTime.lean) needs
no bound on the rest of the input and no restriction on P. It follows
from a stronger local exclusion. Two initial rows with their rightmost
difference at r cannot both follow two adjacent background columns
immediately west of r for 22 updates, even at different phases.
This tests 23 rows, including the initial one.

A [witness](../../../Rule30/WatchHeadCanalDiagonalWitness.lean) shows why
21 updates would be insufficient for the two-row result. Put bits
0x1604073 and 0x1604077 on separate zero backgrounds, low bit at
site zero. They differ only at site two. The first two moving
columns follow phases p = 44 and 308 respectively through tick 21.
This is a sharp bound on independent pairs of rows. Whether two
such rows can arise H steps apart in one calibrated clock is a
different question.

## Why only three phase pairs survive the first test

At time t, the two background updates constrain the first two
bits starting at r. The observation at t+H must satisfy its own
constraints with the low bit reversed. In one ordinary step, the
low two bits can follow only ten transitions, since two more eastern
bits suffice to determine their next values.

[Bit masks](../../../Rule30/WatchHeadCanalDiagonalMask.lean) check the
constraints for all 533 first phases in parallel. A cyclic shift
tests any phase difference. Intersecting the transition masks for
21 successive steps leaves three unordered possibilities among
533² ordered pairs.

| First phase | Other phase | Start of contradiction | Additional updates checked |
| ---: | ---: | ---: | ---: |
| 439 | 491 | 7 | 3 |
| 479 | 531 | 8 | 3 |
| 143 | 408 | 13 | 5 |

The first two cases reduce to the same pair (159,211). Testing
the 64 possible six-bit prefixes suffices. The last case reduces
to (156,421) with 1,024 possible ten-bit prefixes. The
[exclusion proof](../../../Rule30/WatchHeadCanalDiagonalExclude.lean) checks
these short evolutions. The Lean kernel checks the masks, their
interpretation and their connection to the actual wall and clock.

## Any two moving columns on most clocks

A second [unconditional theorem](../../../Rule30/WatchHeadCanalDiagonalPeriod.lean)
applies wherever r lies. Take any tap j strictly west of both rays,
so tap(j) < r−2. Both rays then repeat after H = P 2ʲ.
[Eighteen consecutive column pairs](../../../Rule30/WatchHeadCanalDiagonalPhase.lean)
identify a background phase uniquely. Seventeen do not. If there
are 18 overlapping samples separated by H, their phases force
40H ≡ 0 modulo 533. Since 40 is invertible and 533 is odd, this
requires 533 to divide P. Thus for every clock with P indivisible
by 533, including P = 2 and P = 18,

~~~text
D < A + P 2ʲ + 17.
~~~

The taps strictly decrease, so j = max(0, tap(0)−r+3) always
suffices. This bound can grow exponentially with distance.

## A conditional linear estimate

The separate [extension certificate](../rigidity/README.md)
has a Python verifier. Given its coverage premise, Lean proves a
stronger distance estimate by extending the wall up to the pair
immediately west of the tap. For a tap at r+d with d ≥ 0,

~~~text
D < A + 539d + H + 22.
~~~

The premise for d > 0 is explicit in `Diagonal.conditional`.
The two unconditional results above use no such premise. None of
these bounds excludes a quiet pair that differs from the background
or a stationary physical alarm. To check the proof and reproduce the search, run

~~~sh
lake build Rule30.WatchHeadCanalDiagonalPeriod
python3 -m research watch_head_canal_diagonal
~~~
