# One chronological observer for Siren

A single traversal of the unmodified [Siren](../siren/README.md) orbit
recognizes the first flag write and later reads the generated pair.
It needs one ray mark and one signed counter. There are no past rows,
independently timed views, supplied launch times, or input tape in the
controller. The table comes from the physical Queue header. Both tests
work for every compiled program and word.

**The controller is external.** The signed counter and distance to
the marked ray are unbounded. A blank test and a horizontal scan can
inspect unboundedly many cells of the current row. The controller
can restart that scan at the top after completing a write. These
operations still need an implementation for a fixed local detector.
The results do not prove weak universality.

## Follow just one view

Use [ForwardTandem's strict records](../../forward/duet/README.md). Read the
header once, then start at strobe 1. The fixed strobe spacing is
$P=16\cdot 2^{\max(1,d)}$ for a header of width $d$. Ray $r$ at tick
$t$ is site $t+r$. Find the first one moving left from ray $-3$.

At each new strobe look from the marked ray through ray $-3$. At the
first all-zero result, move the mark farther left to the next one.
A gap of 1 modulo seven means a one. A gap of 2 asks for one more
strict record. Its residue is 1 for zero and 4 for empty. These are
the main reads. Stop on empty. Otherwise advance the slot cyclically
after carrying out the selected write.

A zero head always gives an empty write. On a one head the decoded
slot supplies a fixed value $B$, the Queue body of the appendant.
For $B=0$ the current view is already in position for the next main
read. For $B>0$ write $m=\lfloor B/16\rfloor$ and $r=B\bmod16$.
These bounded quantities can be tabulated for the fixed program.

| Leg | Signed displacement per strobe | Turn at the first indicated event |
| --- | ---: | --- |
| 1 | +8 | Repeat the strict-record reads until the first empty result. Keep its last ray mark. |
| 2 | −8 | Take $m$ positive returns of the blank interval strictly above that mark through ray $-3$. |
| 3 | $8-r$ | Take one more such return. |
| 4 | +8 | Stop at the first zero of the counter after the last turn. |

The counter starts at zero. Crossings in earlier legs are ignored.
After leg 4 find the first one from ray $-3$ again on this row.
Each displacement has magnitude at most eight and could be spread
over a single strobe. The proof treats this as an external position.

## Two reports

* **Write.** Sample the actual cell at the mark at the end of leg 2.
  A low means that this write generates the flag. The first such low
  occurs during command $4i$ if the original first marked pop was
  $i$. No later leg or later row is needed to recognize this sample.
  Its value is also predictable from the slot's count parity.
* **Read.** Retain just the previous positive or negative main
  symbol. Report on two successive positive symbols. Only the two
  strict-record results enter this test. It uses neither the slot
  number nor the appendant count for the verdict. The second positive
  is known at the first strict return with gap residue 1, before
  selecting the next write. Blank runs still have to be compared
  throughout both reads. Inner reads of leg 1 never count.

For the read test, two consecutive main ones really were adjacent
on a single live tape. Every nonempty compiled tape ends in zero.
This rules out a singleton one whose own appendant supplies the
second one. A genuine pair implies an earlier source mark. After
any mark, doubling trains of flags force both kinds of reports
arbitrarily late. No terminal time bound is assumed.

## Why the return works

For the proof only, let $s$ be the moving-stream index just after
a main read. If the old end address is $k$, put $K=2^k$ and
$H=8K$. The surviving word puts $0<s<H$. Reading through the
empty suffix reaches stream index $H$, with a one at tap $k+3$.
Thus blank returns strictly above that mark occur every $H$ strobes.
The tap itself alternates on successive returns. At index $(m+1)H$
it is low exactly for odd $m$. The flag 0110 has $B=2484$ and
$m=155$. Every ordinary encoded word has even $m$.

The first three legs take $H-s$, $mH$, and $H$ strobes. The signed
position is now

$$8(H-s)-8mH+(8-r)H.$$

Returning at speed eight lands at index $s+KB$, exactly the next
opening on the same orbit. Nonempty Siren outputs have $B\ge32$,
so this return occurs after all three prescribed turns. Only initial
and final zero are needed. The controller never calculates $H$,
$k$, or $s$.

## Checks

Import [CompassSwingTwin](../../../Rule30/CompassSwingTwin.lean). In the
namespace `Rule30.Rotor.Front.Pair.Compass.Swing` the main results
are [`reflected`](../../../Rule30/CompassSwingMotion.lean),
[`ride`](../../../Rule30/CompassSwingRide.lean),
[`Tracks.advance`](../../../Rule30/CompassSwingCommand.lean),
[`Hit.physical`](../../../Rule30/CompassSwingOrder.lean),
[`first`, `recurring`, `exact`](../../../Rule30/CompassSwingAlarm.lean) and
[`Twin.physical`, `pairs`, `paired`](../../../Rule30/CompassSwingTwin.lean).
`Alarm` and `PairAlarm` accept the fixed program dimensions and the
installed row. Strobe indices in the relations label the observations.

```sh
lake build Rule30.CompassSwingTwin
make orbit_fast
python3 -m unittest discover -s tests -p test_compass_swing.py
python3 -m research compass_swing --physical
python3 -m research compass_swing --long
```

The default run jumps by the proved contact arithmetic and compares
against direct compiled tag execution. The physical checks separate
the compact $P=32$ lower register from the expensive Siren header.
They supply the compact write table externally. A separate replay
loads a one-empty-rule program from the actual header.

With compact input 1 and four empty rules after the selected write,
each of the first 65,529 strobes was also checked on a native Rule 30
light cone. The moving tap is ray $-29$.

| Appendant | Low-bit sample strobe | Bit | First zero on leg 4 | Pair seen at |
| --- | ---: | ---: | ---: | ---: |
| 0000 | 9,401 | 1 | 18,729 | Never |
| 1000 | 9,401 | 1 | 18,745 | 18,809 |
| 0110 | 9,977 | 0 | 19,881 | 24,569 |

The 1000 pair illustrates why the singleton exclusion matters.
The input 1 of this small transfer test lies outside the Siren
encoding. The longer replay starts with 1000, the proper encoding of
one. With the marked table supplied to the compact register it reads
a zero at ray $-51$ at strobe 5,109,465. The first five commands
cover 327,080,736 ordinary ticks after installation, through the
first symbol of the generated flag. This is a direct moving-strip
replay. The full compiled table has a much larger strobe period.
