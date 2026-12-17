# Five extra waits from one generated cell

The [Split sender](../meter_thirteen_split/README.md) runs
cyclic tag program (0, 1, 01) on tape a1b0. Two further bits c and d
select the return timing. On tick 48 a single cell one site west of
the sender holds **a AND b AND c AND d**. When it is high, the signal
takes five extra waits before settling into the ordinary 129-tick
crossing. Rule 30 produces all five waits without intervention.

For D = 533(n+1), station j is D−41j. The table shows the first
spatial 01 there, with the following 16 bits packed low bit first.
Use input 1110. All four selector settings have exactly the same
source tape and first local empty report at tick 34.

| j | Selector 00, 01 or 10 | Selector 11 | Word on 11 | Extra 13-tick laps on this crossing |
| ---: | ---: | ---: | --- | ---: |
| 1 | 155 | 298 | 0x5EDB | 11 |
| 2 | 284 | 700 | 0x5EDB | 21 |
| 3 | 413 | 946 | 0x5EDB | 9 |
| 4 | 542 | 1348 | 0x947B | 21 |
| 5 | 671 | 1724 | 0x1ADB | 19 |
| 6 | 800 | 1853 | 0x0ADB | 0 |

Every entry in the second column carries the ordinary
`0x0ADB` packet. From station six on, both routes regenerate this
packet every 41 sites and 129 ticks. The total extra delay is **81
laps, or 1053 ticks**.

The first three late contacts have identical 16-bit signatures.
Their next arrivals take 402, 246 and 402 ticks respectively,
and the third produces a different word. The 16-bit signature alone
does not determine what comes next. The proof checks additional
eastern cells until the ordinary packet is established. It gives
five extra waits and an unbounded return distance. Extending the
number of waits indefinitely remains open.

## What the alarm sees

Watch for 1001 on four consecutive readings of site −3. No reader
of the tape, timing bit or distances is needed to detect the event.

| Input | Selector | First 1001 ends at site −3 |
| --- | --- | --- |
| 0100 or 1100 | Any | Never |
| 0110 | Any | 1698 + 1677n |
| 1110 | 00, 01 or 10 | 1711 + 1677n |
| 1110 | 11 | 2764 + 1677n |

On a diagnostic copy, set site D−1 low on tick 48. In fifteen
cases this leaves the entire trajectory identical. In the sixteenth
case the tape has already emptied. The one changed cell cancels all
five waits. At n = 0 the first remote 1001 moves from 2764 to 1711.
This compares later signal propagation, without changing the source
decision. The two selector bits are installation data.

## Installation and proof

Use the phase-11 [Canal field](../overview/README.md) through D.
The following word begins at D+1, low bit first.

```text
0xF499564A5C100000 | 0x8036 | ((1-a) << 11) | (b << 7)
                   | (c << 16) | ((1-d) << 18)
```

Use zeros after these 64 bits through D+1623. Everything from D+1624
onward is arbitrary. This padding is a sufficient bound for the exact
light cone. Each crossing adds 41 known western cells and spends at
most one known eastern cell per tick. After six crossings the slow
branch retains 1623 + 246 − 1853 = 16 known bits.

[Code](../../../Rule30/WatchHeadCanalCascadeCode.lean) checks all positive
routes in the Lean kernel. [Route](../../../Rule30/WatchHeadCanalCascadeRoute.lean)
proves first contact on each passage. [Source](../../../Rule30/WatchHeadCanalCascadeSource.lean)
connects the tape and destination, including both infinite cases.
[Contact](../../../Rule30/WatchHeadCanalCascadeContact.lean) and
[Change](../../../Rule30/WatchHeadCanalCascadeChange.lean) verify the four-bit
conjunction and diagnostic bypass. [Result](../../../Rule30/WatchHeadCanalCascadeResult.lean)
collects the ordinary and comparison theorems.

```sh
python -m research watch_head_canal_cascade
python -m research watch_head_canal_cascade --selector 11 --clear
python -m unittest discover -s tests -p test_watch_head_canal_cascade.py
lake build Rule30.WatchHeadCanalCascadeResult
```
