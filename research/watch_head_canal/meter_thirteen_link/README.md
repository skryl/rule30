# Two generated slots drive a distant 13-tick receiver

[Watch the alarm](https://rule30.computer/#circuits?demo=growth&mode=taglink&t=1698) ·
[Delay it one lap](https://rule30.computer/#circuits?demo=growth&mode=taglink&word=111%2FD&t=1711)

On one autonomous Rule 30 orbit, a bounded cyclic tag computation
writes two independent slots and stops exactly when a fixed distant
alarm eventually sees **1001 at site −3**. Each generated slot is
individually necessary. At the destination, changing one bit once
holds off the first alarm by exactly one full 13-tick lap.

The [sender program](../meter_thirteen_cycle/README.md) is
**(0, 1, 01) on ab1**. Only 111 empties, first at command index 11.
The continuing inputs share an eventual three-command loop. The delay
to the distant receiver grows without bound with separation. The
sender still makes its decision on the first lap. A general cyclic tag
sender that can decide after arbitrarily many commands is still needed.

## Installation and observations

For any n ≥ 0 put the sender at b = 533(n+1). Use the phase-11
[Canal field](../overview/README.md) through site b. Place
`0x5bc56 | (a << 5) | (second << 9)` at b+1 through b+19, low bit
first. Here `second` is the second variable input symbol. All higher
sites are free. The changed padding permits long-distance travel.

At the sender, the first two commands conditionally generate a 0
and a 1. At tick 2 site b+6 is high for the first write and b+10
is low for the second. Both are needed for b+6 to go low at tick 8.
On 111 the local alarm at b−3 coincides with the first empty tape
at tick 21. The initial slot display changes only at commands 5–7.
[Read](../../../Rule30/WatchHeadCanalMeterThirteenLinkRead.lean) checks every
sender command through emptiness or indefinitely on a continuing run.

On the positive run a 16-bit `0x0adb` packet appears at b−41 at
tick 142. Every further step west by 41 sites takes 129 ticks and
regenerates the packet, regardless of the eastern continuation.

| Event on the unedited 111 orbit | Tick | n = 0 |
| --- | ---: | ---: |
| First high at +2 among samples taken every 13 ticks starting at tick 8 | 8 + 1677(n+1) | 1685 |
| First 01 at sites 0 and 1 | 13 + 1677(n+1) | 1690 |
| First 1001 at site −3 | 21 + 1677(n+1) | 1698 |

The three continuing inputs never produce any of these events.
The final alarm is a rolling four-bit window on one stationary cell.
The phase-specific sample at site +2 is a separate observation of
how the signal gets there.

## What the receiver does

At each tick d = 8 + 13j, display the empty tape if −3 is high.
Otherwise display 01 if +2 is high and 1 if +2 is low. At d+5,
display 1 if +1 is high and 01 otherwise. At d+12, display the bit
at −2. These readings give **1 → 01 → 1** every continuing lap.
On the terminal lap they give **01 → 1 → 0 → ε**, ending at d+13.
The [original two-command receiver](../meter_thirteen/README.md)
also releases on this orbit.

At the first high sample of +2 the nine cells +1 through +9 read
`0x13e`, low bit first. Changing only +2 to low produces `0x13c`.
Now the receiver completes another continuing lap. Site +2 is high
at the next sample, the first 01 occurs 18 ticks after the edit,
and the first 1001 occurs 26 ticks after it. This is a single
external intervention. No second edit reactivates the receiver.

Separate single-cell veto tests on the ordinary 111 orbit use
b+7 or b+9 at tick 1, b+6 or b+10 at tick 2, or b+6 at tick 8.
Each one makes the distant receiver continue forever. These tests
show the causal dependence on actual generated values. They do not
assert that an arbitrary combination of edits has the same effect.

## Check the result

```sh
python -m research watch_head_canal_meter_thirteen_link
python -m research watch_head_canal_meter_thirteen_link --n 4 --delay
python -m research watch_head_canal_meter_thirteen_link --veto 2
python -m research watch_head_canal_meter_thirteen_link --lean | diff - Rule30/WatchHeadCanalMeterThirteenLinkTable.lean
python -m unittest discover -s tests -p test_watch_head_canal_meter_thirteen_link.py
lake build Rule30.WatchHeadCanalMeterThirteenLinkResult
```

[Send](../../../Rule30/WatchHeadCanalMeterThirteenLinkSend.lean) checks the
initial delivery. [Route](../../../Rule30/WatchHeadCanalMeterThirteenLinkRoute.lean)
proves that no earlier sample at +2 can be high.
[Switch](../../../Rule30/WatchHeadCanalMeterThirteenLinkSwitch.lean) checks
both local response times. [Result](../../../Rule30/WatchHeadCanalMeterThirteenLinkResult.lean)
combines the tape correspondence, all-distance detection, five
veto tests and the one-lap delay.
