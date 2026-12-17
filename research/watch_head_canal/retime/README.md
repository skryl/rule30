# Retiming a packet by one clock lap

A [Split Line](../meter_thirteen_split_line/README.md)
packet arrives on one of two dates, 13 ticks apart. On the ordinary
Rule 30 orbit, it writes the timing bit and its complement into two
cells at each crossing and regenerates the same 16-cell packet.
A fixed schedule of diagnostic low assignments can transform that
bit by **any unary Boolean function**. Arbitrarily many controlled
crossings can be composed. Only the wire uses no assignments.

The packet must actually have been sent. These experiments do not
supply autonomous gates, a second independent input at each station,
or a way to decide arbitrary cyclic tag halting.

## The timing bit

Use input 0110 for an early packet (bit 0), or 1110 for a late one
(bit 1). As in Split Line, place the sender at D = 533(n+1) and
leave the entire suffix from D+27 upward free. Number the first
downstream station j = 0, then increase j going west.

* The current position is d = D − 41(j+1).
* Its **early** arrival time is T = 142 + 129j.
* Bit 0 arrives at T. Bit 1 arrives at T+13.
* The next station is at d−41. Its two dates are T+129 and T+142.

Each arrival is the first spatial 01 at that station with
`0x0ADB` occupying the next sixteen sites, low bit first. On an
unedited crossing, site d−6 at T+16 is the arriving bit and site
d−17 at T+40 is its complement. These are local readings at fixed
times relative to T, regardless of which input was sent.

## Causal tests

Each control sets the specified cell low just before a step. The
input never enters the control schedule. Measurements at that tick
refer to the state before applying the assignment.

| Operation | Fixed low assignments | Output on 0 | Output on 1 |
| --- | --- | --- | --- |
| Wire | None | 0 | 1 |
| Early | d−6 at T+16 | 0 | 0 |
| Late | d−17 at T+40 | 1 | 1 |
| Invert | d−11 at T+13 and d−13 at T+16 | 1 | 0 |

Both inverter sites are high just before their respective assignments
for either input. The same two low assignments therefore delay an
early packet and advance a late packet. On an early input, forcing
the complement rail low alone adds 13 ticks. On a late input,
forcing the direct rail low alone removes 13 ticks.

For n = 0, the first inverter uses sites 481 and 479 at ticks 155
and 158. Each run reaches site zero after twelve crossings from the
first packet. The table below shows a single inverter followed by
eleven unedited crossings.

| Input | First packet | Next packet | First 01 at zero | First 1001 ends at −3 |
| --- | --- | --- | --- | --- |
| 0110 | 142 | 284 | 1703 | 1711 |
| 1110 | 155 | 271 | 1690 | 1698 |

For any n, compose 12+13n operations, padding with wire. If the final
bit is u then the fixed detector sees its first 01 at
**1690 + 1677n + 13u**. The first vertical 1001 at site −3 ends
eight ticks later. No controls are applied farther west.

The controlled version has an important limitation. On a copy of
the silent 0100 input with n = 0 and right period `110010`, twelve
inverters cause a first 01 at 1833 and a first 1001 at 1841.
The controls alone can disturb silence. The unedited 0100 and 1100
runs remain silent forever by Split Line. Only positive sender runs
enter this original controlled timing theorem. A
[second schedule](../retime_silent/README.md) preserves
the entire silent histories and performs all four maps.

## Checking the construction

```sh
python -m research watch_head_canal_retime
python -m research watch_head_canal_retime --gates invert
python -m research watch_head_canal_retime --gates invert invert early late invert
python -m unittest discover -s tests -p test_watch_head_canal_retime.py
python -m research watch_head_canal_retime --lean | diff - Rule30/WatchHeadCanalRetimeTable.lean
lake build Rule30.WatchHeadCanalRetimeResult
```

The raw orbit runner accepts XOR flips. The replay translates the
fixed low assignments to effective flips on the exact light cone and
checks their pre-edit values in the raw samples. Both packet windows
and the stationary alarm are sampled before checking the truth table.

[Ready](../../../Rule30/WatchHeadCanalRetimeReady.lean) accepts a fresh
packet or one that arrived 13 ticks earlier. [Check](../../../Rule30/WatchHeadCanalRetimeCheck.lean)
and [Flow](../../../Rule30/WatchHeadCanalRetimeFlow.lean) verify both possible
new eastern bits at every step. [Send](../../../Rule30/WatchHeadCanalRetimeSend.lean)
proves regeneration, and [Chain](../../../Rule30/WatchHeadCanalRetimeChain.lean)
proves the composition and first spatial arrivals by induction.
[Source](../../../Rule30/WatchHeadCanalRetimeSource.lean) connects the two
physical branches of Split Line. [Result](../../../Rule30/WatchHeadCanalRetimeResult.lean)
proves the natural readings and the controlled detector times.
