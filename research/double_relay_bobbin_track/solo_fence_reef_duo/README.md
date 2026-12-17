# Independent appendants of two lengths on one Rule 30 row

For any positive `n`, [Duo.routed and Duo.complete](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoHear.lean)
give one orbit with `n` independently chosen appendants from `0, 11, 10`.
First the row presents the source heads and the writes, in order. Then
one fixed column per packet delivers every generated symbol, in the
order those symbols occur at the head of the cyclic tag queue. Delivery
uses the same finite test from tick zero on every column.

The construction covers the first generated tape of a specific source.
It uses `n` one-shot receivers and a finite patch of width quadratic in
`n` between identical periodic tails. It leaves open returning all the
packets through a shared receiver, feeding them back to make further
generated tapes, and an autonomous halt detector.

## Which queue

The cyclic table is `(0, 11, 10)`. Each pair of free bits `q,b` gives
three input heads `(!q, q AND b, q AND !b)`. Exactly one head is high.

| q | b | Input heads | New tape segment |
|---|---|---|---|
| 0 | either | 100 | 0 |
| 1 | 0 | 001 | 10 |
| 1 | 1 | 010 | 11 |

Let `s(i)` count high length bits strictly before packet `i`, indexed
from zero. At source command `3i` there are `3(n−i)+i+s(i)` symbols
pending. Packet `i` reaches the head at command `3n+i+s(i)`. The
generated tape at command `3n` has length `n+s(n)`. The
[source calculation](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoSource.lean)
and [FIFO proof](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoFifo.lean)
apply to ordinary single-head cyclic tag steps, including the later
appends behind this first generated tape.

## Cells and dates

The background is the low-bit-first period-15 word `0x1e5a`. Insert
15 bits at `D = 30n + 180ni` for each packet, little-endian

```
0x4fa4 XOR (q << 9) XOR (b << 13).
```

Either bit can be changed at one site. In isolation, a
[two-bit register](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuo.lean)
emerges six ticks later and shifts three sites west every six ticks.
The phase complements `q` and preserves `b`. Its transition holds for
every eastern continuation. On the shared row the
[pitch and cone bounds](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoRoute.lean)
protect each register through its complete report.

Put `T = 6+60i`, `A = D−3−30i`. The contacts are individual bits.

| Tick | Site | Value |
|---|---|---|
| T+1 | A+10 | !q |
| T+6 | A+11 | q AND b |
| T+13 | A+6 | q AND !b |
| T+24 | A−3 | q |
| T+36 | A−5 | q AND b |

The last two are the length-leading write. A low first digit finishes
the word. A high first digit includes the next digit.

For each packet monitor `A−30n+1` from the start. Wait for the first
consecutive lows. Twenty ticks after the second low, report the bit.
If high, report one final bit two ticks later. The first pair ends
at `U = 6+60(n+i)`. The [exact test](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoHear.lean)
excludes earlier openings and extra reports. The observer needs
neither that date nor the queue rank. The time between the last
digit of one word and the next first digit is 60 or 58 ticks,
depending on the issued length.

## Causal checks

No edits occur in the main construction. Three separate one-cell
interventions on a long packet demonstrate what the physical ports do.

* Change [the second sender head](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoSender.lean).
  Its complementary third head changes seven ticks later. The later
  second write and the receiver follow the new sender bit.
* Lower the length bit at `T+24`. This
  [forces the second write low](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoRewrite.lean)
  twelve ticks later, even for an original `11`. The receiver then
  delivers one digit, `0`.
* Change the second write at `T+36`. This exchanges `10` and `11`
  at delivery.

[Isolation](../../../Rule30/DoubleRelayBobbinTrackSoloFenceReefDuoIsolation.lean)
keeps every other column unchanged through its last possible sample.
The latter two interventions test the transfer after the original
input heads have already been read.

## Replay

```sh
python3 -m research double_relay_bobbin_track_solo_fence_reef_duo 0 11 10 0
python3 -m research double_relay_bobbin_track_solo_fence_reef_duo 0 11 10 0 --edit 1 head
python3 -m research double_relay_bobbin_track_solo_fence_reef_duo 0 11 10 0 --edit 1 length
python3 -m research double_relay_bobbin_track_solo_fence_reef_duo 0 11 10 0 --edit 1 payload
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_solo_fence_reef_duo.py'
```

The unedited example presents `100 010 001 100`, writes `0 11 10 0`
and reports those digits at ticks 266, 326, 328, 386, 388 and 446.
The head edit at tick 72, site 818 changes the second triple to
`001` and the second report to `10`. The independent length edit at
tick 90, site 804 removes the report at tick 328.
