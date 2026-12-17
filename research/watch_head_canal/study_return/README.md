# One return from a moving queue

[Follow a packet through three relays](https://rule30.computer/#circuits?demo=growth&mode=qreturn&t=1168) ·
[Watch the tenth hop](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=10&t=2458) ·
[Compare input zero](https://rule30.computer/#circuits?demo=growth&mode=qreturn&word=3%2F0&t=1556)

Only the halt decision needs to come back. A sender can be arbitrarily
far to the right when it fires. The queue can continue moving east
after launch. The [stationary receiver](../../compass_bell_seven_sound/port/README.md)
checks site 0 on every tick, with no address or timer supplied.

## A sufficient condition on one row

Start with the usual armed receiver at 0. This means the Canal clock
through 0 at initialization and no early 01 at sites 0 and 1 in the
first fourteen ticks. Suppose that at **any tick t** a sender at
site 41n has produced the following interval.

| Sites | Required cells |
| --- | --- |
| −5 through 0 | Six clock cells, including site 0 |
| 1 through 41n | Canal medium at phase 11 measured from station 41n |
| 41n+1 through 41n+16 | 1101101101010000, the packet in increasing site order |
| Farther east | Unrestricted |

The first two rows together must agree with the same phase-11 medium
measured from the sender. The six receiver cells distinguish its
thirteen possible local phases. They are a proof condition on the
row, with no test performed by the program.

Then **site 0 has missed a high by t + 129n + 1**. If the pair at
sites 0 and 1 has not fired before t, this bound is exact. The
first 01 arrives at t + 129n. One tick later, 0011 turns into 0010
at sites −3 through 0. A fixed observer can simply watch for 000
on site 0.

Only that one row needs to contain the required interval. There
is no hypothesis that the road has been pristine for all earlier
ticks, or that intermediate stations have never reported. Other
kinds of packets can also break the clock, so ruling out this one
signature cannot by itself prove silence.

## A packet covering ten stations

Shift the [Chime write](../chime/README.md) 410 sites to
the right. The receiver now starts ten phases ahead. The following
times are measured from initialization, before the first phase-zero
tick at the receiver.

| Tick | Packet station | Clock phase at 0 | Predicted first loss |
| ---: | ---: | ---: | ---: |
| 1168 | 410 | 8 | 2459 |
| 1297 | 369 | 7 | 2459 |
| 1813 | 205 | 3 | 2459 |
| 2329 | 41 | 12 | 2459 |
| 2458 | 0 | 11 | 2459 |

A westward hop advances time by 129 ticks, or minus one modulo 13.
The medium one station west is one phase ahead. The two effects
cancel. At equal launch phases the compatible station numbers
must agree modulo 13, which corresponds to 533 sites. All
qualifying in-flight copies on one run before the first hit must
predict the same arrival.

A finite defect returning against the same background can only
travel right at one cell per tick by [left permutivity](../../../Rule30/Front.lean).
A [Canal packet](../overview/README.md) regenerates its leading
pattern while leaving a changing wake. It travels west at the
[sharp speed](../frontier/README.md) for this detector.

We still need the growing queue to create the packet alongside a
usable strip at an unknown halt time, with all nonhalting runs quiet.

[Return](../../../Rule30/WatchHeadCanalReturn.lean) verifies phase recovery
and the first pair. [Signal](../../../Rule30/WatchHeadCanalReturnSignal.lean)
gives the first missing high, the upper bound and the unique date.

```sh
lake build Rule30.WatchHeadCanalReturnSignal
make orbit_fast
python -m research watch_head_canal_return 10
python -m research watch_head_canal_return 13 --suffix 0x1a1
```

The replay checks every tick of the stationary detector. The
optional suffix test starts a separate copy at packet launch with
altered higher cells. The original trajectory is unedited.
