# A common western pulse and a literal generated bit

Two finite inputs to the cyclic table `(0, 1)` start at the same western
coordinate on blank backgrounds. The two western fronts and the eight
sites after each front agree forever. At the opposite end a first high
on **site 33** selects **site 0 on the same tick**. This raw bit is
exactly the earlier emitted moving bit. The observer needs just one flag
recording whether the trigger has already fired.

Both input words have length two. The first generated command, number
2 from zero, reads a low on 11 and a high on 01. Its physical voltage
has the opposite polarity. An edit flips just that voltage at its moving
source and then leaves the row alone.

| Input | First high at 0 | Emission tick | Emission site | Arrival tick | Raw site 0 | After edit |
|---|---:|---:|---:|---:|---:|---:|
| 11 | 1,021,184 | 870,656 | −150,561 | 1,021,217 | 1 | 0 |
| 01 | 1,022,208 | 117,504 | −904,737 | 1,022,241 | 0 | 1 |

An ordinary report occurs exactly once on 11 and never on 01. The same
controlled change reverses both all-time verdicts. It leaves the eastern
trigger intact. The first change at site 0 is exactly at arrival.
Equivalently, use one column, wait for its first high, and read it
33 ticks later. The two-column version works even when recording
starts after the site-0 high and before the site-33 high.

Both small sources eventually empty. This experiment distinguishes
the **generated symbol**. It is a finite receiver demonstration.
The common initial western coordinate is −1,049,351. An arbitrary
extra word u can shift this coordinate farther west by 8,388,608 times
the octal packing of u, with the least significant digit first. Both
silences and both arrivals increase by exactly this amount. The emission
ticks are unchanged. Thus the silent prefix and flight distance are
unbounded with the same two-site test.

## The common edge for arbitrary programs

The [Drift](DOUBLE_RELAY_BOBBIN_TRACK_SOLO_DRIFT.md) family permits an
unknown westward displacement. To align the western edges, choose a
common side word with packing U, and for raw input w use displacement
P times d, where

    d + 2 body(w) = U.

Use enough high padding for nonnegative d. The western edge is always
−g − P(U+2) − 2, where g is the fixed eastern header offset. At the
western edge the left-moving frame has evolved for the original
preparation age, congruent to 1 modulo P. Every extra western site
at most doubles the eventual period, with at most one preceding period
needed to settle. Thus the first 1 + log₂(P) western sites start in
the very same phase on every variation. This common prefix persists
at every later tick on the corresponding westbound rays.

The receiver still uses two samples per command, preceded by the first
high at site 0. The timing register r recovers the low octal digits of
U. With v the already consumed original prefix, use the corrected
displacement

    r + 4·8^n − 2 body(v).

This is nonnegative. The remaining unread body is even, so its doubled
contribution cannot affect the next two bit positions. The first sample
recovers digit n of U, and after including it the second sample recovers
the exact current command. No individual width, word or western address
is supplied. Unlike the small two-site test, this universal listener
uses unbounded external registers and calibrated sample dates.

For every common width bound and desired finite service interval, the
same padding works for all commands in that interval. The live earlier
emission then controls its later stationary sample. An edit there cuts
off every subsequent report. The exact halting equivalence on the
fixed Script interpreter holds forever, while the delivery-after-
emission bound covers the requested finite interval.

## Verification

```sh
lake build Rule30.DoubleRelayBobbinTrackSoloMoorPair
python3 double_relay_bobbin_track_solo_moor.py
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_solo_moor.py
```

The replay evolves the whole prepared patch and then keeps all rays
that can influence the fixed sites through the final sample. The
intervention uses the emission time and coordinate only on the
comparison copy. In `Rule30.DoubleRelay.Bobbin.Track.Solo.Moor`,
see `common`, `distinguish`, `loaded`, `effect`, `Fixed.machine`,
`Fixed.recurrent`, `Fixed.transport` and `Trial.pair`. The raw trial is
checked in `Trial.tap`, `Trial.raw`, `Trial.unbounded`,
`Trial.together`, `Trial.generated` and `Trial.pair`.
