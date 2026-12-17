# How much return time does a genuine Queue tap need?

[East](../east/README.md) bounds the position of a live head
on a periodic western tail. This extension turns a range of
return-time guarantees into **finite source searches**. The
conclusion concerns the Fast Queue representation, a fixed bounded
receiver and a signal that can depend on the marked tap or sites
east of it at the actual launch.

Suppose a positive instance always has some genuine marked launch,
at elapsed time t, whose tap could influence the receiver within

~~~text
D(input) + floor(a t / b)
~~~

additional Rule 30 ticks. Here D is a computable allowance and a/b
is a nonnegative rational. No condition is needed on a negative
instance. Even the clocks used to witness positive instances need
not be computable.

The table shows when that guarantee implies an algorithm deciding
the source problem. The length is that of the **live tape at the
witnessing marked launch**, including the one at its head.

| Minimum length | Smallest launch multiplier B | Sufficient return fraction |
| ---: | ---: | --- |
| 1 | 7 | a/b < 3/7 |
| 2 | 39 | a/b < 35/39 |
| 3 | 295 | a/b < 291/295 |
| 4 | 2343 | a/b < 2339/2343 |

On the specific phase-zero Canal wall, [using both time directions](../reverse/README.md) strengthens the first two fractions to 14713/21853 and 267429/284089.

The length-one bound applies to all marked launches.
For every fixed fraction strictly below one there is a sufficient
minimum length. The length assumptions for the other rows matter.
A singleton construction such as [Drain](../../general/drain/README.md) is subject only
to the first row of this table.

**The equality cases stay open.** The minimum multiplier is attained
on a single one followed by zeros. At the endpoint the strict
arithmetic test fails on that word. This says nothing about whether
a physical signal can attain the endpoint.

## Proof

Write s for the start of the finite patch, L for its western
period, r for the rightmost receiver site and R = max(0, r+L+D−s).
For command k let M = 8^k. The launch identity for clock period P,
starting age E and live tape v is

~~~text
B = body(v) + 1
t + PE = PMB.
~~~

By the periodic-tail bound and the light cone, if the tap is in
range then

~~~text
t ≤ R + floor(a t / b) + 4PM
(b−a)t ≤ bR + 4bPM.
~~~

For a strict fraction in the table, (b−a)B ≥ 4b+1. Substitute the
launch identity and cancel the common 4bPM. Since P ≥ 1,

~~~text
PM ≤ bR + (b−a)PE
8^k ≤ bR + (b−a)E.
~~~

The last quantity uses only the input and its installation, so
run the source through command floor(log₂(bR + (b−a)E) / 3).
If any tested command is marked then the source reaches a mark.
The premise above gives the converse. We need no first-launch oracle,
no moving detector and no time simulation of the Rule 30 orbit.
The encoding start, rate and allowance must be effectively given.

The minimum B for a one followed by at least m letters is
(32·8^m + 17)/7. The empty suffix gives 7 and each additional
zero replaces B with 8B−17. Changing a zero to one only increases it.
This calculation uses the digits of the actual Queue construction.
Slower returns, computation earlier in the history, alarms at
unbounded positions and different representations remain candidates.

## Verify

~~~sh
lake build Rule30.WatchHeadCanalSpeedLength
python -m unittest discover -s tests -p test_watch_head_canal_speed.py
python -m research watch_head_canal_speed 10000 --rate 2/5
python -m research watch_head_canal_speed 10000 --rate 9/10
~~~

The defaults use [Echo](../dock_echo/README.md) with no
extra zero pairs. The first command limit is 10. A rate of 9/10
requires a live marked tape of at least three letters. Printing a
cutoff does not establish its applicability to a program.

* [Speed.limit](../../../Rule30/WatchHeadCanalSpeedRate.lean) eliminates P.
* [Speed.fits](../../../Rule30/WatchHeadCanalSpeedTape.lean) checks the minimum multiplier condition.
* [Speed.reduction and Speed.byLength](../../../Rule30/WatchHeadCanalSpeedSearch.lean)
  give the conditional decision procedures.
* [Speed.endpoint and Speed.tailRate](../../../Rule30/WatchHeadCanalSpeedLength.lean)
  check the endpoint and the arbitrary subunit rate statement.
