# A five-cell receiver with no scheduled opening time

Check **11001 at sites −4 through 0 on every tick**. The same
period-13 western field listens for a launch at any positive
distance and any one of an infinite set of times. Only the local
neighbor tests below are needed to keep it ready. At a launch,
one bit suffices. Every site farther east may be arbitrary.

The [field](../../../Rule30/HiddenTileDrum.lean) has no 11001 at any phase.
Number bits of an integer from the least significant, starting at zero.
To obtain the field value C(t,i), take bit (i + 3 + ⌊t/7⌋) mod 13
of entry t mod 7 of this list.

~~~text
7185 1594 2891 2425 3855 401 4859
~~~

The field moves one site west in seven ticks. The same holds for
a [front](../../../Rule30/HiddenTileDrumFront.lean) determined by just four
sites at its eastern boundary. During four of the seven ticks one of
the four sites is arbitrary. The detector tests only ordinary Rule 30
cells. No row edits, steering or choice of read ticks are used.

## An input edge that can move

Let a(t) name a positive site. Initially require x(i) = C(0,i)
at i < a(0). Write j = a(t), k = a(t+1). During each waiting tick
require k ≤ j + 1 and the following [tests](../../../Rule30/HiddenTileDrumPath.lean).

* If k ≥ j and C(t,j−1) = 0, site j must match C(t,j).
* If k = j+1, the OR of sites j and j+1 must match their OR in C.

An edge moving west makes no test. The path witnesses which part
of the field is still undisturbed. It can be chosen after seeing
the orbit and is never input to the detector. The tests have to
hold on the actual source row up to the time of the launch.

At tick t = 7n + q with j = a(t), any one of these launches
gives the indicated **first report**, with no further requirements.
The congruences are modulo 13.

| q | Position | Site j | First report |
| --- | --- | --- | --- |
| [0](../../../Rule30/HiddenTileDrumAlarm.lean) | j+n = 0 | 1 | t+7j |
| [2](../../../Rule30/HiddenTileDrumLow.lean) | j+n = 0 | 0 | t+7j−2 |
| [3](../../../Rule30/HiddenTileDrumHigh.lean) | j+1+n = 0 | 1 | t+7j+4 |
| [6](../../../Rule30/HiddenTileDrumLow.lean) | j+n = 0 | 0 | t+7j−6 |

If the edge passes forever, the detector stays silent forever.
For a stationary edge with the phase-3 interface, Drum.listens
gives both directions. Its hypothesis requires any first gate failure
to be in that phase and at the stated position.

## A stationary trial every 91 ticks

Use the unmodified field, or change its zero at site 13m + 26
to a one. The two [encoded rows](../../../Rule30/HiddenTileDrumSeed.lean)
differ at that site only. The listening edge is always site 13.
At tick 91k + 87 for 0 ≤ k ≤ m the site is high exactly when
there was a change and k = m. The unchanged field never reports.
On the other row the first report is at 91m + 182. The positive
test works also with arbitrary data to the east of the changed site.

[Drum.masked](../../../Rule30/HiddenTileDrumListen.lean) gives a decoy.
At two ticks before the first positive trial, site 13 is already
unexpectedly high. Its neighbor 12 is high too, so the next
update of 12 ignores site 13. At the actual trial the neighbor
is low. Its next value is the complement of site 13.
Drum.change verifies both local dependencies under a single-site
replacement. On the silent field a separate diagnostic setting
site 13 high at **any** trial gives a first report exactly 95 ticks
later. Clearing the same site on an incoming front need not
remove the eventual report, as the front can have other active sites.

~~~sh
python3 -m research hidden_tile_drum 4
python3 -m research hidden_tile_drum 4 --suffix 110011
python3 -m unittest discover -s tests -p test_hidden_tile_drum.py
~~~

The [replay](hidden_tile_drum.py) checks all detector ticks through
the first positive report, the cold western sites through the trial,
the intervening misses and the diagnostic edits. The infinite silence
claim comes from the proof.

## A restriction on direct Queue use

Suppose the edge reaches a right-moving ray r+t at tick t, and
that ray has period p > 0 from tick zero. At every earlier tick s
the edge was at least r+s. When C(s,r+s−1) is zero, the ray at
r+s had to equal the cold value. If 91 does not divide p, there
must be two such ticks separated by p with opposite requirements
within the first p+91 ticks. The
[finite phase check and proof](../../../Rule30/HiddenTileDrumRay.lean)
cover every starting offset and every possible earlier edge path.
Consequently a passing prelude ending on this ray has t < p+91.
For a period divisible by 91 the same bound applies to an actual
mismatch beside a low western neighbor.

In particular a period-512 ray cannot supply a direct launch at
tick 786 under this interface. The bound concerns the endpoint
ray. It does not address a later relay via another ray. The
one-site example above sets the potential launch distance at
installation. A source that satisfies the gate assumptions
through unbounded cyclic tag computation is still needed.
