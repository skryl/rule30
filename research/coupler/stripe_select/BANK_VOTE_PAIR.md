# An exact alarm with one probe at a time

Compare two scans. If they differ, keep the clock class of the
deeper one. If they agree, stop. A new pair of scans can always
start **after both replies have returned**. The observer needs
no queue of outstanding queries.

On every [allowed western input](BANK_VOTE_OFFSET.md) this procedure
signals exactly once if marker depths are bounded. On every unbounded
run it continues forever without a signal. There is no supplied limit
on depth, running time or the number of comparisons.

The observer is external and passive. Its heads can move up to two
cells per tick. Their number is fixed but their separation is
unbounded. No bit is written to Rule 30. The result detects the same
property as the [record alarm](BANK_VOTE_STOP.md) with different
timing. To use it for universal computation, we would still need a
simulation that bounds these depths exactly on halting inputs.

[Lean theorem](../../../Rule30/CouplerStripeRisePairResult.lean) ·
[Replay](coupler_stripe_rise_pair.py) ·
[Tests](../../../tests/python/coupler/test_coupler_stripe_rise_pair.py)

## Two trips to one position

Start from the seed `0xde2d3d3b` with any finite changes west of
depth 14. The moving origin is physical site t at tick t. Start
the first comparison at tick T = 131,072. Initially a beat lasts T
ticks. Each completed comparison that continues doubles the beat.

The first probe travels west one physical cell per tick while
both cells at its position and one step east are high. At the
first miss, after k steps, it leaves a mark at depth 2k. This
mark moves with the origin. It stores one bit a, the complement
of the eastern cell. The actual marker depth is 2k − a. A return
signal moving east two cells per tick reaches the origin 3k ticks
after launch.

Wait for the first odd beat strictly after the reply. Launch a
second probe on that beat. It travels to the saved mark even if
it encounters an earlier miss. On reaching the mark it uses
[one carried bit and the two current cells](../../../Rule30/CouplerStripeRisePairVerdict.lean).

| Earlier miss on trip two | Stored a | At mark | Decision |
| --- | --- | --- | --- |
| Yes | Either | Any | First deeper |
| No | Either | 11 | Second deeper |
| No | 0 | 01 | Tie |
| No | 0 | 00 or 10 | First deeper |
| No | 1 | 01 | Second deeper |
| No | 1 | 00 or 10 | Tie |

The second probe clears the mark and returns the verdict to the
origin, again 3k ticks after its own launch. A tie gives the only
alarm. Otherwise count beats from the second launch and wait for
the following parity strictly after its reply.

* First deeper means wait for an odd beat.
* Second deeper means wait for an even beat.

Double the beat, which takes two old beats. Start the next
comparison immediately. This two-beat delay preserves parity.

## Why the comparison works

Count clocks in units of T and number rounds from zero. In round m,
a beat is 2ᵐ clocks. Let Dₘ be the original seed's marker depth
at clock 2ᵐ. The Dₘ strictly increase. On any allowed row, when
the distance between two launches is an odd number of these beats,
the [comparison law](../../../Rule30/CouplerStripeRiseStopGap.lean)
gives exactly two possibilities.

* The depths differ. The shallower one equals Dₘ.
* The depths agree. Both are strictly shallower than Dₘ.

At the start of round m the first depth exceeds every Dⱼ with
j < m. Initially this is vacuous. When the two depths differ, the
restart is an odd number of old beats after the shallower one.
Comparing the restart with that shallower depth Dₘ proves that
the new first depth exceeds Dₘ. This
[restores the invariant](../../../Rule30/CouplerStripeRisePairRound.lean)
even if either reply took many beats.

When the two depths agree, the invariant puts that depth strictly
between seed ranks, or before the first. Such a marker bounds
[all visits, past and future](../../../Rule30/CouplerStripeRiseStopBound.lean).
Conversely, suppose the run has a deepest marker d. Let n be
the first rank with Dₙ > d. A tie earlier would imply a smaller
deepest marker. In round n a difference would require one depth to
be Dₙ, which is impossible. Thus the
[exact alarm round](../../../Rule30/CouplerStripeRisePairExact.lean)
is n. It is also the exponent in the return stride 2ⁿ of d.

## How a fixed number of heads keeps time

The round and clock numbers above label the proof. The timer
needs an origin, a reflector initially at depth W = 65,536, and
a shuttle. Between them the shuttle travels one unit of depth per
tick in either direction, taking 2W ticks per beat. The observer
toggles a parity bit on each return and waits for the requested
parity after the acknowledgement. The comparison mark and the
timer use separate signals.

To double W, send two pulses west from the origin at speeds one
and two in depth coordinates. The faster one reaches W after
h = W/2 ticks. Carry the reflector farther west with repeating
depth increments 1, 1, 0. The slower pulse is then h behind
and gains one unit every three ticks. They meet for the first
time after another 3h ticks at depth 2W. Leave the reflector
there and send a reply that returns in 2W more ticks. The total
time is 4W. The largest physical speed is two cells east per tick.

See the [distances and first meetings](../../../Rule30/CouplerStripeRisePairMotion.lean),
[parity waits](../../../Rule30/CouplerStripeRisePairBeat.lean),
[nonoverlap](../../../Rule30/CouplerStripeRisePairPass.lean)
and [unique return tick](../../../Rule30/CouplerStripeRisePairEvent.lean).
The formal model specifies trips and events, with the geometry
proved separately. It does not implement an additional cellular
automaton for the observer.

## Replays

An independent AVX-512 replay sampled the raw pairs through 48
clocks on seven inputs. A second calculation used the full launch
windows and modular arithmetic. Both gave the same trace.

| Initial high depths | Final pair of clock numbers | Marker | Reply tick |
| --- | --- | --- | --- |
| 15 | 5, 7 | 16 | 917,528 |
| 17 | 6, 8 | 17 | 1,048,603 |
| 18 | 34, 42 | 21 | 5,505,057 |
| 18, 19 | 30, 38 | 21 | 4,980,769 |
| 20 | 32, 40 | 20 | 5,242,910 |
| 21 | 32, 40 | 21 | 5,242,913 |

On the original seed the first four comparisons keep the second,
second, first and first clock classes respectively. The proof gives
silence forever. Conversely, changing one bit sufficiently far
west can force an arbitrarily late alarm.

```sh
lake build Rule30.CouplerStripeRisePairResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_rise_pair --count 48
python3 -m unittest tests.python.coupler.test_coupler_stripe_rise_pair
```
