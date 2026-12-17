# A Queue halt by meeting the write marker

A pair of adjacent cells follows the front of [Queue](../../compass_queue/overview/README.md).
A second pair follows the last bit of the next available digit.
**At the end of a read search the two selected cells coincide if
and only if the front has reached the terminal contact.** This
gives an exact halt criterion for every cyclic tag program and
input on the unmodified encoding.

There is also a version without any sensor coincidence test. It
uses three timed observations of the selected cell on the
same moving ray. Both results and marked-one reachability are
[proved in Lean](../../../Rule30/ForwardRhythm.lean).

The two pairs and four additional walkers keep their positions
throughout the run. Every move is at most one site per ordinary
tick. No pair relaunches from the source. The [zero meters of the
earlier marker](../edge/README.md) are gone. Each walker recognizes
its own return to the origin. Its position can grow without bound.
A shared controller steers the walkers and pairs. This external
apparatus still supplies unbounded memory. A halt signal produced
by Rule 30 alone remains open.

## A read uses one ray

After n commands with remaining tape w, let

~~~
U = 8ⁿ
k = 3(n + |w|)
Q = 2ᵏ
A = launch(3n, w) + U
~~~

The next available digit occupies ranks k, k+1, k+2. The marker
selects ray tap(k+2), inside the finite pattern. P is the fixed
strobe period. Nominal age T corresponds to physical tick
P(T−O), where O is the initial encoded launch. A sensor pair has
an additional delay h of one tick for every westward move since
the header. These quantities appear only in the proof.

At age 128Q + A the front pair walks west on 01 until the first
different pair. Select its left cell on 11, and the right one
otherwise. Follow the same ray east. Save the bit and compare it
again after 8UP ticks. A change reads a one. Otherwise wait 2UP
more ticks and compare with the saved bit again. A change now
reads a zero. If neither reading changes, stop.

| Tape or visit | Selected rank | After 8UP | After 10UP |
| --- | ---: | --- | --- |
| Begins in one | 3n+3 | Changed | Unused |
| Begins in zero | 3n+1 | Same | Changed |
| Empty | 3n+1 | Same | Changed |
| Terminal contact following the extra zero | 3n−1 | Same | Same |

The final row uses the incremented n. A one changes at exactly
the next opening. A zero uses the longer interval to get there.
On empty the extra zero emits nothing. The next visit is at
age 140Q, rank k+2. Every earlier selected rank is smaller.
[The front now meets the marker](../../../Rule30/ForwardRhythmMeeting.lean).
The raw-bit test completes exactly 80QP ticks later. A marked
one is recognized on the first comparison of a real one. Neither
the extra zero nor the last contact can trigger it.

The [XOR proof](../../../Rule30/ForwardRhythmPort.lean) works at arbitrary
contact delays. Adding an odd multiple of 2ʲ strobes toggles
tap(j) and leaves every higher ray unchanged. An even multiple
preserves it. This accounts for each change in the table.

## Keeping time with four walkers

Each pair gets [two walkers](../../../Rule30/ForwardRhythmClock.lean).
Speeds use units of 1/512 site per tick. A finite remainder
and the physical site suffice. Start a timed interval with one
walker away from zero and the other at zero. Walk the first
inward and the second outward until the first reaches zero,
then exchange roles. Freeze both during each contact search.

| Leg | Inward speed | Outward speed | Duration in ticks |
| --- | ---: | ---: | ---: |
| Front, first comparison | 1 | 8 | 8UP |
| Front, second comparison if required | 32 | 32 | 2UP |
| Marker, first interval at each new contact | 128 | 128 | 4QP |
| Marker, following intervals | 64 | 64 | 8QP |
| Marker, final interval before moving | 64 | 512 | 8QP |

At a read the initial displacement is 8UP units. The first leg
leaves 64UP. The optional second leg preserves this displacement.
Either way the next read is ready for an eightfold longer unit.

During the fixed header interval of P ticks, the four initial
speeds are +8, +8, 0 and −8. One +8 walker waits after that.
The other and the zero walker drive a [setup scan](../../../Rule30/ForwardRhythmLoad.lean)
by the future marker, reading from age A instead of 128Q+A.
It reads the entire initial word, the extra zero and the stop.
At the end the marker is at age 92Q with a displacement of 512QP.

Meanwhile the fourth walker moves at −3 on the first comparison
leg of every read and +4 on every other tick after the header.
Relative to +4 the total loss during a scan of m input letters is

~~~
7 · 8P · (1 + 8 + … + 8ᵐ⁺¹) = 512QP − 8P.
~~~

Including the initial −8P displacement gives 512QP. Its first
return after scanning is exactly 128QP ticks after the first
strobe. This starts the front with the waiting +8 walker and
the returned walker. The marker intervals continue independently.

## The measured write controls the next marker

The marker first contacts at age 92Q, or 84Q after writing a
zero. Start counting its returns from there. The sixth return
from 92Q or seventh from 84Q is at age 136Q, followed by one
every 8Q. The physical delay is the same for all these returns.

When a front read produces an output bit b, one of its two walkers
is at zero. Keep the other still. Use the free walker for both
[write trips](../../../Rule30/ForwardRhythmTrip.lean).

1. Save the current marker bit. Move at +2 until the marker return
   at 136Q, then −14−b until 144Q, then +2 to the origin. Forget
   b. The trip takes (64+4b)QP ticks.
2. Read the marker again and XOR the two bits to obtain c.
   Move at +4 until the marker return at 208Q, then −414+c
   until 216Q, then +4 to the origin. This takes (836−2c)QP ticks.
3. During that second trip, select the marker's accelerated final
   interval at 664Q if c is zero or 728Q if c is one. When it
   completes, start the marker's next westward search. The new
   contact starts the next sequence of intervals.

The first trip lasts either sixteen or seventeen half-periods of
the selected marker bit, so [c equals b](../../../Rule30/ForwardRhythmWriteBit.lean).
The total duration (900+2b)QP is the precise change of opening
when one Queue digit is appended. The first changed ray from the
right is tap(k+2) for zero or tap(k+1) for one. The earlier payload
rays are preserved.

The launch at 672Q or 736Q reaches tap(k+5), the required new
marker. Its displacement has grown by a factor of eight. Both
the new marker and the unchanged front interval are ready before
a second output bit can begin. A read with no output leaves
the marker in place.

## Independent replay

~~~sh
lake build Rule30.ForwardRhythm
make orbit_fast
python3 -m unittest discover -s tests -p test_forward_rhythm.py
python3 -m research forward_rhythm --single --verify
python3 -m research forward_rhythm --rules 1,0 --word 1 --events 5 --verify
python3 -m research forward_rhythm --rules 01 --word 1 --events 1 --verify
~~~

[The controller](forward_rhythm.py) receives adjacent pair readings
and origin flags. Its event log also records the optional first
coincidence. The simulator can either step every tick or skip
straight motion between origin crossings. In both cases every
Rule 30 update is performed. The event cap counts the extra zero
and the stop in addition to real commands.

On rules 1,0 with input 1 the first generated one supplies the
next command, which writes a zero.

| Output | Old marker ray | First bit at tick | Second bit at tick | New marker ray |
| --- | ---: | --- | --- | ---: |
| One | −30 | 1 at 264,457 | 0 at 403,721 | −36 |
| Zero | −36 | 0 at 2,128,143 | 0 at 3,176,719 | −43 |

After reading that zero, the extra zero ends at tick 18,348,307.
One tick later the selected front cell reaches the marker on
ray −43. The two unchanged comparisons complete at tick 28,834,068.
A native light-cone replay checks all 72 sampled pairs and four
highest changed rays. A separate single-production example checks
two consecutive writes through tick 33,772,041. These numerical
checks supplement the proof for arbitrary words and running times.
