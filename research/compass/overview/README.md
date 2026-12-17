# Opposite directions and a read after reset

Every 820 ticks, one command meets a unary count. Zero travels left.
A positive count travels right. Both move over the same 101-cell stock.

| Command | At zero | At a positive count c |
| --- | --- | --- |
| 0 | Stay at zero | Advance to c+1 |
| 1 | Start at one | Reset to zero |

Resetting leaves the old count available for a **delayed physical XOR**
with the command. It still works after the front has consumed more
commands. The initial left program works for every initial count.

    python3 -m research compass 1001
    python3 -m research compass 1101 --count 12 --probe 0 1
    python3 -m research compass 1101 --count 13 --probe 0 1
    python3 -m research compass --check

In the first example the count runs through 0, 1, 2, 3 and 0.
The remaining commands are zero, so the final signal continues left.

| Tick | Base | Count | Marker site |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 3 |
| 820 | −120 | 1 | 80 |
| 1,640 | −240 | 2 | 162 |
| 2,460 | −360 | 3 | 244 |
| 3,280 | −480 | 0 | −477 |

## A result from an old count

The two runs of 1101 begin at counts 12 and 13. Both reset to zero at
tick 820. Both reach one at 1,640 and two at 2,460. The old counts still
affect the circuit at tick 2,690. Read sites 2,689 through 2,691.

| Initial count | Three bits | Site 2,690 one tick later |
| ---: | --- | ---: |
| 12 | 100 | 1 |
| 13 | 101 | 0 |

The left input is on the same ray as the original command, advancing
one site per tick. The right input has measured the old count. The
center bit is zero. The local rule performs their XOR at tick 2,691.

## Where to look in general

At round n let t = 820n and x = −120n. The command D is the
complement of site x−1. Site x+3 is the zero test. From site x,
look for the first departure from the ordinary stock. At zero this
is a one at x+3. At c>0 it is a zero at x+202c−2.

Let q be any nonnegative integer. If the current count c is at
least 9q+3, wait L = 2020q+670 ticks. At t+L the sites x+L−1
and x+L read D and 0. The next site reads one exactly when
c>9q+3. Site x+L then holds their XOR one tick later. This uses
no hypotheses on any following commands. Choosing n = 101m+56
and q = 6m+3 puts the three-site gate at sites 9, 10, 11 on
tick 940n+10 for every m with c at least 54m+30.

For any c>0, follow the nine rays starting at x−1 through x+7.
At delays of 10k ticks compare their bits with the stock at that
time, toggling the expected first bit by D. The first mismatch
occurs at k = floor((202c−1)/9), at index (202c−1) mod 9. It
recovers the count from the time and position of this event.
The zero case is already known at x+3.

## How the directions fit together

In coordinates j = site minus tick, the stock bit at j and time u
is bit (95+j+11u) mod 101 of 863665196630573900275863889223, numbered
from the least significant bit. The preparation uses the same
stock on the left and zeros on the right for every finite program.

* The westbound signal advances 47 rays in 41 ticks, or six sites
  left. It can repeat this for 20 steps in one round.
* The eastbound signal advances nine rays in ten ticks, or one
  site right. It takes 82 steps in a round.
* With the switch set, the westbound signal enters the eastbound
  profile after 40 ticks. The remaining 780 ticks give the position
  for count one.
* When a positive count reaches a switch, the stock before its
  marker provides 99 untouched sites. Those sites and the command
  launch the westbound profile in 451 ticks. Another nine steps
  restore the zero position. Meanwhile the old signal continues
  toward the command ray.

All four paths expose the same two boundary histories on the next
unread block. The compiler therefore reconstructs each earlier
column by XOR from its desired value and those two histories.

## Proof and replay

Import [CompassProbe](../../../Rule30/CompassProbe.lean) in the namespace
`Rule30.Rotor.Front.Pair.Compass`.

* [CompassCuts](../../../Rule30/CompassCuts.lean) and [CompassStock](../../../Rule30/CompassStock.lean)
  check the four paths by kernel reduction using [DispatchBuild](../../../Rule30/DispatchBuild.lean).
* [CompassTravel](../../../Rule30/CompassTravel.lean) and [CompassSupply](../../../Rule30/CompassSupply.lean)
  compose them while preserving the unused program. [CompassRun](../../../Rule30/CompassRun.lean)
  gives `orbit` and `feedback` at every round on an unedited trajectory.
* [CompassEcho](../../../Rule30/CompassEcho.lean) proves `Active.before`, `Active.arrive`
  and `Active.probe`. [CompassProbe](../../../Rule30/CompassProbe.lean) gives `gate`
  and `stationary` in ordinary physical coordinates.
* For a program ending by round n, [CompassPeriod](../../../Rule30/CompassPeriod.lean)
  proves `fixed` to the left of −20620n. On the right, `seed.right`
  gives zeros starting at gap(c)+31, with gap(0)=0 and gap(c)=202c−5
  for positive c.
* [compass.py](compass.py) checks exact Rule 30 trajectories.
  [compassSeed](../../../docs/compass.mjs) prepares the same rows in JavaScript.

The late result travels behind the current front. There is no proved
path from that XOR back into the control of a later round. The counter
has an increment and a reset with a zero branch. It still lacks a
general decrement. These facts leave Turing universality open.
