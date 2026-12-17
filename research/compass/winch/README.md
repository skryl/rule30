# A single forward pair reads, scans and writes

**One adjacent pair and four origin walkers** suffice to observe
every command and both halting conventions on every installed
[Queue](../../compass_queue/overview/README.md) input. The pair reads the program header
and stays on the same unedited Rule 30 orbit. All five motions have
speed at most one. No scout starts again at the source and no
walker tests the position of another.

A survey can take the pair much deeper into the rays than the
original head. Returning to that head would require an eastward
speed above one. Instead the next opening represents the same
survivors and the selected appendant **at a greater depth than the
survey**. The new opening is a power-of-eight multiple of the old
one. The program slot still advances just once.

The observer is external. Its four walker positions can separate
without bound and store unbounded information. A finite controller
receives the current pair and the four fixed-origin tests without
communication delay. These resources are still needed by the proof.
The construction gives neither a local Rule 30 halt word nor weak
universality.

## Read the word

Use the serial header of [ForwardLocal](../../forward/local/README.md). Its two
dimensions fix the finite controls. At the first strobe, start one
[Trident](../trident/README.md) lane with roles $X,Y,Z$. Leave a
fourth walker $M$ at the origin. Follow the same three-shade reads.
Only main reads report on an empty tape or a marked one. For a zero
head or an empty appendant, begin the next read in place.

On a nonempty appendant $v$, let $B$ be its finite Queue body value.
The table determines $B$ and $B\ge4$. Use the following motions.

1. Continue reading all survivors through the first empty indication.
   Remember zero, one or more than one survivor. On each east tick
   move $M$ by $-8$ units. Keep it still on west ticks.
2. Take one more strict search. On east ticks move $M$ by $6+B$
   instead. The pair now follows its two rays east until all
   remaining walker phases have finished.
3. Move $M$ toward zero at one unit per tick throughout this phase.
   First move $X$ to zero by one unit per tick. Next move $Y$ to zero at
   unit speed and move $X$ out by one per tick. Move $Z$ out by
   three per tick on both legs. Then move only $M,Z$, taking
   $Z$ out by one per tick until $M$ reaches zero.

The same unit applies to the numerical steps of Trident. For a
header width $D$, one unit is $1/(8+2\cdot2^D)$ sites. Since
$B<2\cdot2^D$, all speeds fit. A fixed remainder in sevenths of a
unit also accommodates the following expansions.

## Expand the opening

Return $Z$ toward zero at one seventh per tick and send $M$
out at eight sevenths per tick. On the first tick transfer one
unit from $X$ to $Y$. The cycle is final if that move brings $X$
to zero. For a short survey with at most one survivor, skip the
transfer and take a single final cycle.

* On a nonfinal cycle, at $Z=0$ exchange the roles of $Z,M$.
  Start another cycle.
* On the final cycle undo the first outbound increment on tick two.
  Keep $Z$ moving to zero throughout. The lag is now held in $Y$
  or, for a short survey, $X$. The other two walkers are at zero.
  Restore the read positions as described below, then wait for
  $Z$ to arrive at zero.

To restore the read positions, use $P$ fixed ticks to prepare
the first marker at distance $P$ and the second at zero, with
shade one. Bring the lag walker to zero by one step per tick.
On each of those ticks run the west **marker** updates of Trident.
The actual pair keeps going east. If the markers are now in high mode, move
the first marker to zero while the other two move out by one per
tick, then exchange the first and third roles. Resume in low
mode, with the returning $Z$ now available as the fourth walker.

## Why the delay is right

Let $n$ be the address exponent immediately after the main read,
$r$ the survivors and $d$ their length. The master age includes
the unknown installation offset $O$. For this calculation measure
durations in ordinary ticks, using the strobe period $P$.

$$
A=P8^n(\operatorname{body}(r)+2),\qquad Q=P8^{n+d},\qquad S=8Q.
$$

At the start of the survey the nominal master age is $A$. The
empty report brings it to $S$. Only east ticks count toward the
nominal age. Thus the survey contributes $-8(S-A)$ to $M$. The
extra search lasts $S$ east ticks and finishes at nominal age $2S$.
At its end the four positions are

$$
(X,Y,Z,M)=(S-h,h,0,E-2S),\qquad E=8(A+BQ).
$$

Indeed $-8(S-A)+(6+B)S=E-2S$. The unknown $O$ cancels. The lag $h$
is the number of actual west steps of the pair. It satisfies
$d<h<S$ by the depth bound on the contacted ray.

The first two legs of step three last $S$ ticks in total. There
is enough time because $E\ge4S$. When $M$ reaches zero, $Z$ has
gained $3S+(E-3S)=E$ and $X$ holds $h$. The nominal master age
is exactly $E$.

An expansion that begins at age $F$ now lasts $7F$ ticks and
reaches age $8F$. Unless final, its outbound walker is exactly
at $8F$. The number $k$ of expansions is one for a short survey
and $h$ for a longer one. In both cases $k\ge d$. The final
restoration needs at most $P+2h$ ticks after its two reserved ticks.
It fits before the final return.

At that return the nominal age is

$$
8^k E=P8^{n+k+1}(\operatorname{body}(r\mathbin{+\!+}v)+2).
$$

This is the precise opening of the newly extended tape. Its first
contact rank is at least $3(n+k+1)+1$, strictly above the last
survey search at $3(n+d)+3$. The lag $h$ remains valid throughout
the return. No timing choice asks the observer for $O,A,Q,S,h$
or either address exponent.

## Verification

Import [CompassWinchMotion](../../../Rule30/CompassWinchMotion.lean) in
namespace `Rule30.Rotor.Front.Pair.Compass.Winch`.

* [Lane](../../../Rule30/CompassWinchLane.lean), [Contact](../../../Rule30/CompassWinchContact.lean)
  and [Survey](../../../Rule30/CompassWinchSurvey.lean) give the one-pair
  invariant and the lag bound. [Charge](../../../Rule30/CompassWinchCharge.lean)
  proves cancellation of the initial offset.
* [Origin](../../../Rule30/CompassWinchOrigin.lean),
  [Restore](../../../Rule30/CompassWinchRestore.lean) and
  [Multiply](../../../Rule30/CompassWinchMultiply.lean) prove the first returns,
  restoration time and variable number of cycles.
* [Coast](../../../Rule30/CompassWinchCoast.lean),
  [Write](../../../Rule30/CompassWinchWrite.lean) and
  [Command](../../../Rule30/CompassWinchCommand.lean) prove reentry, uniqueness
  and preservation through arbitrarily many commands.
  [Alarm](../../../Rule30/CompassWinchAlarm.lean) gives `ordinary` and `marked`
  in both directions. [Motion](../../../Rule30/CompassWinchMotion.lean)
  proves the speed bound and that command times strictly increase.

~~~sh
lake build Rule30.CompassWinchMotion
make orbit_fast
python3 -m unittest discover -s tests -p test_compass_winch.py
python3 -m research compass_winch --mark 1 --verify
python3 -m research compass_winch --rules 0 --word 10 --events 1 --verify
~~~

The first example uses rules one and empty, from input one. The
observer reads the generated one in marked slot one. The second
example preserves a zero and appends another zero. The independent
AVX-512 replays check every adjacent sample, including the serial
header and all intervening coast ticks.

| Event | Generated one | Surviving zero |
| --- | ---: | ---: |
| Main positive read | 2,312 | 587 |
| End of survey | 14,603 | 30,289 |
| Extra record | 30,988 | 63,058 |
| First return | 129,292 | 153,170 |
| New opening | 1,046,796 | 1,242,706 |
| Marked read | 2,095,378 | Outside replay |
| Pair samples | 2,095,128 | 1,242,646 |

The long-survey branch can make the direct time extremely large.
The replay has a tick limit, and separate component tests use
synthetic marker positions to exercise multiple expansions and the
high-mode restoration. The general Lean proofs have no tick limit.
