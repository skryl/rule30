# Two physical counters guard a generated mark

Watch **site zero at every tick**. Report when its last 80 values are
77 zeros followed by `110`. Equivalently watch sites −64 through 0 for
64 zeros followed by a one. On the lifted family below, either alarm
occurs exactly when the cyclic tag program eventually reads a one at
its marked command. The spatial alarm comes two ticks earlier.

The first marked generation can be arbitrarily late. Both yes and no
examples send a first one to site zero. The negative case includes
infinite unmarked executions. The alarm language on this family is
nonregular both for the original binary tapes and for the raw finite
patches installed between the two fixed periodic tails.

| Source levels (n,m) | First marked generation | First high at 0 | Three bits from there | Spatial report | Time word ends |
|---|---:|---:|---|---:|---:|
| (0,1) | 1 | 201 | 110 | 201 | 203 |
| (1,0) | never | 137 | 111 | never | never |
| (5,6) | 6 | 886 | 110 | 886 | 888 |
| (6,6) | never | 959 | 111 | never | never |

## Source and generation rule

Use [Trim](../../compass/trim/README.md)'s cyclic appendants `0,100,∅`, starting in
slot 0 and marking a one in slot 2. Take the substitutions

| Color | Lift S | Binary code E |
|---|---|---|
| 0 | 1000 | 100 |
| 1 | 0100 | 010 |

Choose **any** two natural numbers n,m. The literal input is

~~~
E(Sⁿ(0))   000   E(Sᵐ(1)) E(Sᵐ(1)) E(Sᵐ(1)).
~~~

No initial one is marked. The blank triple separates the fields and
preserves the phase. Track each one by its phase, called its color.
A generation reads the tape present at its start. In the color
description, each 0 deletes and advances the phase of the rear by
one. Each 1 emits the current rear phase without changing that phase.
A lifted block processed from phase p emits its original color plus p
modulo three, and restores p.

While both levels are positive, each generation lowers both by one.
There are three cases at the boundary.

* **n < m.** The unmatched left zero advances the phase before the
  lifted right blocks. A surviving color 1 becomes 2. This gives the
  first mark in generation n+1, numbering the initial tape zero.
* **n = m.** The bottom colors 0111 yield three ones at rear phase
  one. This state keeps repeating without a mark. The binary tape
  remains nonempty at every ordinary command.
* **n > m.** The three unmatched right ones first yield three zeros.
  Those zeros delete without shifting the phase modulo three. All
  remaining left levels lower silently.

[The source proof](../../../Rule30/ForwardLoomLift.lean) uses Trim's verified
translation from cyclic tag steps. Three right copies give an exact
answer for both unequal orders and ties.

## How the fronts move

The parser counts aligned triples up to the first `000`, and groups
the remaining triples into threes. On these tapes the two independent
counts are 4ⁿ and 4ᵐ. The encoder extracts each level separately by
integer logarithm. It never compares the levels or runs the tag system.

From site zero, use these two distances.

~~~
u = 137(m+1)           western front at −u
v = 137(n+1) + 64      eastern front at +v
~~~

Both fronts are ones with only zeros between them. The eastern one
can have **any** continuation to its right. To the west, prepare an
eastbound [steering marker](../../quick_library/steer/README.md) using the inverse
local rule on a blank right half. At western distance zero the prepared
profile is the period-137 steering plate below −31 and the 32-bit
marker `0xaa9c7f2a` on −31 through 0, low bit first. Each inverse step
moves the rightmost one one site west. After u steps all sites below
−31−42u are again on the fixed plate. The inversion is solely an
initial encoding operation.

Under ordinary Rule 30 each step decreases both distances by one
while the fronts are separated. The complete lower profile with
distance u becomes the very same construction with distance u−1.
The proof permits arbitrary garbage behind the eastern front.
The nearest ones on either side determine the live counts uniquely.
Every 137 ticks the physical row represents exactly the simultaneous
decrement in the source. Neither the fronts nor the station receive
a clock or a command schedule.

When n < m, the eastern front reaches zero first. The other front
is still at least 73 cells away, so the spatial alarm fires on that
tick. The next two values at zero are 1 and 0, yielding the first
time word. The two first dates are **137(n+1)+64** and **137(n+1)+66**.

Otherwise the western front arrives first and site zero reads `111`
from then for three ticks. Its shield marches east by one cell every
eleven ticks, independent of the entire wake. Seven sites at the
western end of the detector stay on the steering plate, which never
has seven zeros in a row. Also, in every seven consecutive returns at
least one return gives a one at site zero. Every interval of 77 ticks
after deployment thus contains a one. Both alarms are excluded
forever, including windows crossing the first arrival.

## How much the encoding supplies

At capacity N, all pairs with n,m ≤ N use the same start, length and
tails. The split of actual initial cells at site zero has the form

~~~
low(N,m) high(N,n)
~~~

The western part includes site zero. It is independent of n. The
eastern part is a one at v surrounded by zeros, independent of m.
Larger capacities add only padding and leave the infinite row unchanged.
For i < j, appending the same eastern part for n=i distinguishes the
western parts for m=i and m=j. Thus any deterministic reader scanning
the patch from low to high needs at least N+1 states even if designed
for that capacity alone. The source has the analogous separation on
literal binary prefixes.

This is a specialized **generation-level** simulation. It compresses
the lifted words to the two physical gaps. The invariant groups the
continuations after shield deployment because all remain silent. It
does not recover a general tape from those states. The source family
is decidable, and the two initial distances bound the first decision.
The construction gives neither an arbitrary-input alarm for this
table nor a writable universal queue. Rule 30 universality remains open.

## Verification

* [Shutter](../../../Rule30/ForwardLoomShutter.lean) and
  [Race](../../../Rule30/ForwardLoomRace.lean) prove the two fronts, repeated
  subtraction, guard and exact spatial timing.
* [Trace](../../../Rule30/ForwardLoomTrace.lean) proves both direction signatures
  and continuous all-time exclusion for the temporal word.
* [Counters](../../../Rule30/ForwardLoomCounters.lean) and
  [Fields](../../../Rule30/ForwardLoomFields.lean) prove the independent halves,
  raw state lower bound, tape parser, source synchronization and dates.
* [Guard](../../../Rule30/ForwardLoomGuard.lean) proves the generation simulation,
  the equivalence for ordinary cyclic tag execution, nonempty ties and
  the lower bound for readers of the source.

~~~sh
lake build Rule30.ForwardLoomGuard
make orbit_fast
python3 -m research forward_loom_shutter 5 6 --capacity 6
python3 -m research forward_loom_shutter 6 6 --capacity 6
python3 -m unittest discover -s tests -p test_forward_loom_shutter.py
~~~

The [replay](forward_loom_shutter.py) samples both station tests
continuously. It separately runs the ordinary binary source and checks
both counters after every joint decrement. In the negative cases it
also checks the entire marker at every return through the replay
horizon. The two capacity-six examples use 41,333 cells each and
sample through tick 1623. The proof has no observation horizon.
