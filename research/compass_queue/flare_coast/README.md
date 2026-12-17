# How far a generated Queue head must be from a Flare guard

A pair of cells moving east at one site per tick is enough to force
a cone of additional cells on the Flare background. On an interval
of ordinary ticks `[A,B]`, suppose both cells follow the period-143
plate at the correct phases. Then the **next** cell east of the pair
also follows the plate from tick `A+28` through `B−23`. The result
holds for every Rule 30 row, with no condition on either exterior.

For the Drum background the corresponding interval is
`[A+26,B−14]`. Both results follow from the same finite proof checker.

## Consequence at an unknown marked launch

Use the moving Queue clock of period P with initial age E. A ray
of address r is the site r+t at tick t. Let the source start on
a tape w, so that E is its launch age. Suppose the command of
index k, starting at zero, has head one at physical time T, with
`k ≥ length(w)`. All original symbols have now been consumed.
Its generated head is on ray `tap(3k+1)`.

Suppose two adjacent rays, the upper one **d sites below the head
ray**, exactly follow the Flare background through ticks 0 to T.
The theorem `Coast.separation` gives

~~~
2T < 153d + 45.
~~~

Thus increasing the clock period, translating the installation,
or choosing a different exterior for every input cannot keep a
late generated head a bounded distance above this intact pair.
For instance, a launch at tick 786 requires at least 10 sites of
separation. The bound concerns this particular mechanism. It is
compatible with a much longer westward return like [Span](../flare_span/README.md).

For the corresponding boundary version let s(t) be a position that
can depend on the entire history. Assume it increases by at most
one per tick and every cell strictly below s(t) follows the same
unbroken Flare background until T. Define d as the nonnegative part
of the distance from site s(T)−1 to the head at T. The inequality
still holds. When there is at least one more data bit after the
generated head, the stronger inequality is

~~~
6T < 323d + 95.
~~~

A diagnostic change of that one head cell cannot influence any
site below `s(T)+v` after v more ticks unless `2T < 306v + 45`.
This follows by the Rule 30 light cone. It applies even when the
receiver runs east at unit speed after launch. No claim is made
about a different receiver, a guard already broken at an earlier
tick, or information emitted before the launch. For arbitrary
command indices the related bound in `Coast.length` keeps the
initial calibration term `2PE`.

## Why two rays matter

In moving coordinates the update on words is

~~~
F(x) = x XOR ((x >> 1) OR (x >> 2)).
~~~

Suppose the next cell and its neighbor have bits a,b. The two
observed rays impose two tests. When the immediately lower ray
is zero, a agrees with its background. Also `a OR b` must always
agree with its background. The second test uses the upper of the
two observed rays at the next tick.

Begin with all two-bit words passing those tests, separately at
each phase. At each width remove words missing a possible successor
or predecessor. To advance a word, try every pair of fresh high
bits. In the reverse direction the old high pair and the required
new low word determine the entire old word uniquely. After pruning,
extend the surviving words one more site to the east and repeat.

The proof retains only the reasons needed to contradict a wrong
first bit. A record specifies a phase, word, width and the number
of ticks needed on either side. It can use the two initial tests,
split the next bit, or refer to the four branches of a forward or
backward step. All references go to earlier records. The Lean
checker verifies every implication including the claimed time
intervals and the inverse witnesses. The resulting proof is local
and does not depend on completeness of the search.

| Plate | Phases | Maximum prefix width | Proof records | Start trim | End trim |
|---|---:|---:|---:|---:|---:|
| Flare | 143 | 24 | 1,378 | 28 | 23 |
| Drum | 91 | 18 | 657 | 26 | 14 |

The Flare plate advances by phase 40 per tick along a ray. A
displacement of one site to the east adds one to the phase.
For Drum these increments are 1 and 35, respectively.

## Conflict with the Queue clock

Iterating the Flare result d times forces the head ray on
`[A+28d,B−23d]`. Every two diagonal plate traces have an equal
bit somewhere in their first 16 ticks. A 16-bit word and the
complement of any such word fall into disjoint residue sets
modulo 1071. Lean checks a table separating these sets. The
15-tick version fails.

The head ray changes polarity after exactly H = P·2^(3k+1) ticks
from **every** starting tick. This is the rightmost-difference
property defining the tap and its preservation by the moving
update. It is incompatible with two forced 16-tick segments
spaced H ticks apart. Hence

~~~
B < A + 51d + H + 15.
~~~

At a generated launch, E is at most 2^(3k). The age at the launch
is `2^(3k) · (7 + 8 body(u))`, where u is the remaining tape
after the head. Consequently H is at most T/3 and, for nonempty
u, at most T/19. Substitution proves the bounds above.

## Reproduction

```sh
lake build Rule30.CompassQueueFlareCoastGenerated Rule30.CompassQueueFlareCoastDrum
python -m research compass_queue_flare_coast
python -m unittest discover -s tests -p test_compass_queue_flare_coast.py
```

Use `--constants` to reproduce the packed records. The tests compare
the regenerated records with the checked Lean files. The principal
results are `Coast.Line.cone`, `Coast.Pair.cone`, `Coast.drumCone`,
`Coast.tap`, `Coast.separation`, `Coast.generated`,
`Coast.generatedLong` and `Coast.visible` inside
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare`.
