# Western periods under repeated inverse steps

Suppose a Rule 30 orbit at tick t repeats with spatial period p > 0
at every site j < −a. Its entire initial western tail has a period
with a **fixed odd factor and at most one doubling per two ticks**.
This applies to every compatible row, without choosing a special
predecessor or assuming periodicity on the east.

Let m = p if the repeated output contains both bits or if p is a
multiple of 3. Otherwise take m = 3p. Put

```
q = m × 2^ceil(t/2)
A = a + 11 (q − m).
```

Then `x(j−q) = x(j)` for every j < −A. A smaller period may work.
For a nonconstant output, **two consecutive inverse steps cannot
both double the spatial period**. Directly tracing a period-four
output shows the short sequence of periods 4, 8, 8, 16 is possible.

## Repeated visits

For the perpetual [Bugle Flight](../post_bugle_flight/README.md),
one pair of numbers a,p works for all positive hop counts K and
both inputs. They satisfy `a+p ≤ 138629 + 2^277256`. The initial
western period and preperiod can be taken to be

```
q(K) = 3p × 2^(32180 K)
A(K) = a + 11 (q(K) − 3p).
```

The length at K divides the length at every larger K. The exact
24-sample detector and its all-tick match times stay unchanged.
The earlier bound on the sum of preperiod and period grew as
`2^(128720 K + 277256)` plus a linear term.

The [program theorem](../../../Rule30/DoubleRelayBobbinTrackPostFoldbackPlan.lean)
also fixes a,p once for any recurring Bugle order stream. Any finite
prefix lasting t ticks, with any waits or data updates, can precede
that loop. Use the same formulas with `ceil(t/2)` replacing
`32180 K`. More generally, if a western half-row repeats after
v ticks, with a displacement of zero or one site west, the
[return theorem](../../../Rule30/DoubleRelayBobbinTrackPostFoldbackReturn.lean)
bounds the entire input exterior before a t-tick prefix by
`36 × 2^ceil(t/2) × (v + 1 + 2^(2v))` cells.

These are upper bounds on the size of finite descriptions. The
period **words** can depend on the prefix. They are still too large
to install literally for the flight example. The separate
[Stock construction](../post_bugle_stock/README.md)
has the same 101-bit word for all flights and supports a finite
sequence of updates followed by permanent silence.

## Why two doublings cannot be consecutive

At one site j, knowing the output b and the two predecessor bits
(c,r) at j and j+1 gives the two predecessor bits one site west
as `(b XOR (c OR r), c)`. A zero output followed by one further
backward evaluation reduces all four possible pairs to at most
two. With a recurring zero, comparing three positions separated
by p leaves an equal pair. The entire half-row to their west
then agrees at spacing p or 2p. Constant zero has eventually
constant predecessors, and constant one permits a period of 3.

Write y for the nonconstant output, z for the preceding row and x
for the row before z. If z already has eventual period p, the same
one-step argument on z gives period 2p on x. Otherwise compare these
three pairs of two-bit states for sufficiently negative j.

| Row | First site | Second site |
| --- | ---: | ---: |
| z | j+1 | j+1−p |
| x | j | j−2p |
| x | j−p | j−3p |

If x lacks eventual period 2p, each comparison must remain distinct
as j moves west. Equality at a single comparison would propagate to
all earlier sites, since y repeats with p and z repeats with 2p.

The [finite calculation](../../../Rule30/DoubleRelayBobbinTrackPostFoldbackPair.lean)
assigns an integer from 0 to 5 to these comparisons. It uses which of
the four binary states occur and the order of the first pair. For
every transition with all three comparisons still distinct, Lean
checks that this integer cannot increase moving west and decreases
by at least one whenever y(j+1) is high. There are arbitrarily many
highs to the west. This contradicts nonnegativity. The
[descent proof](../../../Rule30/DoubleRelayBobbinTrackPostFoldbackDrop.lean)
first yields an eventual period, then moves the cutoff back to a
known bound by using the one-step period twice.

## Verification

Lean uses namespace `Rule30.DoubleRelay.Bobbin.Track.Post.Foldback`
and file prefix `Rule30/DoubleRelayBobbinTrackPostFoldback`.

| Modules | Key results |
| --- | --- |
| Pair, Single | `decrease`, `persist`, `single` |
| Constant, Drop | `blank`, `filled`, `dissipate`, `doubleLive` |
| Bound, Return | `twice`, `iterate`, `compressed`, `budget` |
| Flight, Plan | `allDistances`, `installs`, `program`, `plans` |

```sh
lake build Rule30.DoubleRelayBobbinTrackPostFoldbackFlight Rule30.DoubleRelayBobbinTrackPostFoldbackPlan
python3 -B -m research double_relay_bobbin_track_post_foldback 0011 000
python3 -B -m research double_relay_bobbin_track_post_foldback 0 30
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_post_foldback.py
```

The Python replay reads the output word from site 0 westward.
Each digit of its second argument chooses the current predecessor
bits at sites 0 and 1 as a binary pair. The algorithm finds the
first repeated pair and output phase, then trims the resulting
period and prefix. Tests compare direct forward Rule 30 on the
reconstructed tails and enumerate all four-step choices for all
nonempty output words of length at most five.
