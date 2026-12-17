# When an unchanged clock strip rules out a stationary writer

Consider a proposed eastbound archive in Rule 30. Old cells retain
their values after p ticks while moving c sites east, with
`0 ≤ c ≤ p`. It is enough for this to hold on a finite strip near
the writer at regularly sampled ticks. It can force an earlier
site to agree with the archive clock even when the archive itself
contains data.

[Seam](../seam/README.md) gives a concrete test. A single
site-1 change can leave two runs with opposite stored phases at
site 2 for as many visits as desired. Both alarms remain quiet
throughout the experiment. **No fixed p, positive c, sampling
interval or eastern position works for unchanged return strips
on both versions over all these waiting intervals.** The first
failure can be forced before either run signals.

## Finite strip theorem

Let X(t,i) be the cell at tick t and site i. Choose D positive and a
left edge A. Check the following equalities for `j = 0, …, N` and
every i from A to A+2D−1 inclusive.

```
X(jD + p, i + c) = X(jD, i)
```

For nonnegative k and r, put T = kp+r. Whenever
`T ≤ ND`, `A+T ≤ i+ND`, and `i ≤ A+D`, the earlier read is forced.

```
X(T, i) = X(r, i − kc)
```

The same proof applies to a cycling choice of left edges between
A and A+B, using width 2D+B. The common inner band starts at A+B.

The proof first compares arbitrary rows X and Y with the same
observed 2D cells at the N+1 times. Rule 30 is left permutive.
The equality at the next sample, together with the 2D known
cells in the earlier row, recovers the next cell to the west.
Repeated recovery forces equality from A−ND through A+2D−1
on the initial row. Intermediate ticks follow by their light
cones. Take Y to be X advanced by p ticks and read c cells to
the east. Repeated application yields the formula above.

In particular, with D=1 an adjacent pair settles all earlier cells
in this region. One column alone has no such general implication.
The stationary all-zero and alternating rows agree at site 0 forever
and disagree at −1.

## A test before the alarm

Use the [delayed comparison](../seam_reader/README.md) with
`k=2, d=3, l=1`. Take tick 65 as local time zero, the visit
corresponding to j=0 in that comparison. Change just site 1 in a
copy. Over the next 97 ticks, neither run has the spatial alarm or
a missed beat. But at local tick 55, site 2 is high on the ordinary
run and low on the copy.

Suppose both rows satisfied a 17-tick, 17-site return on sites
14 through 53 at local ticks 0, 20, 40, 60 and 80. With T=55, k=3
and r=4, site 2 at local tick 55 would equal site −49 at local
tick 4. The two rows are identical everywhere through site 0 at
the time of the edit. Their four-tick cones at −49 therefore agree,
a contradiction.

The same argument works for every positive displacement through
p. At local time `40r+15` the opposite phases persist if there have
been at least r pairs of further vacant inputs. It suffices to take
this time at least `p(p+1)`, or just `2p` when c=p, and supply enough
samples before the first alarm. The family allows those extra waits.

With c=0, the forced formula is a vertical period. On each live
Seam run, site 0 at tick 6 is high, yet at tick 6 after each
complete terminal clock cycle it is low. Thus an unchanged vertical
strip anywhere to the east cannot be present from tick zero
forever, for any positive period. This leaves the eventual clock
after the terminal return intact.

## Scope and verification

The hypotheses require exact translated equality at the stated
cells and times. A changing representation, thinner band, or
unboundedly departing writer may fall outside the result. This is
compatible with the [Seam archive](../seam_reader/README.md),
which uses changing masks on its sampled rays. It also leaves open
a general queue with dynamic rewriting.

Import [ForwardLoomSeamCycling](../../../Rule30/ForwardLoomSeamCycling.lean)
for the proofs in `Rule30.ForwardLoom.Strip`. The main declarations
are `Repeated.force`, `Repeated.now`, `Stock.back`,
`indistinguishable`, `finite_window`, `example17`, `any_p`,
`no_wall` and `Cycling.inner`.
The independent finite tests enumerate all starting cones for
several small width and timing choices and replay both ordinary
Rule 30 rows of the 17-tick example.

```sh
python -m unittest test_forward_loom_seam_strip
```
