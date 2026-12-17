# The full Bell trace requires an aperiodic western side

[Clash.walk](../../../Rule30/DoubleRelayBobbinTrackPostClashTrace.lean) rules out
an ultimately periodic western replacement for **any two adjacent columns
of the [Bell](../post_bell/README.md) orbit**. The
columns may be translated and recorded from arbitrary later epochs in
both installations. The challenger can change every eastern cell.
If the initial sites strictly east of 15 are retained, just the ordinary
history at 15 already suffices to rule out the replacement.

This covers halting and nonhalting inputs. The proof uses the complete
ordinary trace. It leaves open a periodic row giving only the designated
sparse samples or realizing an equivalent halt signal another way.

## Four readings force each installation to change

The finite board after one flight has a terminal station at time E.
In each station cycle let o = E+17036 j+1 and Q = 64360. Site −884
at o, o+Q, o+Q+1, o+2Q gives **0101** independently of the register.
The residues 1, 13253, 13254 and 9469 all lie in the certified
common part of the [station trace](../../../Rule30/DoubleRelayBobbinTrackPostClashRead.lean).

During the next flight on the updated board, one hop shifts the
[western interior](../../../Rule30/DoubleRelayBobbinTrackPostClashDrift.lean)
one cell left in Q ticks. Thus the four bits a,b,c,d satisfy
c = a XOR (b OR d). The string 0101 violates this equation.
Choose o during the first 17040 ticks of flight. This works for
every phase because the flight has at least 20002 hops.
At least one reading has changed by launch+145760, even if every
gate input remains low.

## Why no periodic exterior can copy the intervening history

Suppose an initial patch is followed westwards by period p after
a transient of a cells. The old terminal station returns its western
side at E+17036. By left permutivity, sufficiently far west each
old initial bit is [forced by the following 2(E+17036) bits](../../../Rule30/DoubleRelayBobbinTrackPostClashForce.lean).
Consequently a periodic challenger agreeing on a long enough interval
forces the same old continuation throughout the west. The changed
reading above makes this impossible.

There is a [finite lower bound](../../../Rule30/DoubleRelayBobbinTrackPostClashResult.lean).
For global Bell round n after the initial offset, let B be the bound
used for rank n, and s the launch time in round n+1. If a challenger
matches columns d,d+1 at every tick from 0 through max(0,d+884+s+145760),
then

    a + p + |d| > 85177 B + 85180 n.

Hence the finite approximations themselves must use unbounded preperiod
or period.

## Recordings from moving observers

An observer may read adjacent cells at positions w(m), w(m)+1.
Between ticks it may move west by at most one cell or east by any
amount, provided w(m)−m is unbounded below. At tick m, the rule
recovers the western neighbour from the central bit one tick later
and the two present cells. [Sweeping backwards](../../../Rule30/DoubleRelayBobbinTrackPostClashWalk.lean)
recovers the initial row from w(m)−m through w(0)+1 whenever this
interval is nonempty. Thus the full trace determines the western half.
[Pullback](../../../Rule30/DoubleRelayBobbinTrackPostClashPull.lean) shows
eventual western periodicity is invariant under finite time evolution.
Together these facts allow different recording starts and translations.

A fixed pair on Bell never becomes temporally periodic. More generally
the same two-cell trace along such a path cannot reappear after a
delay T and a displacement strictly less than T to the east.

## Checks

The [replay](double_relay_bobbin_track_post_clash.py) finds 3963
usable station residues by scanning the common trace. It also runs
six raw light cones starting at a station boundary or the matching
flight epoch. Both terminal states give 0101. All four masked inputs
give 0111 on a short three-hop flight, where the first offset 1
needs little clearance. The long-flight proof covers all phases.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostClashTrace
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_post_clash
python -m unittest discover -s tests -p test_double_relay_bobbin_track_post_clash.py -v
```
