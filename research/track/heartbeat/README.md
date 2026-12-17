# A stationary heartbeat obstruction on six fixed Track encodings

A detector that waits for a fixed site's first break in periodicity
cannot recognize two-counter halting on these encodings. Even an
independent periodic column on just the forever-incrementing examples
would suffice to bound the search for **any** fixed finite alarm.

[Strip](../../../Rule30/TrackHeartbeatStrip.lean) · [Bound](../../../Rule30/TrackHeartbeatBound.lean) · [Reduction](../../../Rule30/TrackHeartbeatFamily.lean) · [Six families](../../../Rule30/TrackHeartbeatSix.lean)

This is a restriction on the choice of installation and receiver.
It leaves open a fixed word that is absent on nonperiodic silent traces
and installations on distinct orbits. It does not settle Rule 30
universality or the behavior of any particular isolated column.

## Why a finite strip suffices

Consider a Rule 30 orbit. Suppose two columns at sites a < b are
periodic with common period p from time T. Their traces need not
agree. Let d = b − a − 1. The intervening d cells have at most 2^d
configurations. Among the times

    T, T+p, T+2p, …, T+p·2^d

two have equal interiors. All subsequent rows agree at that same
separation throughout the closed strip. This follows by determinism
inside and periodicity at the two ends.

They also agree at **every site west of the strip**, with no
additional transient. Given the entire future at two adjacent sites,
Rule 30 determines the western neighbor at every tick using

    west(t) = center(t+1) XOR (center(t) OR east(t)).

Apply this identity successively to the west. Thus any stationary
local pattern lying at or west of b, even a finite spacetime
template, must start before T+p·2^d if it occurs at all.

## No eventual heartbeat on all live controls

[Exclusion](../../../Rule30/TrackHeartbeatEdge.lean) · [Physical edges](../../../Rule30/TrackHeartbeatBlank.lean) · [False alarms](../../../Rule30/TrackHeartbeatControls.lean) · [Finite bound](../../../Rule30/TrackHeartbeatHorizon.lean)

For each of the six reference rows the black cells have a leftmost
member z. It moves one step west at every tick. If **any two**
distinct stationary sites eventually repeat, take the product of
their periods and the later onset. The strip argument above gives
times s < t with identical future rows on the whole western half-line
ending at the eastern site. Wait long enough that both left edges
are inside that half-line. They must agree there, yet the later
edge lies strictly farther west. This is impossible.

It follows that among starts on the same master, at most **one age**
can have an eventually periodic trace at a given fixed site.
Even if the sensor moves between installations, two settling traces
would require i + A = j + B. The argument allows different periods,
phases and transients, with no effective bounds on them.

Take a control parameter n, then take a second one D(n)+1. Their
installation ages are distinct. At least one of those two live runs
has arbitrarily late disagreements for **every** positive period.
As n can be arbitrarily large, no fixed warm-up, restart rule that
simply waits, or choice of period per input can give permanent
periodic silence on all live controls. `TrackHeartbeat.six` rules out
a period-break detector on the six families directly in Lean, without
an undecidability premise. A station can still avoid a particular
word without settling, and the theorem does not exclude a lone
exceptional age.

### Finite witness

For ages A < B, site i, proposed periods p,q > 0 and warm-ups N,M
respectively, `twoStarts` gives an inclusive deadline. In master time put

    a = i+A, b = i+B
    T = max(A+N, B+M, z−b)
    L = T + p·q·2^(b−a−1)
    H = 2L+b−1−z.

At least one mismatch completes by H−A or H−B on its respective
installation. Both samples in that comparison are after or at
its warm-up. Indeed, if all comparisons matched, two equal strip
interiors at s < t ≤ L would imply agreement on the strip for
the next H−t ticks. The two easternmost sites then determine the
bit at z−t on both starting rows by [westward recovery](../../../Rule30/Center.lean).
That takes b−1−(z−t) ticks, which fit since t ≤ L. This bit is black
at t and white at s.

The bound grows exponentially in the separation. `witness` in
[track_heartbeat.py](track_heartbeat.py) checks small examples with
the native orbit runner. The tests independently recover reported
bits using scalar light cones.

## Getting the two columns from known nonhalters

Each installation in one fixed family has the form
`frame seed A`, where A is an effective function of the input.
After t further ticks, its site i is master site i + A at time t + A.
This statement uses ordinary laboratory coordinates. Unlike the
[moving obstruction](../../copper_guard/suffix/README.md), a stationary site
corresponds to a different column for every start date.

Use the one-instruction program that increments X and loops forever,
starting with registers (n,0). Each of the six
[installations](../../../Rule30/CopperGuardForeverResult.lean) gives a date
D(n) ≥ n. No monotonicity is needed.

Suppose the fixed column i on these controls is periodic from
time T(n) onward with period p(n) > 0, both known effectively.
For a target starting at age A and a local test with rightmost site c,
choose

    l = A + max(c − i, 0)
    r = D(l) + 1.

In the target orbit, sites a = i + D(l) − A and b = i + D(r) − A
are the two control columns after shifting their time origins.
Now c ≤ a < b. Use the common period p(l)·p(r) and the later
onset max(D(l)+T(l), D(r)+T(r)) − A. The strip bound gives a
finite test for every target, without knowing its outcome.

## Exact scope

`Family.reduces` gives the finite scan equivalence. `Family.missed`
specializes it to detecting a site's first disagreement p ticks apart
for any fixed p > 0. Here perfect periodicity on the controls follows
from the proposed detector's correctness. No conjecture about the
chaotic behavior of Rule 30 is used.

| Master initialization | Fixed compiler | Twin fixed compiler |
|---|---|---|
| [Queue](../../compass_queue/overview/README.md) | fixedQueue | twinQueue |
| [Span](../span/README.md) | fixedSpan | twinSpan |
| [Quiet](../../double_relay_bobbin_track/quiet/README.md) | fixedQuiet | twinQuiet |

For the general reduction without an edge, Lean checks the finite
Boolean computation. The undecidability step is external. A fixed finite pattern, or
a fixed period disagreement, is effectively testable. A finite
scan of one of these computably initialized orbits would therefore
decide two-counter halting, contradicting
[Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
The [instruction translation](../../double_relay/bobbin_universal/README.md)
uses explicit destinations for fall-through and a halt label for
out-of-range transfers. The more general reduction requires an
effective test and effective onset and period choices.

```sh
lake build Rule30.TrackHeartbeatControls Rule30.TrackHeartbeatHorizon
python3 -m research track_heartbeat
python3 -m unittest discover -s tests -p 'test_track_heartbeat*.py'
```

The physical replay checks the strip argument on small periodic
rows. The six compiler families are treated symbolically in Lean.
