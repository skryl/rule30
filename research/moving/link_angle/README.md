# Moving Canal links at speed 41/53

The [two-link example](../link_course/README.md) repairs 41 cells twice,
with 53 ticks between decisions. Can it keep doing this forever?

[The Lean proof](../../../Rule30/MovingLinkDrop.lean) excludes an indefinite
schedule at this speed, even with one tick of cumulative timing error
per 600 repairs plus any fixed slack. The result permits arbitrary cells
ahead of the repairs. It applies to every phase of the Canal background.

## The local test

Compare an arbitrary Rule 30 orbit with the Canal background
`B(a+i−41t)` of spatial period 533. Give each mismatch the integer rank
`53i−41t`. A mismatch at time S ≥ 263 must have another mismatch at
strictly lower rank, somewhere between S−263 and S+128 inclusive.

For suppose the first mismatch in question is at site d+1 and all
points of smaller rank in those rows agree with the background. At
relative time k this fixes every cell through

    b(k) = d + ceil(41k/53).

Write p for the background index at d at the central time. Relative to
the boundary, the known pattern repeats every 53 ticks. The shift in its
index is 41−41·53, a multiple of 533. The orbit itself need not repeat.

The finite check constructs a proof by exclusion for each of the 533 possible
p. Each node rules out a finite word immediately east of b, in a specified
time class mod 53, given enough rows of agreement before and after it.
There are three ways to justify a node.

* Split into both possible one-bit extensions.
* Step forward by Rule 30 with all choices of the two unknown eastern
  bits. Check the required cells from b(k) through b(k+1). Every
  surviving prefix must extend an already excluded word at time k+1.
* At time k−1 choose both eastern boundary bits of the old row, then
  reconstruct to the west from the known output using
  `left = output XOR (center OR right)`. Check both western boundary
  bits. Every surviving prefix must extend a word excluded at time k−1.

Each reference points strictly backward in the proof order, even when
it advances simulation time. The verifier checks the time margins on
every edge and the central one-bit mismatch at the root. The widest
word has 54 bits. In [the Python check](moving_link_angle.py), phase
376 takes 94,227 of the 102,071 nodes.

[The Lean verifier](../../../Rule30/MovingLinkSieve.lean) can keep additional
known cells after each step. [The generator](moving_link_angle_table.py)
uses this to shorten the proof to 27,966 nodes, including 22,923 for
phase 376. The kernel checks every rule and all supplied preimages.
[The geometric argument](../../../Rule30/MovingLinkCrest.lean) turns the finite
exclusions into a statement about arbitrary rows. Replay either check
or regenerate the Lean tables in a scratch directory with

```sh
python3 -m research moving_link_angle
python3 -m research moving_link_angle 0 85 94
lake build Rule30.MovingLinkDrop
python3 -m research moving_link_angle_table /tmp/angle
for f in /tmp/angle/MovingLink*.lean; do cmp "$f" "Rule30/${f##*/}"; done
```

## Consequences of the test

If all mismatch ranks are bounded below by K, iterating the local test
gives a growing lower bound of K+floor(t/263) at time t.
[MovingLinkAngle.lean](../../../Rule30/MovingLinkAngle.lean) proves this deduction.

[MovingLinkRhythm.lean](../../../Rule30/MovingLinkRhythm.lean) applies it to two
cases. [MovingLinkDrop.lean](../../../Rule30/MovingLinkDrop.lean) supplies
the local theorem and proves a stronger bound on variable delays.

* Any finite run of `Course.Steps` has at most 31,376 links. This is
  an upper bound with no claim of optimality.
* In a `March` let s(j) be the successive dates at which phase 11 is
  ready through station d+41j and the next 41 cells are still damaged.
  The lower medium must remain good there through the next date and
  s(j) must be congruent to j modulo 13, starting at 0. Then
  |s(j)−53j| cannot stay bounded. Indeed, a uniform upper bound on
  s(j)−53j gives a lower bound on all mismatch ranks. The damage at
  each date then forces increasing earliness relative to 53j.
* The stronger result `corridor` rules out |s(j)−53j| ≤ j/600 + C for
  every j, for any fixed C. The mismatch at each station implies one at
  a lower rank within a bounded number of ticks. Iteration forces a
  larger difference between the timing errors of two dates than this
  allowance permits.

Other speeds and mechanisms that interrupt or change the phased medium
remain open.
