# Catching the positive-speed Rule 30 register

The system evolves from a single initial row. Three interfaces use the
same period-101 left tail, thirteen data cells and a zero right tail.
Each has a Lean `Encoding` instance for a finite switch list. Switch
indices start at zero, from nearest to farthest. The Lean namespace
is `Rule30.Marker`.

## One raw site per switch

Start with `RightMemory.seed b`. At site 3 the physical input is the
complement of the moving bit b. Every switch site

    p(n) = −12161 − 232704 n

initially holds a one. Clear any subset of these sites. Change no other
cell. If none is cleared, the positive register continues indefinitely.
If the first cleared site has index n, put

    k = 1350 + 25856 n.

Then `Bit.catches` proves all of the following.

* At every tick 10i+2, for 0 ≤ i ≤ k, the cell at i+1 reads b.
* The word 101101100011 first occurs in the twelve sites ending at
  floor(t/10) at tick 10k. It never occurs there on the unmodified row.
* At tick 10k+26 the actual row satisfies `ReturnMemory.In` at k−7
  with data !b. In particular the cell at k−6 reads !b. Continuing
  to transport this register requires further left-side controls.

For instance, clearing site −12161 gives first contact at tick 13500,
then a sample at tick 13526 at site 1344. Both data values work with
exactly the same perturbation. A switch changes literally one cell,
by `Bit.local_change`, `Bit.background` and `Bit.at_site`.

The more general `Bit.Flip.inbound` permits an arbitrary initial row
behind the first marker and its 21 following unmodified sites. The
row ahead can be any matching `RightMemory.Ready` row. In particular
no hypothesis on cells beyond the thirteen data cells is needed.

For a fixed-tail initial row use `Bit.encoding.row (b :: w)`, with one
true list entry per cleared site. The finite patch starts at
−101(2304·length(w)+1) and ends at 13. By `Bit.accepts` the moving
word occurs at some time if and only if the list contains true.
The theorem `Bit.detects` also covers infinite switch functions, for
which left-tail periodicity is not claimed.

### Why one flip suffices

At the rightmost difference, left permutivity propagates a difference
at exactly speed +1. In that moving frame each bit is toggled by the OR
of its two predecessors. The first 22 bits of the perturbation are driven
by two known columns of the period-101 positive controller. The drive
repeats every 1010 ticks. After 256 such periods the 22-bit packet has
its original value again. The proof packs the 256 successive states into
lanes of 24 bits and checks that 1010 updates rotate them. The two extra
places in each lane hold the boundary input. The first 13500 ticks
consist of 13 periods and 370 extra ticks.

At time 10k the 33 sites counted leftward from k therefore spell
0xeb528b63, with k the low bit. A separate check shows that this word
executes eight consecutive control segments of lengths
13, 1, 3, 5, 1, 1, 1, 1, shifting the origin one site left between
segments. This yields `In (!b)` after 26 ticks for the whole outgoing
data set.

## Packets with a continuation

A separate construction, `Track.First.catches`, writes a fixed
23-bit word (0x3ec0f4, low bit nearest the carrier) starting at
−5−232704n and extending to the left. Its first moving contact is the
six-site word 000011 ending at floor(t/10) at tick 10k with k=25856n.
The incoming register is at k−8 with data !b twenty ticks later.

`Contact.turn` allows a larger packet prepared by `packet v`. For a
chosen continuation tape v of which w cells are needed, write its
23+w packet bits from −9k−5 leftward. Use any k divisible by
101·2^(23+w). This sufficient spacing bound follows by period doubling,
one packet cell at a time. The first 23 bits are always the word above.
The result supplies the first w controller cells beginning at k−8,
including that site if w is positive.

* `Contact.returning` gives m more leftward hops of six sites per
  ten ticks if v starts the corresponding rail and w ≥ 16m.
* `Contact.execute` runs any finite `Reflect.program` following the
  collision, given w at least its duration. The returned answer at
  k−7 is the program evaluated on !b.

These use the same packet for arbitrarily long waiting times. The
spacing bound for larger packets can be extremely large.

## A stationary readout

`Slots.track` uses larger, independently enabled blocks to support
an entire return to the origin. Here the outgoing bit is false.
For index n put m=2^n−1, k=6m+8, A=54m+77, B=70m+114 and T=70m+100.
Enabling this switch overwrites only sites −B through −A with the
corresponding part of the `FastReturn.seed k m true` controller.
All these intervals are disjoint. `Slots.independent` gives the
pointwise independence statement.

If n is first enabled, `Slots.First.moving` gives exact first moving
contact at 10k. `Slots.First.outbound` and `Slots.First.inbound` give
the register samples all the way out and back. On the inbound leg
site 6(m−i)+1 reads true at tick 10k+20+10i for every 0 ≤ i ≤ m.

The fixed detector watches the word 1100110000101011 at sites −14
through 1 at every tick. It is silent forever with no enabled blocks.
By `Slots.First.window` it is silent before A−14 and fires at T.
By `Slots.First.possible` any earlier hit must be in [A−14, 10k+20).
Thus first-hit windows are disjoint for distinct n. The exact first
tick within a window is unresolved. `Slots.accepts` proves that the
fixed alarm ever fires on `Slots.encoding.row w` exactly when the
finite list w contains true.

These constructions read initial switches. An unbounded computation
that generates a switch autonomously has not been obtained here.
The one-site switch and the stationary block are distinct interfaces.

## Reproduction

Run `python3 -m research marker_track` for both data values, a stationary
example and the packed-lane checks. Use `--slot 1` for a later
single-site perturbation, `--switches 00000001` for a longer return
or `--lanes` for the two packed certificates. Python replays examples.
Import `Rule30.MarkerBitTrack` for all the Lean results.
