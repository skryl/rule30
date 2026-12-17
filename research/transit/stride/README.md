# Why the times of the readings matter

The [prescribed single-site walk](../../forward/slice/README.md) can follow a
cyclic tag computation with an external timing calculation. On the
same walk, a fixed local halt pattern of **any finite size** cannot
replace that calculation on [Queue](../../compass_queue/overview/README.md) or
[Ring](../../compass/ring/README.md). This covers all marked programs on their
respective layouts. It also covers the ordinary empty-tape convention
whenever some input never empties.

In fact, at each depth the observer can keep the set of all movies
seen there. It can label each movie with the time modulo **any fixed
positive integer**. It can inspect the entire right half of each row
of the movie. Once the number of rows, origin, clock and walk are
fixed, a sufficiently long initial string of zeros makes those sets
identical for **all continuations of the input**.

A movie starts at the detector's position at its first tick. The
subsequent rows are in the same absolute coordinates. The set records
which movies occurred. The time order, counts of repetitions and
precise dates inside each visit are lost. Observers using those
features remain outside the theorem.

## Two explicit pairs

The walk starts at site a and at tick t reads site a + t − k, with
k the integer base-two logarithm of floor(t/2), taken as zero at
t = 0 and t = 1. Depth k includes the whole time interval from
2^(k+1) inclusive to 2^(k+2) exclusive.

| Layout | a | Positive | Silent | Movie rows | Clock modulus | First difference in order |
| --- | ---: | --- | --- | ---: | ---: | ---: |
| Queue, sole appendant 1 | 3 | 0 | 1 | 9 | 4 | 256 |
| Ring pilot | 0 | 10 | 1 | 6 | 13 | 2,048 |

The Queue input 0 empties immediately and 1 reproduces itself.
The Ring input 10 reaches a marked one after two commands. Input 1
loops through six states without marking. At **every depth** their
sets of movies with the indicated clock readings coincide within
each pair. [Witness](../../../Rule30/TransitStrideWitness.lean) proves those
equalities for the infinite future. The last column comes from
native replay using the first six cells of every movie row. It
measures the first unequal movie at the same tick.

## The period saved by the third cell

In the frame moving right at speed one, write X, Y and Z for three
consecutive cells from left to right. Suppose the suffix to their
right repeats after an even number p of ticks. Z repeats after 2p
ticks and Y after 4p. **X always repeats after 4p too.** This holds
for any returning suffix, including the nonblank Ring exterior.

To see why, put D(t) = X(t + 2p) XOR X(t). The difference between
D(t+1) and D(t) is the AND of two bits. They are the change in Y
over 2p ticks and the complement of Z(t). The change in Y over 2p
is constant because its controls repeat. The change in Z over p
is constant for the same reason. Consequently D(t+p) XOR D(t)
either remains constant or flips every tick. After p ticks this
quantity returns, so D(2p) = D(0), giving X(4p) = X(0).

Thus each additional three cells need a period multiplier of at most
four. [Triple](../../../Rule30/TransitStrideTriple.lean) proves this general
bound. The [finite blank-tail analysis](../cost/README.md) has a
sharper asymptotic estimate for that special case.

## How padding hides the rest

Fix an origin, movie height and clock m. A depth k requires only a
right-moving suffix reaching k plus a fixed number of cells into the
patch. Such a suffix returns after p times a power of two, with p = 2
for the blank part of Queue and p = 26 for the Ring exterior. The
period is bounded by a constant times 4^ceil(k/3). For every large
enough k the visit is at least m such periods long. The same proof
works on any walk having this much uninterrupted time at each large
depth for every fixed choice of the constant.

Queue and Ring encode different inputs as preparation ages of the
same trajectory at a fixed program. After enough initial zeros,
preparation ages agree modulo p·2^N for any desired N. For Ring the
shared first bit also preserves the 13-colour residue. At all
shallower depths the two movies therefore agree tick for tick.

At greater depth a change of preparation age may change the order of
the movies. Yet a full visit contains a time for every possible joint
phase of the suffix and clock. The common factor of m and the suffix
period p·2^j divides p·2^m. Choosing N at least m keeps this factor
aligned. [Clock](../../../Rule30/TransitStrideClock.lean) gives an elementary
proof by repetition of powers of two modulo m. The movies and their
clock labels therefore agree as sets, in both directions.

The all-zero tape never reaches a marked one, whereas some extension
always does on the first pass. For emptiness, take a zero prefix of
length divisible by the number of instructions. This returns to the
same program phase and leaves any chosen continuation untouched.

## Verification

The main theorems in `Rule30.Transit.Stride` are
`prescribed`, `Binary.erased`, `Hex.erased`, `Erased.marked`,
`Erased.empty`, `Binary.noLocal`, `Hex.noLocal`,
`Binary.witness` and `Hex.witness`.
See [visits](../../../Rule30/TransitStrideStay.lean),
[observation sets](../../../Rule30/TransitStrideSet.lean),
[preparation ages](../../../Rule30/TransitStrideWords.lean),
[padding](../../../Rule30/TransitStrideErase.lean),
[alarm exclusions](../../../Rule30/TransitStrideAlarm.lean) and
[meeting the early and late bounds](../../../Rule30/TransitStrideDepth.lean).

```sh
lake build Rule30.TransitStrideWitness
make orbit_fast
python3 -m research transit_stride --backend avx512 --depth 15
python3 -m unittest discover -s tests -p 'test_transit_stride.py'
```

The finite replay starts with complete installed patches and checks
ordinary spacetime samples without interventions.
