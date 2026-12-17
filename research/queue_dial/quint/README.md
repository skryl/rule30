# Two independent bits on the three-child schedule

[Quint.affine](../../../Rule30/QueueDialQuintResult.lean) gives a single
autonomous Rule 30 orbit with three physical outputs per visit.
For every visit j and every child index i = 0, 1, 2 the child bit
reappears at the input of visit S + 3j + i. This works for any
positive even S, including the initial token count of every
[Triad](../../penta/triad/README.md) two-counter input. The initial row depends
only on two freely chosen bits. There is no final date, S-dependent
preparation or external control.

**Capacity is two bits.** Every visit emits `aba` or `bab` in
alternation. Child 2 duplicates child 0. All contacts of a given
parity reuse the same value. The physical register does not yet
carry arbitrary delayed tokens, execute the Triad table or detect
halting.

## Physical operation

A stage k begins at tick 234k with origin X = −108k. Its raw contact
is the cell at X−1 on tick 234k + 11. The six Five blocks in a stage
have commands `010000`. The [medium](../../../Rule30/QueueDialQuintMedium.lean)
supplies those commands forever. Each finite part of the western row
can be generated from sufficiently many repetitions of the word.
The left half-row returns after each stage in the moving frame.
Left permutivity then gives a common ultimately periodic western
exterior. The east is blank beyond the eight-cell packet.

| Initial bits | Five phase | Contact | Next bits |
|---|---:|---:|---|
| 00 | 2 | 0 | 00 |
| 01 | 4 | 0 | 10 |
| 10 | 1 | 1 | 01 |
| 11 | 0 | 1 | 11 |

The [contact proof](../../../Rule30/QueueDialQuintKey.lean) also considers
an intervention that flips this one bit. It gives the exchanged pair
with just the sampled component complemented. The next stage is live
on the same medium in all cases. These claims hold for arbitrary
unused eastern cells.

## Delivery and interference

Each visit takes five stages, or 1,170 ticks.

| Event | Stage k |
|---|---:|
| Input to visit j | 5j |
| Child i of visit j | 5j + 2 + i |
| Its next use | 5(S + 3j + i) |

The delay is 5S + 10j + 4i − 2 stages, always positive and even.
This gives the affine timing by recurrence. The same data are also
present at earlier contacts. The construction cannot isolate a
particular later visit.

[Single edits](../../../Rule30/QueueDialQuintPin.lean) reverse the intended
later reading and every other later contact on that parity.
[Two edits](../../../Rule30/QueueDialQuintDouble.lean) can be made independently
at the first two emitted children. From an unedited triple `010`
they give the following later input triples.

| Diagnostic edit | Later inputs |
|---|---|
| None | 010 |
| Child 0 | 111 |
| Child 1 | 000 |
| Child 2 | 111 |
| Children 0 and 1 | 101 |

## Checks

```sh
lake build Rule30.QueueDialQuintResult
make orbit_fast preload_fast
python3 -m research queue_dial_quint 10 1
python3 -m unittest discover -s tests -p test_queue_dial_quint.py
```

The [replay](queue_dial_quint.py) initializes the entire required cone,
samples every stage from the first through all three destinations and
checks the effect of each intervention explicitly.
