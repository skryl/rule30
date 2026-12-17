# A generated Queue head can suppress or release the alarm

The cyclic program is (1, ε), with a one in phase one marked.
The detector tests 0011 at the fixed sites −2 through 1 on every
tick. All times below use ordinary Rule 30 steps. The default
simulation on the one-symbol word 1 takes the following path.

| Tick | Event |
| --- | --- |
| 0 | Phase zero reads a one. The phase is unmarked. |
| 98 | The generated one is now the entire tape, in phase one. |
| 483 | The resulting register packet is 49. |
| 59,415 | The first 0011 appears. |

Flipping just one cell, site 29,623 at tick 98, changes packet
49 to 429 and keeps the detector dark forever. This comparison
starts with exactly the same initial configuration, through the
whole first source move. The ordinary positive trajectory requires
no intervention. The empty word and the word 0 stay dark forever
without any intervention. Both have a high cell at the very same
site and tick as the positive trajectory. The surrounding state
is essential.

## Identifying the cell

The Queue clock has period two. Its one raw program bit is read at
tick one. In strobe units, the original tape 1 has launch age 7.
The age for the generated tape 1 at address three is 56. The
difference is 49 strobes, or 98 ticks. The moving tap for that
head is tap four. Tap four starts at site 29,525 for the empty
controller. In the moving frame it is the highest disagreement
between the generated one at strobe 49 and the reference zero at
strobe 33. The complete rays from this tap eastward agree after
the edit.

In the Lean namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late`,
`generated` checks the unique raw move duration, the first
marked parse, and the absence of a marked parse after the edit.
`atHead` locates the moving head and gives its polarity.
`contrast` proves the entire ray comparison. More generally,
`disarm` proves that whenever a Queue row encodes a true head, flipping
its moving tap rules out all true-head parses at that observation.
It uses the low binary digits of candidate ages to exclude a
change of address. No assumption that the modified tape parses
as a valid zero is needed.

`select` allows an arbitrary subsequent list of three-state
switch operations. Setting the head cell to one starts the first
register state. Setting it to zero starts the third state.
`observe`, `rerouted` and `sameState` check both physical
indicators after each prefix of operations. The first input bit
can thus affect a whole later computation.

## All words and the timing guarantee

For every finite word, a phase-one mark occurs exactly when the
word contains a one. Phase-zero ones append ones. If there is
no earlier mark, all surviving generated symbols are ones. With
N original symbols the mark is reached within N + 1 − (N mod 2)
source steps. The empty and all-zero tapes produce no mark.

One common western strip serves all choices of the first two
symbols at each fixed length and suffix. Those symbols occupy
exactly two independent physical cells, taps one and four. A
single calibrated upper ray encodes their true launch digits.
They form an OR at tick 483. Each suffix symbol supplies one
prepared switch command. After a hold of h identity commands
the first suffix command starts at 483 + 312h. On positive
words the first alarm is at

    59,415 + 21,736 (h + max(0, N − 2)).

On negative words it never appears. The intervention at tick 98
removes precisely the first input symbol's contribution for every
word. This is `erased`. Its interpretation as a generated-head
edit applies specifically to input 1. For longer inputs the
physical OR can precede the first source mark.

`Late.correct` and `chronological` use a uniform length-only
hold of zero for N ≤ 1 and 2^(6N + 3) otherwise. The actual
positive-duration Queue simulation reaches its first mark before
suffix processing and the alarm. The hold is large. The suffix
controller uses a prepared inverse strip, and the proof uses the
special source classification above. This does not implement an
online reader of arbitrary generated Queue heads.

## Replay

    python -m research compass_queue_flare_late 1
    python -m research compass_queue_flare_late 1 --edit
    python -m unittest discover -s tests -p test_compass_queue_flare_late.py

The Python replay defaults to zero hold and restricts initial
materialization to the sampled light cone. It samples every alarm
tick through 38 steps after the possible first report. The Lean
results give unbounded silence independently of this finite check.
