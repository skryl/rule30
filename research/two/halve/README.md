# A two-counter halving machine with a stationary halt word

This [ordinary two-counter program](../../../Rule30/TwoHalveMachine.lean) starts
with (X,Y) = (*n*,0). It halts exactly for powers of two, including 1.
The fixed 67-cell word appears at sites −64 through 2 on the halting
instruction and at no other tick. On rejection, the machine increments
X forever and the detector stays silent.

```
lake build Rule30.TwoHalveInput
python -m research two_halve 8 --capacity 10
python -m research two_halve 6 --capacity 10
python -m unittest discover -s tests -p 'test_two_halve.py'
```

## The program

Each pass takes pairs from the active register and gives one unit per
pair to the other register. Active starts as X. A positive test
decrements the active register, and a zero test preserves both values.

| Instruction | Positive | Zero |
| --- | --- | --- |
| first | one | reject |
| one | earn | halt |
| even | odd | exchange active and passive, then first |
| odd | earn | reject |
| earn | increment the passive register and go to even | |

The exchange is a change of instruction label. The machine has two
copies of the five rows, one for each direction, plus stop and reject.
For 8 the successive pass entries are (8,0), (0,4), (2,0), (0,1).
The final test of Y leaves (0,0) and the word appears at tick 5307 for
capacity 10. For 6 the first pass reaches (0,3). The second has one
unpaired unit and the infinite reject loop begins at tick 2177.

## What enters the row

[The encoder](../../../Rule30/TwoHalveInput.lean) takes any binary word. Its
length *m* is the capacity. Its number *n* of ones is the initial X.
The canonical word is *n* ones and *m−n* zeros. For fixed capacity,
all inputs have the same width, position, two tails and reference
train. Each train uses two slots per comparison. Each slot takes
64 physical ticks. At pass *k* and unary index *j* from 0 through *m*,
the two slots are

| Train | First slot | Second slot |
| --- | --- | --- |
| Reference | [*j* = 2^*k*] | 0 |
| Data | [*j* ≤ *n*] | [*j* < *n*] |

The data block is repeated verbatim. At capacity zero there is a
single empty reference pass. Otherwise pass numbers run from 0 through
floor(log₂ *m*). The physical patch uses O(*m* log(*m*+2)) cells.
[TwoHalveTape](../../../Rule30/TwoHalveTape.lean) proves the entire firing set

```
n = 2^k  and  t = 128 ((m+1) k + n) + 59.
```

This is a consequence of the overlapping raw trains. Neither train
is given a list of halving results, a stop bit or a reporting date.

## Reading one instruction

When the active register has *x* units and the other has *y*, let
*e* = 2*y* plus one if a half-pair is pending. At a test the invariant
is *n* = 2^*k* (*e* + *x*). The physical index is *j* = 2^*k* *e*.
The XOR of the current cells −123 and −57 is the positive flag.
[TwoHalveClock](../../../Rule30/TwoHalveClock.lean) proves it on every pass.
A positive test moves to the next index at stride 128·2^*k*. If this
test completes a pair, the earn instruction occupies its own checkpoint
one tick later. An even zero moves to the next block. The ordinary
simulation proves silence on each half-open instruction interval and
uses a positive duration for every step.

The observer needs the capacity, the current pass and its position.
It can follow the instructions without the input value, and does not
write the row. The halt detector needs none of the observer's state.
The growing stride and repeated copies matter. The simulation relates the
receiver to the next copy via the invariant. It leaves open a physical
transfer of the newly incremented register into a fresh, independently
writable test.

## Strength and limit

`classification` and `nonperiodic` prove that no eventual period works
for the unary halting set. For any proposed period and threshold,
`separation` gives a firing input and a silent input one period later
using **the same capacity and ruler**. This is a decidable language.
A general instruction table with unrestricted data-dependent jumps and
unbounded writable storage remains open.
