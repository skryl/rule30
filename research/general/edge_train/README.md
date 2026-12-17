# Three raw bits return at three times the spacing

Read one bit on the same eastbound ray at each of three consecutive
ticks. All eight words are possible. At an arbitrarily distant receiver
the three letters reappear in order, **one raw cell every three ticks**.
The receiver alternates between two adjacent sites. There is no
inversion. A fixed three-cell test also gives all three answers four
ticks later.

Choose any integer n ≥ 0. The delay is D = 39 + 8n. The first occupied
site is A = 16 + 8n. The west is blank. Pack the initial 31 bits from
site A upward, low bit first. All sites from A + 31 on are free.

| Letter | Send tick | Send site | Arrival tick | Arrival site |
|---|---:|---:|---:|---:|
| First | 0 | A + 3 | D | 0 |
| Second | 1 | A + 4 | D + 3 | −1 |
| Third | 2 | A + 5 | D + 6 | 0 |

## Two ways to send

**Autonomous.** Begin with `0x203`. For each input bit set to one,
add its mask, in order `0x8`, `0x30`, `0x180`. These masks are
disjoint. Start ordinary Rule 30 and make no changes. For raw input
(a,b,c) the three emitted bits are a, a XOR b, a XOR c. Rule 30
generates the latter two at ticks one and two. Applying this same
encoding twice is the identity, so every desired triple can be sent.

**Controlled.** Begin with `0x3bd3`. Write the desired letter directly
at the indicated site and time. After tick 2 the row evolves freely.
[The edit theorem](../../../Rule30/EdgeTrainEdit.lean) shows that changing one
of these assignments changes only its one site at that tick. Of the
three direct arrivals, only the corresponding bit changes.

For example n = 0 and raw input 101 send **110**. Site 0 is high on
tick 39. Site −1 is high on tick 42. Site 0 is low on tick 45.
The assigned version can send 110 by three successive literal writes.

## Where the data travel

The [first 31 sites](../../../Rule30/EdgeTrain.lean) beginning at A − t form
a closed prefix. Its low-end-first word z updates by
`((z << 2) XOR ((z << 1) OR z)) mod 2^31`. No information from its
east can change this update. This is the same edge geometry as the
[finite-seed counter](../counter/README.md).

For matching letters the [two sending modes](../../../Rule30/EdgeTrainSend.lean)
give exactly the same prefix from tick 37 onward. It repeats every eight
ticks in the moving frame. Moving A eight places east and waiting eight
more ticks therefore reproduces all readings at the original sites.
The signal occupies a bounded moving prefix throughout this argument.

[The arrival proof](../../../Rule30/EdgeTrainArrival.lean) also verifies a
uniform station. Four ticks after each arrival, read sites −5, −4, −3
as a little-endian integer j. Bit j of `0x9e` is the corresponding
letter. This redundant test uses a three-cell Boolean function. The
direct readings in the table need just one cell each.

## What is missing

This supplies three independent runtime assignments or three
autonomously emitted letters at spacing one, then spacing three. The
length of the train stays three as the distance grows. The construction
does not connect an unbounded stream or provide a return to a sender
and receiver both moving 18 sites west every 39 ticks. A halt detector
for general cyclic tag programs remains open.

```sh
make orbit_fast
python -m research edge_train 101 --n 0
python -m research edge_train 001 --n 50 --tail 101
python -m unittest discover -s tests -p test_edge_train.py
lake build Rule30.EdgeTrainEdit
```
