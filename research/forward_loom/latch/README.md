# A physical gate chain for a three-entry marked language

Check **one stationary site, zero, at every tick**. Report when its
last twelve bits match `10?????????0`. For the cyclic tag table
`001,010010,∅` with slot 2 marked, a finite Rule 30 patch gives a
report exactly on the inputs that ever read a one in that slot.
The proof covers every finite tape. The two backgrounds and the
detector are fixed.

The table has a decidable marked language. The encoder uses that
table's phase structure to prepare a finite Boolean circuit. No new
relay is built during execution. The detector answers a reachability
question, without simulating all the tape writes or tracking the
actual step of the first mark. Extending the [original Loom](../overview/README.md)
to universal tables still needs physical qualification at arbitrarily
many new commands.

A [second installation](../corridor/README.md) on a paired input
family links the exact time of the first mark to two continuously
enabled detectors. It tests a spatial word and a single-cell time
word. Both first appear at tick 47(q+1) for first marked step q.

## An indefinitely delayed collision

Ray r at tick t is the cell at site r+t. For any n ≥ 0, place this
word starting at ray r+1 in increasing site order.

~~~
01101a    (8n zeros)    110b
~~~

Both a and b are literal, independent input cells. Both exterior
regions can be arbitrary. Every four ticks, while a block of eight
zeros remains, the socket `01101a` is restored. The packet `110b`
returns eight rays farther west, consuming those eight zeros. In
physical space the packet has traveled four sites west. Below it the
socket has traveled four sites east.

Rays r+1 and r+2 run through `01, 10, 11, 00` until tick 4n+4,
independently of both bits and both exteriors. At that tick the next
three rays r+1 through r+3 read

~~~
0   NOT(a AND NOT b)   1
~~~

With a one on r, the next tick writes **a AND NOT b** on that ray.
A blocked socket and an inactive packet both reject. On a finite
patch with blank right tail the whole gate and its outputs recur
indefinitely on the same moving rays. The stationary detector has
a separate all-time exclusion proof.

## From one write to the next

Take T = 4n+5. Stage one has its target at site r+T at tick T.
The next socket has its target ray at r−2T in the original moving
frame. Its data position at tick T is exactly the written cell.
The very same equation applies at every link. The packet data follow
one path moving west at unit speed through the entire finite line.

Only the lower field of each link requires inverse preparation.
Solve right to left using the two common clock traces. The preparation
under a gate is independent of that gate's two inputs and of the wake
on the right. Earlier arms can be encoded across multiple initial
cells. The arms are literal at their own entry times. The number of
gates and the spacings are supplied by the input layout.

The last gate writes into the [steering motor](../../motor/landing/README.md).
For zero the motor moves east and protects the station forever.
For one it sends a westward return to the station. The detector
checks the same three bits throughout initialization, the complete
gate chain and the return. No alarm is possible before the last
write, including a test that spans that write. The left exterior is
the period-137 steering plate and the right exterior is blank.

## Why this table works

One reads a bit, appends the current entry only for a one, and
advances the slot modulo three. Marking means reading a one at slot 2.
The first unwritten slot r is initially the tape length modulo three.
All appendants have length divisible by three, so r never changes.
A one at slot j can lead to a mark exactly when j=2 or j=r.

* Slot 2 reports immediately.
* Slot 0 writes `001`. If r=0 the final one is marked.
* Slot 1 writes `010010`. If r=1 the second bit is marked.
* In all other cases every one produced by the unmarked slot has a
  slot different from both r and 2. The same exclusion applies
  recursively to all its descendants.

At each position let h be its bit if its slot is 2 or r, and zero
otherwise. The encoder places arms NOT h and one. The two successive
writes turn the incoming packet b into b OR h. The initial packet
has b=0. A final pair of inverters carries the accumulated answer
into the motor. On every prefix the actual moving cell has the
corresponding partial answer. No alarm observation chooses the
subsequent controls.

For a test family replace each message bit by `100` for a one and
`010` for a zero. The first pass has no marks. For messages of
length m with k leading zeros and then a one, the first source mark
is at step 3m+6k+2, counting from zero. An all-zero message of
positive length generates twice as many `010` blocks per pass,
growing forever without a report. The circuit's reporting time
depends on the layout. Different source steps can give the same
stationary alarm tick.

| Message | First source mark | Gate count | Last write | First completed alarm |
| --- | ---: | ---: | ---: | ---: |
| 1000 | 14 | 26 | 130 | 19,781 |
| 0010 | 26 | 26 | 130 | 19,781 |
| 0001 | 32 | 26 | 130 | 19,781 |
| 0000 | Never | 26 | 130 | Never |

The first completed alarm tick on positive runs is an independent
finite replay. The source dates, eventual positives and perpetual
silence are infinite theorems.

## Verification

In namespace `Rule30.ForwardLoom.Latch` see [Latch](../../../Rule30/ForwardLoomLatch.lean)
for `Ready.next`, `Ready.before` and `Ready.meet`, and
[Landing](../../../Rule30/ForwardLoomLanding.lean) for the independent literals,
common target history, stationary alarm and `recurring`.
[Link](../../../Rule30/ForwardLoomLink.lean), [Line](../../../Rule30/ForwardLoomLine.lean)
and [LineAlarm](../../../Rule30/ForwardLoomLineAlarm.lean) prove the consecutive
physical writes and the stationary verdict for any finite list of arms.
[Cyclic](../../../Rule30/ForwardLoomCyclic.lean), [CyclicAlarm](../../../Rule30/ForwardLoomCyclicAlarm.lean)
and [Generated](../../../Rule30/ForwardLoomGenerated.lean) give `Cyclic.carried`,
`Cyclic.exact_halt`, `Cyclic.generated` and `Cyclic.infinite_silence`.

~~~sh
lake build Rule30.ForwardLoomGenerated
make orbit_fast
python3 -m research forward_loom_latch 0010
python3 -m research forward_loom_latch 0000
python3 -m research forward_loom_latch 10010 --raw --gap 1
python3 -m unittest discover -s tests -p test_forward_loom_latch.py
~~~

The [replay](forward_loom_latch.py) checks the pre-contact clock every
tick, each packet every four ticks, the gate inputs, outputs and motor,
and every stationary observation in the replay interval. A separate
diagnostic flip of a stored output tests that the next gate depends on
it. The ordinary runs and proofs use no intervention.
