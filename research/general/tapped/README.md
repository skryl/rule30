# A zero branch at every height

Start the [ruler](../ruler/README.md) by changing one cell on the periodic B
background. Take any four consecutive taps, starting at number i.
Every 384·2^i ticks they hold two two-bit registers X and Y. No other
initial cells are needed, however far out the taps lie.

* X always adds or subtracts one modulo four.
* **Whenever X is zero, Y subtracts one modulo four.** At X=2 it
  reflects, either about the rule Y′=1−Y modulo four or by Y′=3−Y.
* The new low bit of Y can change the direction of a subsequent X step.
  The new high bit can influence the updates of arbitrarily many more
  distant taps.
* The whole interface recurs. All sixteen ordered pairs occur in every
  sixteen rounds. A receiver can start its own controller at the time
  it receives a changed value.

The physical evolution is still the ruler's odometer. Each group has a
fixed program and a repeating schedule. The proof gives a family of
overlapping controllers on that orbit, with finite diagnostic edits
to test the dependencies. It does not supply an independent program
for each address or a way to choose an arbitrary destination.

## Replay on one background

```sh
python3 -m research tapped 0 --depth 5 --replica
python3 -m research tapped 0 --start 36 --depth 6
python3 -m research tapped --array 00 31
python3 -m research tapped 3 --depth 3
python3 -m research interleave --compare
```

In the frame j = x−t the first four taps are at −1, −2, −4 and −6.
Read them as A, B, D and Z. Here X has low bit A and high bit NOT D.
Y has low bit B and high bit Z. These are the first rounds.

| Tick | A B D Z | X | Y |
| ---: | --- | ---: | ---: |
| 0 | 1111 | 1 | 3 |
| 384 | 0111 | 0 | 3 |
| 768 | 1001 | 3 | 2 |
| 1,152 | 0010 | 0 | 0 |
| 1,536 | 1101 | 3 | 3 |
| 1,920 | 0100 | 2 | 1 |
| 2,304 | 1011 | 1 | 2 |

At tick 384, changing X's high bit and one intervening cell in a copy
selects X=2. The same Y=3 now becomes 0 at tick 768. In another copy
change Y's low bit and one intervening cell **after** the decrement at
tick 768. The same X=3 now becomes 2 at tick 1,152. The ordinary orbit
takes X to zero, so the next step subtracts one from Y with a borrow.

At tick 1,536, the freshly written Z is the source for a third
comparison. Keep all other taps identical and change offsets
−14, −13, −9, −7 and −6 once. At tick 4,608 the update of tap 4 has a
different result from the same old value. Taps 5, 7 and 8 do too.
Tap 6 follows at tick 7,680.

## Six destinations from one physical edit

Start reading the same orbit at tick 36. This phase uses the same four
sites and code as above. Three separate comparisons now each need only
**one cell**, including the last comparison over six destinations.

| Tick and one changed offset | Ordinary update | Comparison update | Read at tick |
| --- | --- | --- | ---: |
| 36, X.high at −4 | (0,1) → (1,0) | (2,1) → (3,2) | 420 |
| 420, Y.low at −2 | (0,2) → (3,1) | (0,1) → (1,0) | 1,188 |

In the second row the displayed old states are the values a round
after the edit. At tick 3,876 the ordinary pair is (0,0). At tick
4,260 it becomes (3,3). Flip the newly written high bit of Y at offset
−6 in just one copy. Each of these writes now differs, with **equal
old values** 3,072 ticks earlier.

| Read at tick | Moving offsets with different results |
| ---: | --- |
| 7,332 | −8, −12, −15 |
| 10,404 | −18, −19 |
| 13,476 | −10 |

The entire example repeats after every 384·2²⁰ ticks. The proof uses
the return of the 40-cell window and checks the next updates from
the raw Rule 30 equation. At each repetition the ordinary orbit is
untouched and each diagnostic starts from that orbit anew.

## Simultaneous pairs at arbitrarily many addresses

Group the taps in fours starting at 0, 4, 8 and so on. From any time
on the same orbit, specify any list of N pairs. **All N pairs appear
simultaneously** less than 384·16ᴺ ticks later. Every group has its
controller operating from that instant onward. The local clock of
group j takes 384·16ʲ ticks per round.

For example, at tick 93,312 the first two groups contain (0,0) and
(3,1). The first writes (3,3) at tick 93,696. The second writes (0,1)
at tick 99,456.

Choose the first group's code, then wait up to 15 rounds for its pair.
Choose the second group's code at that phase, then wait up to 15 of
its longer rounds. Each one preserves the entire first group and its
right context. Continue for the remaining requests. The code for a
group can depend on the earlier groups' phases. It is fixed before
choosing its own pair. This selects a common observation time on an
existing trajectory. The observer does not load or overwrite the data.

## Choosing a fixed code

Sample the four physical tap streams once per local round. Shifting by
1, 2, 4 or 8 rounds complements A, B, D or Z respectively, at every
time. The change in Z over a round therefore has odd weight over eight
rounds. Either the even or the odd positions contain exactly one
exceptional value among their four changes. Call that round r and set

    X.low  = A XOR A(r)
    X.high = D XOR D(r)
    Y.low  = B XOR B(r) XOR NOT changeZ(r)
               XOR (X.low AND NOT changeB(r))
    Y.high = Z

Here change means XOR of the bit at that round and the next. The
constants never change with the data. They can be measured from eight
transitions of the physical orbit. Depending on the group, Y.low may
therefore use an XOR of two sites. The same code applies to every read,
including those before r.

X.low alternates. Y.low toggles precisely at even X. At X=0 the high
bit Z toggles if and only if Y.low is zero, as required for a borrow.
At X=2 it follows the other reflection branch. D complements after
four rounds, so over the first four transitions it has an odd number
of changes. Flipping Y.low at the output of round r changes a decision
on X during one of the next two rounds. The comparison keeps X equal
right up to that decision.

## Separating physical and logical edits

A logical edit in these tests changes exactly one tap. It may change
other cells between taps. For any finite number d of subsequent taps,
one such edit to Z at a borrow changes the updates of **all d** on
the same comparison orbit. For the m-th tap after Z, some one of
the next 2^m source rounds has equal old values and different new
values. The comparison then recurs every 2^m source rounds. One source
round lasts eight local rounds. The later cells are sampled at the
same physical times in both runs.

To form the comparison, advance the code of the source block by an
odd number of source rounds. For each additional tap m, add 2^m
source rounds exactly when needed to keep that tap unchanged. Use only
the finite resulting interval. The shift on every higher track is
odd. An odd shift cannot leave a stream with half-period 2^m unchanged.
Otherwise iterating the shift 2^m times would both preserve and
complement the stream. The first differing write and its periodic
repetitions give the claim.

There is also a **one physical cell** test. Flip the single Z cell
without changing any intervening sites. In every subsequent window of
two source periods its immediate left neighbor has a write with equal
old values and different results. The two tests have different ranges.

## A finite binary implementation

Every group exactly executes a [coupled processor](../coupled/README.md) operation.
The replay extracts its twelve bits, runs a separate blank-tail machine
and compares the complete state sequence. The first example gives
operation F17. This second machine performs one round every 1,024 ticks.

The processor also supports a direct raw example with **no XOR or
polarity changes**. Choose operation 49E. The low bits are at offsets
5 and 4, the high bits at 2 and 0. X decrements if X is even and Y
is odd, otherwise it increments. According to X, Y decrements, negates,
increments or holds. Each pair recurs every sixteen rounds. From (0,0)
the first three rounds reach (1,3), (2,1), (1,2). In a copy change
just Y.low after the first write. The third result is (3,3). In a
separate copy change just X.high after the second write. The third
result is (3,0).

## Proofs

| Source | What it checks |
| --- | --- |
| [Interleave](../../../Rule30/Interleave.lean) | Direct 49E program, recurrence and both one-cell comparisons |
| [Tapped](../../../Rule30/Tapped.lean) | Choice of code, branches, full state space and feedback |
| [TappedPhysical](../../../Rule30/TappedPhysical.lean) | The actual infinite ruler orbit, fresh start at arbitrary times and finite logical edits |
| [TappedRoute](../../../Rule30/TappedRoute.lean) | One borrow affects an arbitrarily long list of subsequent taps |
| [TappedBorrow](../../../Rule30/TappedBorrow.lean) | One raw flip affects the next site repeatedly |
| [TappedArray](../../../Rule30/TappedArray.lean) | Arbitrarily many simultaneous pairs with working controllers |
| [TappedSix](../../../Rule30/TappedSix.lean) | One-cell edits in both directions and six physical destinations from one borrow |
| [TappedCPU](../../../Rule30/TappedCPU.lean) | A twelve-bit operation and a blank-tail replica for each four-tap controller |

```sh
lake build Rule30.TappedCPU Rule30.TappedBorrow Rule30.TappedSix Rule30.TappedArray
python3 -m unittest discover -s tests -p test_tapped.py
```
