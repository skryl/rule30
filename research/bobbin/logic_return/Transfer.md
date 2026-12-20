# A data-changing loop with a zero exit

The original five-rule queue now transfers **all of Y into X**.
On a positive test, the machine adds one to X, subtracts one from Y
and returns to the same operation. On zero, it launches the stored
program with the resulting sum. The loop accepts arbitrary natural
numbers, including Y = 0. It uses no instruction budget.

All three inputs are separate. X uses a repeated letter, Y uses a
countdown encoding, and the program encodes an arbitrary chosen
continuation. Loading a new Y leaves the accumulator and program
untouched. The number of positive iterations equals the initial Y.
The loop can feed its result to another accumulator. **Writing a new
countdown from computed data remains open.** A preloaded finite list
of countdowns gives a finite sequence of transfers.

This is a result about the cyclic tag source. It does not settle
Rule 30 universality or give a physical alarm for a universal run.

## A program that tests the sum

Use a five-bit mask. Bit i selects exhaustion when X+Y has remainder
i modulo five. Mask 1 selects multiples of five. Every rejected input
produces unbounded growth on the same source orbit.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_transfer --x 2 --y 3 --mask 1
python -m unittest tests.python.bobbin.test_bobbin_logic_return_transfer
lake build Rule30.BobbinLogicReturnTransferRead Rule30.BobbinLogicReturnTransferChain Rule30.BobbinLogicReturnTransferStages
```

| X | Y | Mask | Input bits | Sweeps | Binary commands elapsed | Result |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 3 | 1 | 1,318,264 | 93 | 521,673,414 | No highs remain |
| 1 | 3 | 1 | 1,318,239 | 93 | 521,669,339 | Growing |
| 2 | 3 | 16 | 1,321,674 | 93 | 523,075,564 | Growing |
| 5 | 10 | 1 | 1,931,289 | 198 | 5,228,220,714 | No highs remain |

The [binary replay](bobbin_logic_return_transfer.py) applies the
five appendants to shared strings. The observations verify the sum
and outcome without affecting any commands. Once every high has
disappeared, any remaining low bits drain. Lean proves the
[exhaustion and growth alternatives](../../../Rule30/BobbinLogicReturnTransferRead.lean)
for all inputs and all 32 masks.

## What gets repeated

The [input](../../../Rule30/BobbinLogicReturnTransferExit.lean)
has write cursor 4 and this sequence of high residues, where each
digit represents a high at that absolute position modulo five.

```text
timer(Y)    1^(5X) 4    store(program)
```

The timer is the [Drift deposit](../../forward_loom_bobbin/drift/README.md)
of a fixed 22-letter trigger, `4123114120444224241112`. Its length
in residues is at most 30 ceil(15Y/2)³ + 660. It holds the outgoing
cursor at 4 for 15Y sweeps. The trigger then changes that cursor to 0.

At cursor 4, each 1 remains 1. Every 0, 2 or 4 returns after three
sweeps with an additional 1 before it. The accumulator thus gains
five ones in 15 sweeps. So does each program letter. After j rounds,
for any j from zero through Y, the queue has exactly the following
form.

```text
timer with Y−j left    1^(5(X+j)) 4    program with 5j ones before each letter
```

A timer with r left is any word that delivers the trigger in 15r
sweeps with cursor 4 held throughout. Its intermediate shape may
change. The number r is unique. So is the stored program, even if
the number of inserted ones is unknown. These are
[whole-queue invariants and uniqueness proofs](../../../Rule30/BobbinLogicReturnTransferStages.lean).
The [positive step](../../../Rule30/BobbinLogicReturnTransferStep.lean)
takes these data to the next value of j.

## Why the accumulated program padding disappears

The program stores its steering bits as either a single `0` or
`2000220022002000220202`. These use only 0 and 2. At release the
timer and accumulator marker supply different phases to data and
code.

```text
accumulator   01030143023
program       02030143023
```

Every group of five inserted program ones becomes five twos, then
five threes, then nothing. The five cursor advances cancel modulo
five. Meanwhile the accumulator sees phase 1 where the program sees
phase 2, so the actual sum survives. After the tenth sweep each
program bit has become a 2 or a 3. The eleventh uses those letters
to write any chosen continuation K and cursor p. This
[decoder](../../../Rule30/BobbinLogicReturnTransfer.lean) is the same
for every number of transfers.

At sweep 15Y + 11 the state has cursor p and word
`4^(5(X+Y)+1) K`. The final extra 4 comes from the marker. A
[31-sweep read](../../../Rule30/BobbinLogicReturnTransferRead.lean)
can leave any chosen digit d repeated X+Y times, followed by an
arbitrary word at an arbitrary cursor. Choosing d = 3 advances the
cursor by exactly X+Y when those letters disappear. This is how the
example reads the sum.

The longer [unary continuation](../../../Rule30/BobbinLogicReturnTransferRun.lean)
delivers X+Y directly to any program expecting the existing
[Scale](../../forward_loom_bobbin/scale/README.md) convention.
[Chaining](../../../Rule30/BobbinLogicReturnTransferChain.lean)
converts it into the next transfer's accumulator and proves the
running sum for any finite list of supplied timers.

## Why an ordinary accumulator cannot directly reload this timer

Starting the next timer has an observable effect. The whole-queue
write cursor stays at 4 through sweep 15Y and changes to 0 on the
following sweep. Changing the accumulator or the stored program
cannot hide this [first departure](../../../Rule30/BobbinLogicReturnTransferClock.lean).

Suppose a converter takes an ordinary repetition count n, runs for
k sweeps, then launches the timer for f(n). The converter may use
arbitrarily many fixed pieces of program interleaved with any fixed
number of runs of n identical blocks. All these runs can use
different blocks. The initial cursor is fixed.

For any e, adding a multiple of 5^e to n leaves the first e + ⌊e/2⌋
write cursors unchanged. Take e large enough to include k + 15f(n) + 1.
The same departure must then occur for every count n + m·5^e.
Every result therefore recurs on an entire arithmetic progression.
The [fixed-delay theorem](../../../Rule30/BobbinLogicReturnTransferBarrier.lean)
rules out every injective f and forces a nondecreasing f to be constant.

Even a different delay for every input, bounded by a common limit B,
cannot launch timers whose values tend to infinity. Compare a count
whose timer duration exceeds B with a much larger count on its
progression. The first departure for the earlier count falls strictly
inside the later count's waiting interval, a contradiction.
[Lean verifies the variable-delay bound](../../../Rule30/BobbinLogicReturnTransferDelay.lean)
including the special case of passing the 31-sweep readout back to
the timer. This leaves open converters with unbounded preparation time
and counts represented in a form other than ordinary repetitions.

```sh
lake build Rule30.BobbinLogicReturnTransferDelay
```

## What a timer must change

For this exact 22-letter trigger, every positive timer starts and
ends with 3. A leading 1 stays 1. A leading 0, 2 or 4 gets a prefix
of at least five ones. At the right edge the same argument applies
because a suffix's outgoing phase history determines its entering
history. A terminal 1 would remain 1, while any other passive last
letter would acquire at least five ones immediately before it.
The trigger starts with 4 and ends in 41112.

Consequently a new positive timer must change **both** ends of the
zero timer. Inserting a single word at one position cannot suffice.
Neither can a fixed format L U^j R for any choice of the count j,
even exponential in the desired time. The
[edge proof](../../../Rule30/BobbinLogicReturnTransferEdge.lean)
applies to the timer field when it delivers the literal trigger.
It permits different formats at zero and different release protocols.

The [whole-queue proof](../../../Rule30/BobbinLogicReturnTransferLayout.lean)
also rules out L U^j R as the **entire** state format, even if the
varying region crosses several fields and both the accumulator and
program are allowed to change. At zero the first letter is 4 and
there are seven fours after the last three. At a positive count the
first letter is 3 and there is exactly one four after the last three.
A single insertion or deletion would have to be at the front to
change the first letter, preserving the incompatible count at the back.

```sh
lake build Rule30.BobbinLogicReturnTransferLayout
```
