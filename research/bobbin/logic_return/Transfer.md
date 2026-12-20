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
