# An unbounded train of writes before a generated contact

The [Dial](../overview/README.md) program `(10, ε)` has a fixed site-zero
readout for an unbounded family. The readout checks for **three
consecutive lows** at every ordinary tick. The entire contact row
differs by just the generated head between the two inputs of a pair.
Changing that cell alone on a diagnostic copy exchanges the futures.
The installer still prepares one particular opportunity.

## Source

For every free digit b write b0. End this word with 1 for the short
input or 10 for the long input. Let n be the number of free digits
and r be one plus their number of ones. For instance, free digits
101 give the words 1000101 and 10001010. The source result holds
at all lengths. The physical theorem uses n ≥ 289.

During the first K = 2n + 1 commands, a one appends 10 and a zero
appends nothing. Every phase-one command is a miss. The first free
one, or the final compulsory one if there are none, supplies the
first generated head. At command K the two states are

| Input | Phase | Tape | Future |
|---|---|---|---|
| Short | 1 | `(10)^r` | Mark immediately and empty after another 2r deletions |
| Long | 1 | `0(10)^r` | Consume 0 and then regenerate a fresh pair every two commands |

Thus the detector is equivalent both to a marked command and to
actual exhaustion. The long input stays productive indefinitely.

## A common reference orbit

Consider the [Edge](../../watch_head_canal/edge/README.md) reference row with
the phase-eight Canal medium through 0 and 23992 packed from site 1.
The rightmost one is the start of the fixed header `10`. On this
one live Binary Queue clock, **every moving tap j ≥ 580** passes a
station where a single high would generate a packet. The ordinary
run remains quiet. The high is an intervention on an independent
copy, and these crossings need not coincide with source commands.

For the unshifted tap at −M, take m = 2 + ((M + 6) mod 13).
Its ray reaches site −41m + 6 after M + 6 − 41m ticks. This is at
least j − 580 ticks. The station at −41m is then at phase 6 and the
ray carries a natural zero. Changing just that zero to one gives
packet `0xadb` 31 ticks later. Every such packet reaches the **same**
receiver at −574 after a total of 31 to 1,579 ticks from the change.
The local calculation allows arbitrary cells beyond the first 47
east of the station. A deep tap can therefore relay a decision
before it escapes. This fact does not give a genuine late launch
on the unmodified reference.

## Placing the genuine command

The prepared pair uses tap j = K + 1. With the Binary queue age
function, put

```text
T = 2 × (age(K, (10)^r) − age(0, short input))
B = 41 × (T + 7)
```

The installer chooses the reference crossing for j, translates its
station to B and copies the final raw input symbol to B + 6 in the
target row. It solves backwards to get the initial finite patch.
Each initial row has the same period-533 west and blank east. T, B
and the patch extent are identical within a pair. They can vary with
the free digits. The two initial rows generally differ at many cells.

At T the short input is at the **actual first marked launch**.
The tap at B + 6 physically reads the generated high. Changing it
removes every marked parse of that row and suppresses the detector
forever. The first ordinary `000` ends at 130T + 935. The proof
covers the entire prefix from initialization through contact and
delivery. The long input's raw parse at T has a zero head. Its
actual command K starts **later**. No `000` ever occurs on the long
input, and setting its contact high produces the short future.

The source supports arbitrarily many earlier writes and misses.
Preparing a row backwards with the final input symbol at one
calculated time is substantial work in the encoder. This is a
selected-contact result. An open-ended search for an unknown
generated mark remains missing.

## Verification

[Reference crossings](../../../Rule30/QueueDialCrossing.lean) ·
[Installation](../../../Rule30/QueueDialInstall.lean) ·
[Receiver](../../../Rule30/QueueDialSignal.lean) ·
[Source](../../../Rule30/QueueDialTrain.lean) ·
[Raw launches](../../../Rule30/QueueDialMarked.lean) ·
[Miss and veto](../../../Rule30/QueueDialContrast.lean)

```sh
lake build Rule30.QueueDialContrast
python3 -m unittest discover -s tests -p 'test_queue_dial_train.py'
python3 -m research queue_dial_train
```

The replay checks source steps and the ordinary local response for
all thirteen residues on the reference orbit. It does not allocate
the exponentially large prepared patches. The all-rank, all-time
and complete patch results are symbolic Lean proofs.
