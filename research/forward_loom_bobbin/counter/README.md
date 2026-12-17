# Two-bit counters on the original Bobbin source

Each sweep of the five appendants `10000,00100,01000,0,00110` increments
every register in an arbitrary finite array, modulo four. After one
initial sweep the two operands are the installed bits. At each later
sweep the same two roles are played by the generated bits. An input
array `00 01 10 11` gives the following raw head readings.

| First command of sweep | Stage | Registers in order |
|---:|---:|---|
| 68,939 | 1 | 00 01 10 11 |
| 127,697 | 2 | 01 10 11 00 |
| 186,430 | 3 | 10 11 00 01 |
| 245,090 | 0 | 11 00 01 10 |
| 303,809 | 1 | 00 01 10 11 |

**Both operands matter to the update.** At the start of any generated
sweep, replace just the two indicated positions of one register by any
pair `u v`, leaving the rest of the queue and the command phase intact.
The next pair at the original dates is `(u XOR v, NOT v)`. This holds
for all four replacements in every stage, including the link from
stage zero back to stage one. The second register position therefore
controls the next first position, even if every other queue bit stays
fixed at the time of the edit.

The ordinary counter run uses **no edits**. Each replacement is a
separate one-step causal test. Differences in emitted length can shift
later registers and future sweep boundaries in a changed run.

## Construction

Use the four plates W of [Gear](../gear/README.md). Write
`X=01000`, `Y=00100`, `O=00000`. For high bit a and low bit b install

```
(Y if b else O)  W[0]  (O if a else X)  (X if b else O)^509
W[3] W[2] W[1]  (Y if a else O)  (O if b else Y)^510
```

Append the common trailer `W[0] W[3] W[2]` once after all registers.
Changing a changes two initial bits, changing b changes 1,020, and
their positions are disjoint. All lengths are independent of the
values. For N registers, initialization takes 15,320 N + 7,659 commands.
Every later sweep has 12,765 commands per register, then a trailer.

| Stage | Entering phase | Trailer | Low command | High command |
|---:|---:|---:|---:|---:|
| 0 | 0 | 7,659 | 277 | 8,377 |
| 1 | 4 | 7,698 | 308 | 8,378 |
| 2 | 2 | 7,673 | 290 | 8,340 |
| 3 | 0 | 7,600 | 252 | 8,327 |

Add the listed offsets to the current sweep start plus 12,765 times
the zero-based register index. Both commands have phase two. They
append X on a high and nothing on a low. Each extra high displaces
the later output by exactly five. The next low position is after the
first packet but before the second. The next high position lies beyond
both. The [finite checks](../../../Rule30/ForwardLoomBobbinCounterCheck.lean)
verify the neighboring bits at all displacements and both bounds
on each packet.

Under ordinary evolution W[i] becomes W[i+1] modulo four. Filled Y
slots cycle through Y, X, P, X with P = 10000. Filled X slots between
the first two plates follow this sequence one stage behind. Empty O
slots disappear on the first sweep. Four generated sweeps restore
the entire binary queue and phase after 51,060 N + 30,630 commands.

## Verification and limits

[Counter](../../../Rule30/ForwardLoomBobbinCounter.lean) imports the proof.
In `Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter`, `repeated` gives
the current and next head observations for any register, arbitrary
neighbors and any generated sweep. `number` gives its value modulo four.
`branch` constructs an edited continuation and proves both readings
for every continuation with that queue. [Run](../../../Rule30/ForwardLoomBobbinCounterRun.lean)
proves whole-page recurrence and `live`, so **every unedited array
survives forever**. The observations are external. These independent
registers have no carry between registers, no instruction-dependent
exit and no Rule 30 alarm.

```sh
lake build Rule30.ForwardLoomBobbinCounter
python3 -m research forward_loom_bobbin_counter 00011011 --sweeps 5
python3 -m research forward_loom_bobbin_counter 11 --replace 4 0 10
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_counter.py'
```

The [single-record switch](../switch/README.md) makes a
generated operand choose between starting this array and exhausting
the queue. That decision precedes the counter's first reading.

[Exit](../exit/README.md) replaces the trailer of one
frame with a finite suffix. It runs a prescribed number of complete
rounds, then uses the generated high register to select either of
two arbitrary continuations.
