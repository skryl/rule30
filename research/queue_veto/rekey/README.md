# Masked writes beyond the moving receiver

A real generated queue bit can drive the [stationary Vane latch](../chorus/README.md)
even though preparing the receiver changes the addresses used in earlier
writes. The new invariant keeps the physical masks through the selected
rank. Every deeper mask may change. The adaptive reader takes those
changed bits from the installed Rule 30 orbit, and its opening dates can
change along with them.

This applies to every live command, including commands with other data
still in the queue. For the [fixed five-rule interpreter](../../penta/tempo/README.md),
the selected report on that row is high exactly when the slot carries a
generated halt message. As before, each slot requires a separate row.
There is no physical mechanism yet for choosing the slot or its private
contact on an unbounded run.

## Opposite generated outcomes at one physical appointment

The [four-rule example](../../../Rule30/QueueVetoRekeyPair.lean) appends
`0100`, `0001`, empty, empty on highs at phases zero through three.
Starting with one bit followed by its complement gives the
following tapes. Command numbers count from zero.

| Input | At command 2 | At command 3 | At command 6 | Alarm |
| --- | --- | --- | --- | --- |
| 10 | 0100 | 100 | empty | Yes |
| 01 | 0001 | 001 | 0001 | No |

The second case repeats the whole state at command 2 forever.
At command 3 the opposite heads are the **second bits of generated
appendants**, with two more bits waiting in both cases. The moving
head tap is at offset −39. The previous four-bit write measured
its masks at offsets −34, −39, −48 and −54. A Pin receiver mounted
on −39 replaces the last two rays.

The two deeper mask readings may independently affect the date. In
finite replays, all four pairs of initial toggles at −48 and −54
produce the same set of opening dates on both inputs, in panel periods.

```text
149979   158171   215515   223707
```

The head read is 512 panel periods later. Every such read leaves
residue 987 modulo 2,048. The physical retry of this read has the
same absolute date and site on the two installed rows, for every
chosen retry. Its value alone distinguishes the outcomes there.
Earlier masks, the initial seed and the receiver preparation can
still differ. For this pair no function of the contact date and
site alone distinguishes the two outcomes.

## Why changing the deeper masks works

In the [Veil reader](../../../Rule30/PentaVeilClock.lean), each symbol owns
an octal digit in a date. A generated digit is 6 when its bit agrees
with the mask and 4 otherwise. The code for a popped symbol is odd.
The reader uses the physical head for its next appendant and the
physical mask cells for writing that appendant into its next date.

[Key](../../../Rule30/QueueVetoRekeyKey.lean) and
[Frame](../../../Rule30/QueueVetoRekeyFrame.lean) replace each newly used
key by its actual reading at write time. If all rays through rank
`3k+1` are retained, the head decisions, queue widths and command
numbers through command `k` are unchanged. Higher digits can change
earlier. They only change the selected appointment by multiples of
`4 × 8^k`, the period of the chosen moving ray.
[Phase](../../../Rule30/QueueVetoRekeyPhase.lean) proves this congruence
and equality of the resulting physical samples.

[Calendar](../../../Rule30/QueueVetoRekeyCalendar.lean) takes the selected
residue and chooses a later copy after a public upper bound on every
possible rekeyed opening. Thirteen neighboring periods suffice to
align the Flare contact. The public deadline depends on the fixed
program, command and retry. The private moving date still depends on
the residue. [Causal](../../../Rule30/QueueVetoRekeyCausal.lean) proves that
recomputing this date on the installed orbit gives exactly the same
contact. Flipping only that cell reverses the alarm, as a separate
diagnostic experiment.

## The fixed five-rule interpreter

[Start](../../../Rule30/QueueVetoRekeyStart.lean) begins one tick into the
physical row in translated coordinates. The reader starts with register
zero and finds the length from unary marks. Earlier heads and all
required write masks are actual Rule 30 cells on that same orbit.
[Universal](../../../Rule30/QueueVetoRekeyUniversal.lean) runs this reader
through any chosen Pulse command. During warmup it may prepare only
the first `k+1` input bits. Every positive installation contains the
full input and has consumed it before the report.

[Result](../../../Rule30/QueueVetoRekeyResult.lean) proves a common ultimately
periodic west and blank east for each slot and retry. The histories
through site 281 are identical across all inputs before the common
deadline. The two-column detector and indefinitely repeated storage
test are exact. Some installation reports iff the two-counter machine
terminates. In that case every sufficiently late installation reports.
Nontermination gives silence at all times on all installations.

The adaptive clock, appointment selection and slot preparation remain
external. The common deadline does not make the private preparation
independent of the input. Rule 30 universality remains open.

## Reproduction

```sh
lake build Rule30.QueueVetoRekeyPair
make orbit_fast
python3 -m research queue_veto_rekey
REKEY_MASKS=1 python3 -m unittest discover -s tests -p test_queue_veto_rekey.py
```

The native light cone checks the early copy at 31,584 ticks on each
unmodified panel, measured from the reader's time origin. The eight
moving traces replay every tick through their rekeyed command reads,
using a clipped suffix with a blank east. They test arbitrary prior
mask changes. The actual deeper masks in the long receiver installation
are left symbolic. The huge later retry and infinite alarm claims follow
from Lean.
