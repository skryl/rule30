# A delayed Bobbin write at a fixed Rule 30 alarm

A generated phase-two command of the [five-rule Bobbin
source](../../forward_loom_bobbin/fifo/README.md) appends **X** or appends nothing.
The same two Rule 30 sites **0, 1** produce **01** at some time
exactly when this command writes X. Loss of the 13-tick recurrence
at site zero is an equivalent condition. Both tests are passive and
apply from initialization. The no-write branch stays quiet forever.

There are 2ⁿ independent labels at each width n. Their decision
commands have **2ⁿ different launch dates**. A single width-dependent
alignment covers them all. The alarm is a sensor for this one write.
It makes no claim about eventual exhaustion of the Bobbin queue.

## X/Y records and one extra zero

Use the original table (10000, 00100, 01000, 0, 00110), with
X = 01000 and Y = 00100. For an n-bit label w, concatenate the
following records, then append a single zero.

1. For each complemented bit, substitute X¹⁰ on zero, XY⁵X⁴ on one.
2. Repeat Y X²⁰ Y X¹⁰ exactly n+1 times.
3. Apply step 1 to the uncomplemented bits.
4. Encode each original bit again by XY on zero or YX on one.
5. Append X^(199n+84).

The total number of records is N = 253n+116. Each bit chooses twelve
literal X/Y sites independently of all the others. In step 5 there
are [199n+84 specific prior writes](../../../Rule30/QueueVetoBobbinCount.lean)
of Y in the first sweep.

At command 10N+1, each X has become a single zero and each Y
has become X. The generated prefix in step 1 has length
30n−20r, where r counts the ones in w. The repeated units in step 2
now have period 40 with highs at offsets 1 and 26. Advancing 30n+1
more commands reaches offset 1 or 21 according to the parity of r.
Every expanded prefix tile contributes five zeros to the new queue
and every traversed half-period contributes one X. The total
number of cells appended is [exactly 5n](../../../Rule30/QueueVetoBobbinShift.lean).

Thus at **J = 2560n+1162**, the [real phase-two head](../../../Rule30/QueueVetoBobbinSource.lean)
is high on even labels, low on odd labels. The queue has 260n+123
cells in either case. The generated copies from step 4 still encode
every label bit, so the bijective launch age is different on every
input. A high head writes X and a low head skips.

## Physical alignment

The [installer](../../../Rule30/QueueVetoBobbinAperture.lean) uses Bobbin's
21 raw program cells, a fixed periodic spacer drive and five
literal copies of each label bit plus two zero pins. Two periods
of the eastern header give a clock step of 2^16 ticks. The
[proof of the clock](../../../Rule30/QueueVetoBobbinClock.lean) transfers the
earlier [selector construction](../window/README.md) by a light-cone
argument. The entire final patch is finite with common endpoints
at fixed width and alignment. The two exterior periods never vary.

Let U = 2^(16+J), S = 2^(260n+123), and choose any integer k
from zero to S. The selector output time R = U(1+4(S+1+k))
depends only on width and alignment. A scan starts 9(5n+2)+10
ticks before R. It starts after the true launch of J on **every**
label. On writing labels even R+4U+74 occurs
[before command J+1](../../../Rule30/QueueVetoBobbinTime.lean).
The fixed positive alarm occurs at D+72+129(D+1) for D = R+4U+2.
There is no need to check a particular time to detect it.

The queue projection on this orbit uses the Binary clock and the
input-specific initial age. That age is needed in the simulation
invariant. The physical installer does not evaluate it, the launch
date, the parity or the future queue. It prepares a scheduled
selector with redundant literal pins. This distinction matters
because the clock contains many different possible input paths.

## Causal checks and limits

The moving [raw head cell](../../../Rule30/QueueVetoBobbinHead.lean) has
the complement of the logical bit. The selectors produce that same
raw bit later at the same moving tap. A one-site diagnostic flip
at launch [excludes every parse](../../../Rule30/QueueVetoBobbinEdit.lean)
with the old head and changes the later crossing. Separately, changing
just the crossing cell [prevents the alarm forever](../../../Rule30/QueueVetoBobbinVeto.lean).
The earlier edit may disrupt the preparation. Permanent silence
from that earlier edit alone has not been shown. The autonomous
result uses neither edit.

The [summary](../../../Rule30/QueueVetoBobbinResult.lean) is a write detector
for a restricted family, with a scheduled opportunity and a second
physical computation of the bit. The open question is how to sense
exhaustion after an unknown number of later commands on an arbitrary
X/Y input with one trailing zero.

## Reproduction

```sh
lake build Rule30.QueueVetoBobbinResult
python3 -m unittest discover -s tests -p test_queue_veto_bobbin.py
python3 -m research queue_veto_bobbin 01
```

The tests run the ordinary tag system and replay the fixed table,
spacer, selectors and sender under shortened preparation and flight
delays. The full physical durations are proved in Lean.
