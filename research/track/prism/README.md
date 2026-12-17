# A raw empty bit and a westward transmission test

On a single [Stripe](../stripe/README.md) orbit, the reader can use **one
literal head bit followed by one literal empty bit per command** after
input-independent calibration. A related test identifies when a
westward path can carry three distinct inputs. The path retains all
three distinctions through the selected depth exactly on an empty
command. This statement includes generated data.

**The appointments remain external.** The reader stores unbounded
timing integers and chooses sites and ticks. The transmission test
compares the actual path to two diagnostic interventions. They are
separate tests, never edits in the computation. The path can lose
a distinction while its unedited output looks just like an empty
command's output. This gives no autonomous halt signal at a fixed site.

## Two raw readings

Let L be the initial tape's octal encoding with digits 4 for zero and 6
for one, head least significant. The initial row alternates from −L
through zero, both endpoints high, with blanks beyond. Start with
A = L+1, F = 1 and U equal to eight raised to the initial tape length.
At command k put j = 3k and use the following two depths.

* D₁ is the first changed depth in the moving frame at age 2F.
* D₂ is the first changed depth at age 4F.

Depth d means position −L+t−d at tick t. The initial bit at positive
depth is zero. To sample an age a at depth d, read that position at
tick a+⌈d/2⌉. The depth numbers and the calibration below depend only
on k. One reference stripe with tape `0` works for every nonempty input.

1. For calibration, sample age 2F at D₂. Let r be this bit.
2. Read the head at age A+F on D₁.
3. Read the empty bit at age A+5F when r is low, A+7F when r is high,
   in both cases on D₂. Stop on a high.

The [time proof](../../../Rule30/TrackPrismTime.lean) places each empty reading
in the forward light cones of its calibration and head readings. The
next head is in the forward light cone of that empty reading.
This geometric fact by itself supplies no controller.

On a live high, take the current appendant, or on a low take the empty
word. Write B for its octal encoding. Update A by adding B × U and
one F on a high, three F on a low. Multiply U by eight once per written
symbol and multiply F by eight. Advance the cyclic rule phase. The
[cursor](../../../Rule30/TrackPrismCursor.lean) uses only these values.
It has no tape register.

### Why the empty bit works

The proof gives A = F × (1 + current octal encoding).
At D₂ a shift of 4F in age complements the bit, so a shift of 8F
restores it. The bit at age zero is high. Write r for the bit at 2F.

| Queue | A modulo 8F | Sample A+5F | Sample A+7F |
| --- | --- | --- | --- |
| Empty | F | complement of r | 1 |
| Head zero | 5F | r | 0 |
| Head one | 7F | 0 | complement of r |

The [selected column](../../../Rule30/TrackPrismLamp.lean) therefore gives
a high exactly on empty. The head bit itself is low on empty.

## What propagates west

Now use the single trial a = A+7F regardless of r. Its launch position
is q = −L+a. Consider the actual row at that time, a diagnostic copy
with q flipped and a separate copy with q−1 flipped. For each row,
start two westward paths of speed one at q and q−1.

At depth d take the first path after ⌈d/2⌉ ticks and the second after
⌊d/2⌋ ticks. At even depths the result is two adjacent sites. At odd
depths it is one site read on adjacent ticks. These two-bit results
can distinguish the three inputs precisely when **every center along
both paths has stayed low at the time of transmission**.

Indeed Rule 30 passes a change from the east only through a low center.
Once a path loses sensitivity the change can never catch its leading
edge. Changing q also cannot affect the leading edge starting one site
west of it. [Rail](../../../Rule30/TrackPrismRail.lean) and
[Capacity](../../../Rule30/TrackPrismCapacity.lean) prove the resulting
three-way test on arbitrary binary rows.

For the stripe, the first obstructing center is fixed by the number
of factors of two in a. [Trial](../../../Rule30/TrackPrismTrial.lean) gives
the following table. D₃ is the first changed depth at age 8F.

| Queue | a divided by F | First obstruction | Three distinguishable results at D₂ |
| --- | --- | --- | --- |
| Head one, remainder v | 14 + 8 × body(v) | D₁ | No |
| Head zero, remainder v | 12 + 8 × body(v) | D₂ | No |
| Empty | 8 | D₃ | Yes |

An alternate [test on the unedited row](../../../Rule30/TrackPrismSensors.lean)
reads just the two relevant centers. At each depth d in D₁, D₂ read
one tick earlier on that same moving ray than the sample rule above.
A high at D₁ indicates a one. After a low at D₁, a high at D₂ indicates
a zero. Both low means empty. This test can occur later than the
calibrated empty bit. The two tests agree on every selected command.

## Scope and replay

Lean proves that the external appointments stop iff the cyclic program
halts. For every two-counter program and configuration encoded by
the fixed interpreter, the [result](../../../Rule30/TrackPrismResult.lean)
gives exactly one selected raw high on the empty track if it halts.
On every nonhalting input all selected empty bits stay low and all
the corresponding three-way tests fail at D₂ and at every greater
depth. Unsampled highs on these rays have no such guarantee.

```sh
make orbit_fast
python -m research track_prism
python -m research track_prism --until 262300
python -m unittest discover -s tests -p 'test_track_prism.py'
lake build Rule30.TrackPrismResult
```

The runner samples moving windows with the scalar or AVX backend,
then separately checks each diagnostic cone. With rule `0` and input
`1` the generated zero's head is read at tick 52, site 39. The empty
bit there is low at tick 85, site 70. The next operation reads an
empty high at tick 396, site 366. Both operations give the same
unedited output `11` at D₂ in the path test. The three outcomes
are `11,11,10` on the generated zero and `11,01,10` on empty.
This example shows why survival of all three distinctions cannot be
inferred from that unedited output alone.

With cyclic rules `0`, `10` and input `01`, the first generated
head is a one at tick 2568, site 2500. The selected empty high is at
tick 262166, site 262071. The tests also exhaust all 1,024 ten-bit
launch rows through depth eight.
