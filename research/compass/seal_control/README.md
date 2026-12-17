# Can the two edges certify computation by themselves?

The [single-row reader](../seal/README.md) extracts two absolute
edge positions and one raw signal bit. It works for every marked
cyclic tag program and every input. How much of this success comes
from the computation between the edges?

**The same reader accepts exactly the same commands and marks
at exactly the same ticks on a solid expanding interval over a
stationary stripe.** This control experiment removes the growing
queue and even the Rule 30 update. It exposes the role of the
unbounded history check.

## What the gate says at every tick

Let s be the initial Bell index. At elapsed time t the three
measurements are

* The leftmost one is at L = −64s − 2 − t.
* The last disagreement with the cell 143 sites farther right is
  at R = 6 + t.
* The bit at R + 3 is entry (32s + t) modulo 13 of the word
  `1001011010010`, numbered from zero.

The first two numbers recover both s and t. The third is a periodic
function of these numbers. The actual Rule 30 gate still computes
the marked conjunction at recognized starts. Its entire raw trace
comes from the repeating right exterior. It is independent of the
changing cells below it.

## A control experiment

Prepare two binary tracks. Track A is a solid block of ones from
−64s − 2 through 6, with zero elsewhere. Track B is zero below
site 6. From site 6 on, site i holds entry (32s + i − 9) modulo
13 of the word above. This is a rotation of the same stripe for
every input. It takes at most thirteen extra sites in the patch
to present the same fixed right background.

On each tick replace each A bit by the OR of itself and its two
neighbors. This is elementary Rule 254. Each B bit stays where
it was. The visible binary row is the following fixed local
projection.

| A here | A to the right | Visible bit |
| ---: | ---: | --- |
| 0 | Either | B here |
| 1 | 1 | 1 |
| 1 | 0 | Complement of B here |

The block expands one cell in each direction. At the right end,
complementing B guarantees a mismatch with the cell 143 sites
farther right, since 143 is a multiple of 13. Beyond this site
the stripe repeats perfectly. Three sites beyond the end the
static bit equals Bell's raw signal.

The rows are different inside the interval. All three measurements
agree. Apply the same predicate, with no modification to the reader.
The equivalence follows for every tick, including ticks between
commands and every nonhalting execution.

## Consequence

The [Seal](../seal/README.md) equivalence is a theorem about an
unbounded external test. The test extracts and verifies a candidate
computation from a pair of numbers. These measurements cannot show
that Rule 30 itself does the verification. This argument is specific
to Seal. It does not apply to [lower-strip probes](../../compass_bell/duet/README.md),
the [stationary contact](../../compass_queue/station/README.md), or all possible
Rule 30 encodings.

[Gate period](../../../Rule30/CompassSealClock.lean) ·
[Two-track experiment](../../../Rule30/CompassSealFlood.lean) ·
[Identical answers](../../../Rule30/CompassSealControl.lean) ·
[Replay](compass_seal_control.py)

The tests compare complete observations for 43 ticks at all 13
starting phases, as well as a fully packed empty input. The large
four-entry dates use the proved edge and period reductions.

```sh
lake build Rule30.CompassSealControl
python3 -m unittest discover -s tests -p test_compass_seal_control.py
```
