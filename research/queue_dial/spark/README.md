# One ordinary tick per switch

[Spark](../../../Rule30/QueueDialSparkResult.lean) places an arbitrary even
number of independent switches in front of any compiled two-counter
program. Each high switch adds one ordinary Rule 30 tick to capture.
Every arrival is sound. The listener watches site 73 continuously for
five zeros, including during startup.

The switches are part of the [Track input](../portal/README.md).
The initial row contains the literal table and that entire input.
The selected generated head is 1 exactly when the number of high
switches is odd. In that case the queue drains and the listener fires.
Otherwise the queue resumes the original computation and the listener
remains quiet forever, even if the resumed program later halts.

## Giving a deep tap a fast response

Let k be the generated rank, P the base period and H = P · 2^(k+1).
Use coordinates moving one cell right per tick. In these coordinates
a site changes when at least one of its next two eastern neighbors
is high. The rightmost difference after H ticks of the original
clock is at some i, with more than k blank cells before the table.

[Pick](../../../Rule30/QueueDialSparkPick.lean) tries three initial modifications.
Set a high at i+1, at i+2, or at both. There is always a choice
leaving the rightmost difference at i or i+1, with an initially
low tap and a high one or two cells east of it. The choice uses
finite evolution of the reference field and can be expensive.

The key [identity](../../../Rule30/QueueDialSparkSquare.lean) is that the XOR
of the four values at i, including the unchanged run, vanishes at every
even tick. Toggling a single site preserves its difference on its
right-moving ray. The two pairwise differences at i therefore have
opposite changes on each successive tick. If toggling i+2 moves
the tap east to i+1 we can use that tap. In the remaining case all
three changes preserve every more eastern site after H ticks.
The unchanged value at i is high then, so the identity forces
at least one modified run to be high there too.

The installed tap starts low. The eastern high stays high until
disturbances can cross the blank corridor. The [train theorem](../../../Rule30/QueueDialSparkBeat.lean)
extends the resulting alternating trace to all half-turns.

```
tap(mH + t) = (m + t) mod 2      whenever 2t + 2 ≤ k
```

The theorem holds for every natural m. It applies to the literal
[mounted seed](../../../Rule30/QueueDialSparkMount.lean) on ordinary ticks.

## Which bit reaches the station

Write S for twice the Portal size bound, B for the live tape code
and w for the number of high switches. The [moving runner](../../../Rule30/QueueDialSparkRun.lean)
starts after one half-turn plus its input age. During the same command
the ray meets two contacts.

```
generated head    H (B + 4 + 2Sk)
capture           H (1 + 2S(k+1)) + w
```

The first contact lies exactly P · 2^k ticks after launch. Both
physical readings are the complement of the logical head.
[Window](../../../Rule30/QueueDialSparkWindow.lean) proves that replacing
the first cell transmits the replacement value to capture for every
row agreeing strictly east of the first cell. [Gate](../../../Rule30/QueueDialSparkGate.lean)
proves the corresponding forced stationary verdict for either
replacement at capture. These are diagnostic comparisons. Ordinary
execution makes neither intervention.

For a fixed program, state, stride and switch width, P, H and the
large multiple before w are shared across all inputs. The single
appointment still depends on w. In fact its parity already reveals
the answer. Tuning the reference and building the western adapter
are input-dependent. This gives no self-timed alarm for arbitrary
later halts.

## Independent checks

Run `python3 -m research queue_dial_spark` and
`python3 -m unittest discover -s tests -p test_queue_dial_spark.py`.
All sixteen four-switch inputs in the small source example reach rank
9584 with thirteen different generated contact dates. The source replay
uses integer arithmetic for the dates. Separate reduced physical rows
use a period-one reference without a Track header. AVX-512 replay gives
silence, an arrival ending at tick 65893, and silence at capture ticks
384, 385 and 386 respectively. The finite tuner tests cover all four
branches, including movement of the tap.
