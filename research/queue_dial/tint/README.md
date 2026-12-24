# A stationary endpoint for the queue's scheduled head and stop tests

At ordinary tick 1+2s, an external relay ends at sites **−1 and 0**.
It can deliver the head or report exhaustion at every queue command
on the [literal Rule 30 seed](../bearing/README.md). The endpoint
stays in the same place across commands, programs and inputs.

**The schedule carries essential information.** For any two inputs of
the same length on the same table, the entire packet streams agree.
On the [fixed five-appendant table](../../penta/overview/README.md),
the raw word `00010` empties and `10000` runs forever. No test of the
ungated packet stream can distinguish even this pair. [Result](../../../Rule30/QueueDialTintResult.lean)
proves the obstruction and the exact gated test for compiled CM2
instances. The example uses raw source words. Neither word is assumed
to be a machine compilation.

The relay and gate remain external. The Rule 30 field evolves without
edits. Each relay stage uses a finite amount of state, but the number
of stages can grow without bound. The command gate still uses two
growing width gauges, timing, the initial input and the program. The
packet is a relay output. Finding an intrinsic Rule 30 alarm remains
open, as does universality.

## Marking a moving discrepancy

Use the [Wake comparison](../wake/README.md). Its flag says that all
moving rays tested so far agree with their tick-one values at logical
age s. Each western stage z reads a pair at tick 1+s+z. It receives
the preceding stage's flag, tests the right then left side and passes
its result one stage west on the next ordinary tick.

[Station](../../../Rule30/QueueDialTintStation.lean) shows that the side
where the flag changes from true to false is the unique rightmost
discrepancy in moving coordinates. At age s its rank is the largest j
with 2^j dividing s. The positions move strictly west as j increases.

Let the initial front width be H₀ = 2^r₀ and set M = 2H₀.
[Record](../../../Rule30/QueueDialTintRecord.lean) uses two bits per
western side.

1. At age M enable the side of the first discrepancy and all sides
   farther west. The outgoing comparison flag gives this mask.
2. At each enabled side record whether that side has previously
   sent a discrepancy. The first such event at rank j occurs at
   s = 2^j.

A running count modulo three starts at zero and advances on passing
a side that has already sent a discrepancy. At an enabled discrepancy,
send the incoming residue and a bit recording whether this is the
side's first event. [Color](../../../Rule30/QueueDialTintColor.lean)
proves that every eligible earlier rank contributes exactly once.
The message continues west even after the comparison flag clears.

## What arrives at the stationary sites

The right site of stage z is s−z. Stage z = s therefore covers
−1 and 0 at tick 1+2s. [Wire](../../../Rule30/QueueDialTintWire.lean)
proves that every enabled discrepancy has already been met by then.
For positive ages write

```
s = M · 2^i · (2d+1).
```

If no such nonnegative i and d exist, the endpoint is blank. Otherwise
the packet is exactly **(i mod 3, d = 0)**. Age zero is blank. In
particular the stream depends only on M. This closed form explains
both the usefulness of the timing and the limit of the result.

## Why the command gate works

Let H = H₀ · 8^n at command n. [Read](../../../Rule30/QueueDialTintRead.lean)
gives the following exhaustive cases, with v the remaining word
after removing the first bit. The octal value body(v) is even.

| Current word | Selected age s | Residue | First visit |
|---|---:|---:|---|
| Empty | 2H | 0 | Yes |
| 0 followed by v | 2H · (3 + 4 body(v)) | 0 | No |
| 1 followed by v | 8H · (1 + body(v)) | 2 | Exactly when v is empty |

At a selected age, the packet (0, true) means exhaustion. It also
arrives at setup age M **on every input**, before any command on
a nonempty word. Treating every such packet as a stop would give
false positives.

[Path](../../../Rule30/QueueDialTintPath.lean) selects command dates
from preceding decisions and the [Gauge](../gauge/README.md) rules.
A logical unit costs two ordinary ticks at this endpoint. Use the
initial timing pass to load the word. A low advances ten front
spans and a high advances eight. Multiply the front width by eight
after each deletion. A high calls the current appendant. Each zero
or one appended spends four or six rear spans respectively and
multiplies the rear width by eight. Rotate the finite rule phase.

## Replay

```sh
lake build Rule30.QueueDialTintResult
python3 -m unittest tests.python.queue_dial.test_queue_dial_tint
python3 -m research.queue_dial.tint.queue_dial_tint
```

The packed relay updates both sides of every stage, including the
two latches and modulo-three count. The native runner checks the raw
moving windows at every tick in these examples. The tests check the
entire packet stream against its closed form and the selected dates
against a separate cyclic tag interpreter.

On the one-appendant table `1`, inputs `0` and `1` have the same
stationary stream. The first reads low at tick 193 and reports
exhaustion at 513. The second reads high at 257 and ignores the
packet at 513. On the one-appendant table `0` with input `1`, the
high at 257 leads to a generated low at 1,537 and exhaustion at
4,097.
