# Five ticks from a Duet pin to a Flare signal

One literal bit at a Duet output can launch a westbound wave
or install a permanent shield. **Every cell to its east is free.**
The conversion works on any output that leaves the prepared
western continuation intact. No gate reads or edits the orbit
after initialization.

The first application compares two arbitrary equal-length strings.
The circuit occupies linear width beyond the receiver spacing.
Its output reaches the same Flare family used by the
[generated-head crossing](../surge/README.md). Any moving queue
program and literal input tape can share the row.

## A local port

At the contact tick, place a bit b at j and ten fixed bits at
j−10 through j−1. From left to right these are `1110000110`,
or 391 with the leftmost bit least significant. A fixed
[preimage](../../../Rule30/QueueDialLeadPort.lean) prepares the lower
half-line independently of b.

Five ticks later sites j−9 through j−6 are zero on both branches.
Here are the complete possible profiles, including arbitrary
eastern continuations.

| b | First site | Width | Words | Consequence |
| --- | ---: | ---: | --- | --- |
| 0 | j−9 | 9 | 176, 432 | Immediate permanent shield |
| 1 | j−7 | 10 | 24, 152, 280, 536, 664, 920 | Westbound wave |

The [profile check](../../../Rule30/QueueDialLeadStrip.lean) covers all
128 assignments to the seven additional bits. On a high, the
[wave table](../../../Rule30/QueueDialLeadWave.lean) collapses every
possibility to the ten-bit word 320 at j−19 after 28 total ticks.
On a low, the western field remains periodic forever.
Toggling only j at the contact reverses the two outcomes.

## Arbitrary string comparison

Let N be the common width. The [literal comparison](../../../Rule30/QueueDialLeadCompare.lean)
uses XOR, majority and XOR for each pair of bits. The first input
pin starts at j+29N and the last output occurs at j after 33N ticks.
The final bit is 1 exactly on agreement.

With nonnegative settings n and h, set

    S = 143n
    k = 4N + 1 + S + h
    j = 80 + 286k
    T = S + 33N
    D = T + 149 + 572k

Setting n=h=0 gives a direct width-linear comparison. Optional delay
S leaves room for earlier physical computation. The [layout](../../../Rule30/QueueDialLeadResult.lean)
installs the comparison to the west of any supplied program and
tape via [Seal](../seal/README.md). The program and tape are
literal at tick zero. No test for equality enters the installation.

Monitor site 2 for two consecutive zeros at every tick. On equal
strings the first occurrence ends at D. On unequal strings it
never occurs. On a separate diagnostic copy, flip site j at tick
T. Every equal input then stays permanently quiet, while each
unequal input first reports at D. The [clock](../../../Rule30/QueueDialLeadClock.lean)
and [decision proof](../../../Rule30/QueueDialLeadDecision.lean) cover
initialization, the transition and the full return.

The comparison reads the literal input pins. Identifying a source
event with this signal requires a further argument about the chosen
program, encoding and moving clock.

## Verification

    lake build Rule30.QueueDialLeadResult
    python3 -m research queue_dial_lead
    python3 -m unittest discover -s tests -p test_queue_dial_lead.py

The replay reconstructs the exact port and complete circuit. Tests
cover every pair through width two. AVX-512 also verified both
branches with a 143-tick delay and different literal eastern tapes.
The first natural or edited report in those examples ended at
87302. The replay checks through D+33. Infinite silence is a Lean
result.
