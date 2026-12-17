# A single stationary column detects four generated reads

Observe just site **−30** on every Rule 30 tick from initialization.
Keep the most recent 116 bits, with the oldest bit in the low position.
Report as soon as this word appears.

```
0xc1fbf13c39482254520a905482a41
```

This is the same temporal word for all four restricted cyclic tag
families below. The [streaming monitor](coupler_vertical.py) receives
only one bit per tick. It uses no program data, tape address, phase,
or deadline. It never changes the automaton.

| Family | Launch row T | First end of the word on the terminating branch |
|---|---|---|
| [Generated](../../queue_veto/generated/README.md) | Date of the generated read | T + 206 |
| [Loop](../../copper/loop/README.md) | Date of the generated read | T + 206 |
| [Equal](../../copper/equal/README.md) | One tick after the reserved read | T + 206 |
| [Duo](../../../Rule30/CopperDuoEncode.lean) | Common read of two contacts | T + 206 |

The [Loop and Equal theorems](../../../Rule30/CouplerVerticalCopper.lean),
the [Generated theorem](../../../Rule30/CouplerVerticalGenerated.lean),
and the [Duo theorem](../../../Rule30/CouplerVerticalDuo.lean) prove that the word ever appears **if and only if** the source queue
eventually empties on each family. These are exactly the same
ordinary initial rows as for the 187-site spatial detector.

## Why no earlier occurrence is possible

The launch row T is used to prove correctness. The receiver does
not know T. If active, a packet reaches station zero at T+72.
The [packet proof](../../../Rule30/CouplerVerticalPulse.lean) and its
[finite certificate](../../../Rule30/CouplerVerticalTable.lean) fix the next
135 readings at −30, starting on that tick. The last 116 are the
word above. On a silent row the station retains a period-13 background.

To rule out every earlier report, suppose a candidate word starts
at tick s. Three parts of that word suffice.

* Its first bit is high. This excludes the blank approach and gives
  the reference enough time to settle before the next test.
* Ticks s+39 through s+52 must read `10000010010100`. Its first
  and last bits differ 13 ticks apart, excluding a period-13 trace.
  Up to T−62 the observed site follows one of 42 translated reference
  positions once the blank edge passes. Positions at or west of
  the reference station are periodic. The other ten sites cannot
  produce this segment under **any** allowed continuation, by a
  [finite check](../../../Rule30/CouplerVerticalTest.lean) and its
  [soundness proof](../../../Rule30/CouplerVerticalSensor.lean).
  Thus [T ≤ s+113](../../../Rule30/CouplerVerticalPrior.lean).
* Ticks s+114 and s+115 are both high. The post-launch background
  at −30 has no adjacent highs. It is intact through at least T+142
  on the terminating branch, and forever on the other branch.

If s+39 is before T, the two high bits would land inside the intact
background. Otherwise the 14-bit segment begins at or after T.
For any candidate earlier than s = T+91 that segment would end
by T+142. This proves the [first date and infinite silence](../../../Rule30/CouplerVertical.lean)
without any skipped ticks.

Changing the tap on a [separate diagnostic copy](../../../Rule30/CouplerVerticalVeto.lean)
excludes the word through T+238, even retaining the receiver's earlier
history. These vetoes use one edited cell. The ordinary source
branches run without edits or interruptions.

In Duo the inputs are separate. The head value is at 31 and the
complement of the second bit is at 29. The same receiver word
identifies NAND on the four ordinary branches. On diagnostic
copies, replacing those two bits at T gives the new NAND result
for [all sixteen original and replacement pairs](../../../Rule30/CouplerVerticalNand.lean).
This comparison retains the entire earlier one-column history.

## Remaining limitation

Loop, Equal and Duo allow arbitrarily many real writes before the tested
read. Their input families remain restricted and the encoder reserves
the launch opportunity at a predictable command. A general cyclic tag
run still needs a sender that can react at an unknown command.

```sh
lake build Rule30.CouplerVerticalNand
python3 -m unittest discover -s tests -p 'test_coupler_vertical*.py'
```

The Python and native tests replay the anchor and finite packet
and contact regions. The full-length return and all-time exclusions
are proved in Lean.
