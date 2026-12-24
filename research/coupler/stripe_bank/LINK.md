# From a literal program to a growing clock

A single Rule 30 row compares two counts, executes a finite list of
[literal instructions](PIN.md), and sends the last result into a
[chosen register](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md).
From that point on, a neighbouring cell reads the live bit at every
tick. A later operation updates a second register. Its new value and
the other live register can both affect the **same** third write.

## A small execution

Use the instruction `11` to negate the comparison. A pair in increasing
site order gives the target bit first and the control bit second.
The machine adds a final `01` to copy the result. Load the answer at
ray 118 and an independent bit Q at ray 30. In the following table
a ray numbered j means physical site j−t at tick t.

| Tick | Observation |
|---:|---|
| 383 | First high on the comparison signal at site −264 |
| 384 | Negation at site −266 |
| 386 | Copy at site −268, exactly ray 118 |
| 2,033 | The lower register controls a write to ray 118 |
| 2,034 | Both current bits A and B are available, at rays 30 and 118 |
| 432,549 | A common later operation uses both A and B |
| 432,550 | Ray 214124 holds the new bit |

Here are the four [native replays](coupler_stripe_bank_link.py).
Each starts at tick zero. No later bits are injected.

| Q | Counts | Answer at 386 | A B at 2034 | Write control | Ray 214124 before → after |
|---|---|---|---|---|---|
| 0 | 0, 1 | 0 | 0 0 | 0 | 0 → 0 |
| 0 | 1, 0 | 1 | 0 1 | 1 | 0 → 1 |
| 1 | 0, 1 | 0 | 1 0 | 1 | 1 → 0 |
| 1 | 1, 0 | 1 | 1 1 | 0 | 0 → 0 |

The numerical third address, date and XOR truth table are finite
observations. The general theorem proves joint dependence and
recurrence at a shared address beyond 118.

## What the encoder uses

For a register width w the general spacing exponent d is w. A shorter
return of the idle word also suffices when verified. Here w = 6 and
d = 6. The comparison uses addresses a+1 and b+1. The two packets may
coincide, so the [eastern preparation](../../../Rule30/CouplerStripeBankFeed.lean)
uses the fifteen-step light cone, including on equal inputs.

The first instruction executes at T = 6 × 2^d × (min(a,b)+1).
The remaining instructions take D = (w−2)/2 ticks. The western
preparation uses T+D, the chosen rank, the lower bits and the
boundary of an *idle* copy of the literal program, with both count
packets absent. The actual program meets that boundary at its last
write. Swapping the counts leaves the entire western part identical,
even when it reverses every gate output. The western background is
fixed with period 28. The eastern background is blank.

## What Lean proves

* [Port](../../../Rule30/CouplerStripeBankLinkPort.lean) and
  [Output](../../../Rule30/CouplerStripeBankLinkOutput.lean) prove that
  every earlier pair seen by the receiver equals the idle trace.
  At transfer the pair consists of the last result and a high bit.
* [Mount](../../../Rule30/CouplerStripeBankLinkMount.lean) and
  [Program](../../../Rule30/CouplerStripeBankLinkProgram.lean) place the
  register on fixed backgrounds. `common` compares any two inputs
  with the same minimum.
* [View](../../../Rule30/CouplerStripeBankLinkView.lean) and
  [Stage](../../../Rule30/CouplerStripeBankLinkStage.lean) check the
  comparison signal, all earlier idle boundaries, every instruction
  and its whole unread suffix on that same orbit.
* [Clock](../../../Rule30/CouplerStripeBankLinkClock.lean) proves that
  the lower bits have their requested values at transfer, and that
  later gates exist beyond any fixed address or date. At rank zero
  ray 118 receives a decision on a common schedule every eight ticks.
  [Opposite](../../../Rule30/CouplerStripeBankLinkOpposite.lean) shows
  that swapping unequal counts reverses every selected decision
  whenever the literal controls are all high.
* [Cascade](../../../Rule30/CouplerStripeBankLinkCascade.lean) joins
  the program to the [two-register relay](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankRelay.md).
  For any selected first write covered by the relay, all four
  post-write pairs occur across four inputs. Both bits matter to one
  recurring decision.
* [Example](../../../Rule30/CouplerStripeBankLinkExample.lean) checks
  a longer program with the short exponent 13 instead of 38. It
  copies the comparison, negates it, and copies the negation into
  the clock.

The western encoder still needs the minimum count for timing. The
program is finite, and lower rays in this clock receive no feedback
from higher ones. The proof does not establish indefinite chaining
of independently chosen operations, a general memory controller or
universality.

## Reproduce

```sh
lake build Rule30.CouplerStripeBankLinkCascade Rule30.CouplerStripeBankLinkExample
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_link
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_link
```

The [replay tests](../../../tests/python/coupler/test_coupler_stripe_bank_link.py)
include scalar checks and both count orders. The finite runner limits
the western preparation and packet extent and locates ranks zero and
one. The theorem has no such bounds.
