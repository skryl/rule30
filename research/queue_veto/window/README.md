# A common alarm window for distinct Siren launches

The fixed marked source table is **(ε, 1000, 0, 0001)** with rule
zero marked. Each binary label w of length n controls literal input
tiles. The source reaches the mark exactly when w has even parity.
A Rule 30 observer watching **01 at sites 0 and 1** has that same
eventual answer. Watching loss of the 13-tick recurrence at site zero
also works. Both detectors are passive.

All 2ⁿ labels have **different physical launch dates** for the
generated decision command, including labels with the same answer.
The patch constructor needs none of those dates. One common scheduled
scan per width covers every label. The available alignment offsets
include every integer from zero through 2^(16(n+1)).

This restricted family still uses a width-dependent schedule and a
second set of literal input pins feeding a parity circuit. It does
not provide a detector for arbitrary Siren commands.

## Source and physical schedule

* [First sweep](../../../Rule30/QueueVetoWindowProgram.lean). Each label bit
  controls a pair of tiles. A complementary sequence balances their
  combined production. After one sweep a generated one is at phase
  1 or 3. A separate section preserves the input in the next tape.
* [Second sweep](../../../Rule30/QueueVetoWindowSiren.lean). The generated
  one writes 1000 or 0001. In the first case the new high head
  hits rule zero and Siren emits 0110. In the second case the
  eventual tape is a nonempty cycle of 0001 records. The third
  pass begins at compiled command J = 512n + 112.
* [Timing](../../../Rule30/QueueVetoWindowDates.lean). Write S = 2^(16(n+1)),
  U = 2^(42+J) and R = U (1 + 4(S+1+k)). The scan starts at
  R − (9n+10), after the launch at J. The tape still contains
  every input bit. Its bijective binary value determines that
  launch date injectively. The actual age offset at command zero
  is a decoded property of the input. The installer does not compute
  it. The first sweep includes [2n+3 explicit writes](../../../Rule30/QueueVetoWindowCount.lean)
  on every label.
* [Timing inside a command](../../../Rule30/QueueVetoWindowTime.lean). At
  k ≤ S on a marked input, R + 4U + 2 + 72 is strictly earlier than
  command J+1. Thus the entire scan, crossing and local launch fit
  inside the true marked command. Negative commands may finish
  earlier. The alarm equivalence holds for every k ≥ 0.
* [Construction](../../../Rule30/QueueVetoWindowCircuit.lean). Starting from
  the fixed header, the initializer installs a chain of XOR selectors
  with the individual literal pins, a blank corridor and an OR
  receiver by inverse drives. Each selector takes nine ticks.
  [Encoding](../../../Rule30/QueueVetoWindowEncode.lean) proves finite patches
  on the same periodic exteriors, with common endpoints per width and
  alignment. The queue runs on this very same orbit.
* [Physical data cell](../../../Rule30/QueueVetoWindowHead.lean). The raw
  tap of rank J+1 is low on a logical high head and high on a logical
  low head. Its moving coordinate lies within the corridor. A pulse
  pair computed by the selectors reaches that coordinate with the
  same raw value. The stationary report on positive inputs occurs
  first at D + 72 + 129(D+1), with D = R + 4U + 2. The negative
  branch is [silent forever](../../../Rule30/QueueVetoWindowStation.lean).

## What the counterfactuals establish

[Flipping one physical cell at launch](../../../Rule30/QueueVetoWindowEdit.lean)
eliminates every parse with the former head bit and changes the
later crossing. Separately, [flipping the crossing cell](../../../Rule30/QueueVetoWindowVeto.lean)
silences the alarm forever, because the low-active launch requires
both leading cells low. These are different diagnostic trajectories.
The earlier flip can disturb the preparation. No implication from
that earlier flip alone to permanent silence is claimed. The normal
construction makes no changes after initialization.

## Reproduction

```sh
lake build Rule30.QueueVetoWindowResult
python3 -m unittest discover -s tests -p test_queue_veto_window.py
python3 -m research queue_veto_window 101
```

The [summary proofs](../../../Rule30/QueueVetoWindowResult.lean) cover every
finite width and all time. The Python checks independently run exact
source commands, then replay a shorter Rule 30 route with the actual
72-bit header. The latter substitutes shorter preparation and flight
delays. Only the mathematical proofs cover the full physical dates.
