# Two reads per command, including startup

Keep the unchanged [Queue row](../../compass_queue/overview/README.md) and the
[predetermined Rail path](../retry_rail/README.md).
The observer now uses **exactly two raw bits per command from the
first command on**. It gets no input length, original data, comparison
bit or advice about which command will consume the last input symbol.
Both appointments are selected before the first reading of each pair.
[The order proof](../../../Rule30/DoubleRelayBobbinTrackRetryRailDouble.lean)
applies to every possible prior register value.

For the fixed universal eight-rule table,
[Double.fixed](../../../Rule30/DoubleRelayBobbinTrackRetryRailDoubleAlarm.lean)
gives a positive report after any requested cutoff iff the encoded
two-counter program halts. The test uses an external clock, known
program, moving observation site and unbounded arithmetic. During
startup one integer can encode all pending appends. No feedback into
Rule 30 or realization of those calculations by a finite detector is
proved here.

## Reuse the pair at the unknown boundary

Set j = 3n on command n. The ranks are i = j+1 and j+2. As in Rail,
the physical reading is at site t−k where k = −q.tap(i) and

    t = G(k) + r · P · 2^k + (E mod (P · 2^(i+1))).

The clock uses G(k) = P · 2^((L+2)k) with L the maximum appendant
length and P the Queue panel period. Each rank may independently use
any retry from 0 through 2^((L+1)k). Reports may be checked on any
cofinal schedule provided each pair still gets through.

While the input length is unknown, let B and e be the existing
[base and extension registers](../retry_sparse/README.md).
Every appended contribution to e is even. For an actual input of
length m the nominal opening is B + P · 2^(3m) · e. The tentative
opening B excludes appended data. The candidate opening in case m = n
is B + P · 2^j · e. Set the two appointments as follows.

| Rank i | Half-period count u | E |
|---|---|---|
| j+1 | e/2 | B + P · 2^i · u + P · 2^j |
| j+2 | e/4 if 4 divides e, otherwise 0 | B + P · 2^i · u + 3P · 2^j |

XOR each measured bit with the parity of its count u. These adjusted
bits give the tentative answer about the remaining original input.
A leading zero means high. A pair of 10 means low and 11 means empty.
When the tentative input is nonempty this gives the true current head.

When the tentative answer is empty, the observer has just discovered
m = n. Use the **same two bits in raw form** with the same decoder.
If e is divisible by four, both appointments used the candidate
opening. In the remaining case the first count is odd, so a tentative
11 came from a raw leading zero, already certifying high. No second
phase on either ray is needed. All subsequent commands use the
actual nominal opening in place of B and both counts zero.
[Double.reuse and Double.online](../../../Rule30/DoubleRelayBobbinTrackRetryRailDoubleRun.lean)
prove this procedure for all words and programs, including empty inputs.

## Physical checks

Starting with the first generated command, the unadjusted first
bit directly tests whether the head is high. Every bit used to
resolve the generated decision was emitted earlier in the same run
on the observed ray. At the boundary that includes the late bit
whenever the first bit is high. On all later commands it includes
both bits. [Double.received and Double.documented](../../../Rule30/DoubleRelayBobbinTrackRetryRailDoubleRead.lean)
give the exact flight distance, emission time, raw value and effect
of a one-cell edit. Double.high and Double.low give the changed verdict
strictly past the boundary, where an edit cannot change the earlier
width decision.

For the one-rule program appending 0 and input 1, use retry zero.
The measured pairs are 00, 10, 11, decoding as high, generated low,
empty. The last high originates at tick 15936, site 15899 and is
observed at t = 2^117 + 15936, site t−37. Clearing it at emission
changes the final answer to low with the first two pairs intact.

```sh
lake build Rule30.DoubleRelayBobbinTrackRetryRailDoubleAlarm
python3 -m research double_relay_bobbin_track_retry_rail_double
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_retry_rail_double.py
```

[The replay](double_relay_bobbin_track_retry_rail_double.py) uses
the Rail implementation of exact cycle reduction after checking
the return of the whole retained row. [The tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_retry_rail_double.py)
also run direct evolution to the emissions, replay an ordered
measurement log with no row access, and check the raw edit.
