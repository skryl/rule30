# Does the five-phase repeat alarm transfer to eight phases?

[Retry](../../forward_loom/retry/README.md) sends `0110` at sites 4 through 7
on **every empty return** of a restricted five-phase queue. Its
receiver can miss arbitrarily many packets before accepting one.
Two direct ways to reuse that result fail for different reasons.

## Keep the old sender and compare it to the new rules

Use the old 45-bit tapes, eight copies of `10000` followed by either
`01000` or `00001`. Run the eight [Track](../../double_relay_bobbin_track/overview/README.md)
rules on those same raw bits with parameter `1011`. These are
diagnostic tapes. The two-counter compiler uses a different input
format. Keep the original five-phase sender operating with its own
register and schedule. Compare after each group of five raw commands.

| Last five bits | First five-phase packet | Eight-phase length after 230 | First eight-phase empty |
| --- | --- | ---: | ---: |
| `01000` | Never | 79 | 517 |
| `00001` | After 230 commands | 67 | 409 |

The first row misses a halt even if the receiver listens on every
return. The second sends early. Its eventual answer is still correct.
The same input no longer gives the same queue trajectory. The original
sender stores a phase of the five-rule computation in a nine-state
register. It has no independent input carrying occupancy of another
queue. [Swap](../../../Rule30/TrackRetrySwap.lean) checks the exact final commands,
both lengths at 230 and the packet behavior for all returns.


## Read the old packet at the same sites on the new orbit

Take the unmodified blank-tail Queue encoding used in the
[eight-phase proof](../../../Rule30/DoubleRelayBobbinTrackFixed.lean).
Read the four cells in increasing spatial order.

| Ordinary Rule 30 tick | Sites 4 to 7 |
| ---: | --- |
| 0 | `1010` |
| 1 | `0010` |
| 2 | `0110` |

[TrackRetry.tickTwo](../../../Rule30/TrackRetry.lean) proves the hit for
**every payload and every starting tape**, including both fixed
universal interpreters. The dependency cone needs only sites 2 to 9
on the initial row. These come entirely from the fixed first rule
of the table. The theorem `falseAlarm` uses a one-instruction
counter program that increments forever.

This excludes searching for the four cells continuously on this
encoding. Tick 2 lies outside Retry’s original schedule of multiples
of 86,009. Whether a new, self-timed sender can convert eight-phase
halting into a repeated packet on the same orbit remains open.

## Reproduce

```sh
lake build Rule30.TrackRetrySwap
make orbit_fast
python -m unittest discover -s tests -p test_track_retry.py -v
```
