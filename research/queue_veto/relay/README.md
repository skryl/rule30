# Exact preparation width for the two-control relay

The [two-control relay](../../../Rule30/MovingLinkRelay.lean) needs exactly
**115 initial eastern cells** to preserve all three outcomes against
every eastern continuation. This bound is for the specified words,
station and timing. Other encodings can have different bounds.

Start at phase 3 of the Canal medium through station `d`. At `d+1`
place the low bits of `0xbdeb5e8faf8a94b3e9b253d17ce74a` in order.
Choose the cells at `d+28` and `d+93` independently. Monitor `01`
at `d,d+1` continuously.

| Early cell | Late cell | First report | Sufficient cells east of d |
| --- | --- | --- | --- |
| 1 | Either | 112 | 48 |
| 0 | 1 | 294 | 115 |
| 0 | 0 | Never | 106 |

In each reporting case the 16-bit packet `0xadb` arrives on the same
tick, then reaches each further station to the west after another
129 ticks. On the quiet branch the new station at `d+41` enters a
closed set at tick 187. Every western station remains quiet forever.

On the late route the new station is in phase 3 at tick 53, with
56 fixed eastern cells. Its last marker bit at `d+72` is low. The
packet launches there at tick 165. In a separate diagnostic, raising
only that marker bit at 53 suppresses the launch and the new station
enters a closed set at tick 161. The three ordinary routes have no
intervention.

## Why 114 fails

The zero-tailed word `0x41eb5e9faf8a94b3e9b253d17ce74a` agrees with
the late route through `d+114`. At tick 165 the new station has
`0xdedb` in place of `0xadb`. More importantly, there is **no**
`01` report at the original station through tick 294. This also
defeats an observer that ignores the rest of the packet.

The [threshold theorem](../../../Rule30/QueueVetoThreshold.lean) proves the
exact bound on the first report. The [packet theorem](../../../Rule30/QueueVetoRelay.lean)
does the same for the intermediate packet. The [route proofs](../../../Rule30/QueueVetoSharp.lean)
include the infinite quiet branch and diagnostic veto. A sequence
of clipped prefixes checks both values of every next unknown bit in
Lean. The independent replay compares stationary windows with several
different eastern tails.

```sh
lake build Rule30.QueueVetoThreshold
python3 -m unittest discover -s tests -p 'test_queue_veto_relay.py'
```

This frees cells east of the relay for other uses. A further stage still
needs to regenerate a suitable marker and payload from the actual evolving
configuration for unboundedly many decisions.
