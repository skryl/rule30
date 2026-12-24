# Six command cells for the fixed interpreter

The [balanced return](TWIN_GATED_BUNDLE_CHAIN_BALANCED_ROUTE.md)
works without counting out a unary opcode. At every visit, six
individual Rule 30 cells serve as separate outputs. Exactly one
goes low. The stop output has a fixed displacement from the first
gate low. Each of the other five enables its own fixed path to the
payment. An output remains correct even if every other output is
ignored.

## What the guard computes

Let `w` be the physical punch position in the opcode slot. It is
zero for stop and `a+1` for a line with multiplier `a`.
For any candidate `c < G`, examine the slot after `G+1+c` records.
At this point the rear is `max(w−c,0)` and the front has gained
`max(w,c)+1` since the slot began.

Probe the same 195-ray guard used by the payment reader. Count
`c+2` pulses past the initial front. The input history and adjacent
outputs are then determined as follows.

| Condition | Input at the guard | Near | Far |
|---|---|---:|---:|
| `w ≤ c` | Zero-rear marker | 1 | 0 |
| `w = c+1` | Positive-rear marker | 0 | 1 |
| `w > c+1` | Ordinary pulse | 1 | 1 |

The near site reports exact equality directly. Even after the
rear has emptied, all later candidates report high. The far site
at `c=0` reports low exactly on a stop instruction.

In elapsed ticks and ray displacement from the first gate low,
the stop wire is `(15990G+15675, 23483G+22931)`. The multiplier
wire for `c` is `(15990G+14865c+15675, 23483G+21796c+22930)`.
The two-counter compiler has only five possible multipliers.
For the 719-label program these are 1,438, 2,157, 4,314, 8,628
and 12,942. Each has a fixed wire regardless of program input.

[Guard comparison](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedSwitch.lean) ·
[Individual sites](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLane.lean) ·
[Six paths](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedWire.lean) ·
[Return equivalence](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedCable.lean) ·
[Fixed interpreter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedSwitchLoop.lean)

The paired payment scan and four meetings still run outside
the automaton. The stop cell is exact **relative to a selected
visit**. The proof provides no way to recognize those visits by
a bounded local pattern alone.

## Replay

An AVX-512 replay of a one-label counter table samples all six
wires for that table. The decrement-Y table uses six residues
and width 31. Only the multiplier-2 wire goes low on input zero.
Two smaller payment rows check the complete contact path and
next alarm against the same original evolutions. The 360
arithmetic route cases and tests of the fixed-panel layout do
not materialize the full interpreter period.

```sh
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_balanced_switch.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_balanced_switch
```
