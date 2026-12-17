# The first low propagates west at two sites per five ticks

Begin with the [eight-tick gate](../beat/README.md) at any anchor `a`.
Only the initial half-row through `a+2` is prescribed. These laws hold
for all eastern continuations and any first low round `k`.

| Site | First event | Tick |
|---|---|---|
| `a+3` | Low on the eight-tick clock | `8k` |
| `a−1` | Consecutive zeros | `8k+8` |
| `a−10m−1` | Consecutive zeros | `8k+25m+8` |
| `a−80n+3` | Low on the original clock | `8k+200n` |

Every receiver watches one fixed site on every tick. Any receiver
report implies a sampled low at the original control. Every receiver
stays quiet for the entire pure clock orbit.

A low regenerates the same low interface 10 sites west in 25 ticks.
A strip of six sites starting at `a−floor(2t/5)` covers one transfer.
When it stays in place the next exterior bit may be either value.
When it moves left all required new western cells are known. The proof
tracks the untouched western half and the admissible six-site words.

On a separate diagnostic trajectory, raising the first sampled low
suppresses each report through seven ticks after its expected arrival.
Forcing a low after any number of successful rounds gives exactly
the indicated first report everywhere.

## A late report has an earlier eastern cause

The [eastward alignment proof](../../general/beat_reach/README.md) supplies a second gate
ten sites east after 15 ticks if nine checks passed. A round trip
of 15 ticks east and 25 west consumes exactly five sampling rounds.
For any `m` with `5m+4 ≤ k`, the first departure from the clock at
`a+10m−1` after time `15m` is a pair ending at tick `8k+8−25m`. The
upstream sampled low precedes it by eight ticks. The correspondence
works in both directions under the same quiet-prefix condition.

A disagreement with the clock at tick `t ≥ 15m` anywhere through
`a+10m+1` guarantees a report by `max(40m+32, t+25m+8)`. Through
`a+10m−1` the bound tightens to `max(40m+32, t+25m)`.

## Prepared delays and the open step

Changing only the initial clock cell at `a+80n+3` produces the first
pair at `a−1` at tick `200n+8`. This delay encodes distance. A running
source with a first low exactly on cyclic tag exhaustion remains open.

For example, change the clock bit at offset 513 from anchor 1.
Native replay finds the first pair at site 0 ending at tick 1,312.
Thirty-one upstream stations have exact earlier departures, down to
site 310 at tick 537. Site −110 receives the first pair at tick 1,587.

## Verification

| Lean module | Result |
|---|---|
| [CouplerBeatCarriage](../../../Rule30/CouplerBeatCarriage.lean) | Six-site strip |
| [CouplerBeatTravel](../../../Rule30/CouplerBeatTravel.lean) | Exact arrival |
| [CouplerBeatWire](../../../Rule30/CouplerBeatWire.lean) | All receivers and converse |
| [CouplerBeatWireVeto](../../../Rule30/CouplerBeatWireVeto.lean) | Single-site diagnostics |
| [CouplerBeatWirePin](../../../Rule30/CouplerBeatWirePin.lean) | Arbitrary initial distance |
| [CouplerBeatTurn](../../../Rule30/CouplerBeatTurn.lean) | Round-trip timing |
| [CouplerBeatResponse](../../../Rule30/CouplerBeatResponse.lean) | Sharp transit and upstream equivalence |

`coupler_beat_wire.py` independently regenerates the strip and checks
the timing and diagnostic laws with the ordinary orbit runner.

```sh
lake build Rule30.CouplerBeatWirePin Rule30.CouplerBeatResponse
python3 -m unittest discover -s tests -p 'test_coupler_beat_wire.py'
```
