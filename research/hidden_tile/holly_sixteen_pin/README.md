# Suppressing a live cyclic tag write with one bit

The [three-appendant tag machine](../holly_sixteen_tag/README.md) repeatedly writes `011` on the two recurrent tapes `011` and `1011`. Toggling one physical cell during a write suppresses exactly the new three bits in either case. Any old bit that survives the pop stays on the queue.

This is an **external diagnostic**. The ordinary machine performs its reads, writes and alarm signaling on its own. This test deliberately changes one cell to establish a causal role for the live write. No on-machine instruction to inject the change is assumed.

## The two cases

Take either recurrent input. After any number `n` of complete laps, toggle site +104 at tick `39,789 n + 39,550`. This is 239 ticks before the next register return. Every other cell is unchanged, and subsequent evolution uses ordinary Rule 30.

| Input | Tape before write | Value at +104 | Ordinary result | Edited result | First missing high at −749 |
| --- | --- | --- | --- | --- | --- |
| 011 | 1 | 0 → 1 | 011 | ε | 39,789 n + 41,132 |
| 1011 | 11 | 1 → 0 | 1011 | 1 | 39,789 n + 54,395 |

The same site shows whether an old one would survive the pop. Its value differs between the two contexts. After the toggle the machine still preserves that older bit when present. The missing write makes the first tape empty immediately. The second tape retains a one, which gets consumed on the next step. Its alarm therefore starts exactly 13,263 ticks later.

Lean proves that the changed and original sensor traces differ only at the indicated first high and every 13,263 ticks thereafter. The unclocked 4,096-tick vertical word starts 690 ticks before each missing high. This statement covers every possible start time, including windows crossing the intervention. The experiment concerns these two recurring active writes. It does not establish that the same edit would preserve an empty queue or a zero-headed tape.

## Verification

[The one-cell equivalence](../../../Rule30/HiddenTileHollySixteenTenTagPin.lean) uses a short alternate prefix one tick earlier to simplify the proof. The two rows then differ at exactly one site. [The finite route](../../../Rule30/HiddenTileHollySixteenTenTagPinChart.lean) and [the landing proof](../../../Rule30/HiddenTileHollySixteenTenTagSuppress.lean) certify both tails and restore the original western continuation. [The trace proof](../../../Rule30/HiddenTileHollySixteenTenTagFault.lean) handles arbitrarily many laps and all future ticks.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_pin
python -m research hidden_tile_holly_sixteen_pin --lap 1
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_pin.py
```

The replay runs each initial row twice. One copy is untouched. The other receives just the specified single-site edit. It checks all tape slots, occupancy flags, returning register values and every sensor tick on the chosen horizon.
