# A two-bit cyclic tag counter

Read sites **+5 and +7**, high bit first, at the start of each valid request. They display a value from zero to three. The underlying queue uses one to four ones. The controls are independent of the starting value.

A request is one selected appendant followed by four empty appendants. Each consumes a head bit and appends only on a one. Each source step takes 13,263 ticks, so the counter returns to its two read sites every 66,315 ticks.

| Request | Appendant | From 0 | From 1 | From 2 | From 3 |
| --- | --- | --- | --- | --- | --- |
| Decrement | 1111 | Empty | 0 | 1 | 2 |
| Hold | 01111 | 0 | 1 | 2 | 3 |
| Increment | 101111 | 1 | 2 | 3 | Overflow |

Overflow leaves `01111`. The zero suppresses the next selected write regardless of the request. The four ones then drain and the queue goes empty. Underflow empties it immediately at the end of the decrement request.

For example, alternating increment and decrement gives the repeated values `2 → 3 → 2` from input `111`. The same controls on `1111` produce

```text
1111 → 111101111 → 11101111 → 1101111 → 101111 → 01111 → 1111 → 111 → 11 → 1 → ε
```

The vertical alarm at −749 starts at tick 133,283 in this example. The first missing high is at 133,973. The ordinary execution uses no edits.

## A clock on three inputs, an alarm on the fourth

Repeat any number `n` of holds followed by one increment and one decrement. On inputs zero, one and two the entire trace at −749 is identical and repeats after `66,315 (n + 2)` ticks. Input three first misses a high at tick **66,315 n + 133,973**. The only later differences are the missing highs every 13,263 ticks. The detector is independent of the chosen delay. Longer delays use different preloaded programs.

[Counter arithmetic](../../../Rule30/HiddenTileHollySixteenTenTagQuadDecision.lean) proves that the vertical word appears if and only if some request is illegal. If the first illegal request is number `k` counting from zero, the first empty source step is `5(k + 1)` for underflow and `5(k + 2)` for overflow. [The clock proof](../../../Rule30/HiddenTileHollySixteenTenTagQuadClock.lean) supplies the common exteriors and the exact healthy and failing traces for every delay.

## What is proved

[The instruction chart](../../../Rule30/HiddenTileHollySixteenTenTagQuad.lean) and [the gate](../../../Rule30/HiddenTileHollySixteenTenTagQuadGate.lean) cover all eighteen active cases. [The source refinement](../../../Rule30/HiddenTileHollySixteenTenTagQuadSource.lean) verifies the cyclic tag update on every step. [The physical run](../../../Rule30/HiddenTileHollySixteenTenTagQuadRun.lean) and [raw readout](../../../Rule30/HiddenTileHollySixteenTenTagQuadValue.lean) verify the return and both sites. [The alarm](../../../Rule30/HiddenTileHollySixteenTenTagQuadAlarm.lean) works without a supplied clock. [The script theorem](../../../Rule30/HiddenTileHollySixteenTenTagQuadScript.lean) gives common periodic exteriors for each finite repeating script.

The largest intermediate tape has nine bits. They are constrained by this program. At active requests the six possible tapes have fixed codes. During the four forced pops, the full tape decoder can use the preloaded appendant and the cursor. The alarm itself only needs the one fixed column. Storage is bounded and universality remains open.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_quad --full
python -m research hidden_tile_holly_sixteen_quad --script="=+-" --steps 16 --full
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_quad.py
```
