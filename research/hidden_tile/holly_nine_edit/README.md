# A one-cell cause of oscillator failure

[Seven](../holly_nine_seven/README.md) runs the same seven cyclic appendants on all eight three-bit inputs. Its four infinite executions have exactly the same time trace at site −869. Does the queue state still affect the sensor after an arbitrarily long run?

Begin with `110`. After any number `n ≥ 0` of complete 28-step laps, advance one more step. Rule 30 has consumed the first 1 and appended two zeros. The new word is `1000`. At this instant, tick `1,032,108 n + 36,861`, clear only cell +5. This changes the current head, leaving `0000`. All other cells, including the entire control supply, stay as they were. Resume unmodified Rule 30.

| Steps into lap | Original word | After the edit |
| --- | --- | --- |
| 0 | 110 | 110 |
| 1 | 1000 | 0000 |
| 2 | 0001 | 000 |
| 3 | 001 | 00 |
| 4 | 01 | 0 |
| 5 | 1 | empty |

The first missing high at −869 occurs at tick `1,032,108 n + 185,743`. Further missing highs occur every 36,861 ticks. Every other sample agrees with the untouched trajectory. The full vertical and spatial detectors also give exactly the empty-word times, including windows crossing the instant of intervention.

The one-cell edit is an **external experiment**. It demonstrates a physical dependence of the oscillator on the current data. The ordinary executions in Seven require no such edit. The finite reachable catalog and the preloaded control supply still limit what this proves about general cyclic tags.

## Verification

[SevenEdit](../../../Rule30/HiddenTileHollyNineSevenEdit.lean) proves the surviving context and both branch conditions. [SevenBreak](../../../Rule30/HiddenTileHollyNineSevenBreak.lean) proves the all-tick oscillator trace and both detector equivalences. The bounds hold for every lap.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_nine_edit
python -m unittest discover -s tests -p test_hidden_tile_holly_nine_edit.py
```

The raw replay simulates a specific finite cone. Use `--lap 1` for a longer experiment.
