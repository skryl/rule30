# A single stored cell controls the next report

The [Spark receiver](../spark/README.md) writes its own persistent
marker on the first high of a finite input word. The diagnostic at site 9
now has a uniform Lean proof, irrespective of the delay before or between
highs and of all later input bits.

For the first or second high at index n, let T = 457 + 143n. The raw
input at site 5 is high on both contacts. These are the exact outcomes.

| Contact | Site 9 at T | Carry at T+11 | Reports from T through T+20 |
|---|---:|---:|---|
| First | 0 | 0 | None |
| First with one edit at T | 1 | 1 | T+20 only |
| Second | 1 | 1 | T+20 only |
| Second with one edit at T | 0 | 0 | None |

At the second high, clearing the input at site 5 also suppresses all
reports through T+20. Clearing site 4 advances the first report by three
ticks. Each edited trial starts from the same autonomous row at T and
changes only its indicated cell. The conclusions for edited silence end
at T+20. The [unmodified exhaustion proof](../../../Rule30/MovingReelSparkBell.lean)
uses no intervention and no deadline.

[The belt](../../../Rule30/MovingReelSparkBelt.lean) bounds the eleven cells
east of the incoming signal for arbitrarily long waits. At each high
[the contact theorem](../../../Rule30/MovingReelSparkContact.lean) determines the
34 cells −22…11. The lower 28 are identical. Sites 6…11, low index first,
are `010010` on the first high and `010101` on the second. A forced
value at site 9 changes neither neighbor.
[The cone proof](../../../Rule30/MovingReelSparkEdit.lean) admits both choices at
the eastern edge at every subsequent step. [The result](../../../Rule30/MovingReelSparkCausal.lean)
is in `Rule30.MovingReel.Spark.causal` and `veto`.

```sh
lake build Rule30.MovingReelSparkCausal
python3 -m unittest tests.python.moving_reel.test_moving_reel_spark_causal
```
