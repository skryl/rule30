# When a vertical clock means the tag program is still running

For the [Spark program and input promise](../spark/README.md),
use the [compact Watch receiver](../../watch_head_canal/near/README.md) and keep
observing **site 2**. Once installed, the only update is Rule 30.

[Perpetual](../../../Rule30/ForwardLoomSparkShortBeat.lean) proves both directions.

* Comparing the column to itself eleven ticks earlier agrees at
  every tick if and only if the tag queue never empties.
* Equivalently, the whole column is the repetition of `01111011111`
  if and only if the source never halts.

For a finite prefix, silence says only that no break has yet occurred.
A true emptying event still takes time to reach the observer.

## The running case has infinitely many real writes

Take U = 10, V = 01 and input U^m V^(6k−m) for k ≥ 1 and
3k ≤ m ≤ 4k. The four appendants are 10, empty, empty, 01.

On every input with m < 4k the tag queue reaches the **same**
four-command cycle within 8(6k−2) source steps.

| Phase | Queue | Write |
| --- | --- | --- |
| 0 | 1001 | 10 |
| 1 | 00110 | |
| 2 | 0110 | |
| 3 | 110 | 01 |

The last write returns to phase zero with 1001. The
[contraction proof](../../../Rule30/ForwardLoomSparkShortCycle.lean) tracks
whole passes before the cycle is reached. This is periodicity of
the tag state. The physical row need not repeat.

## The emptying case

On m = 4k the input drains. The [actual empty launch](../../../Rule30/ForwardLoomSparkShort.lean)
reads high at the compact pin at tick T. The same opening on a
negative input encounters a low. Write N for the nearest key index,
10 + 8T − 11 floor((2T+2)/3). The three-cell detector at sites
1 through 3 sees its first 000 at T + 53 + 26N. One tick later
site 2 misses a high. The [simulation](../../../Rule30/ForwardLoomSparkShortSimulation.lean)
checks every intervening tick. In a diagnostic copy, changing
[only the pin](../../../Rule30/ForwardLoomSparkShortVeto.lean) at T restores
the clock forever. Even an arbitrary replacement farther east
cannot spoil this restoration.

The installation still uses one possible exhaustion time per input
length. The physical scale is large even for k = 1. The FIFO replay
below runs the source alone. The proofs cover the actual physical
orbit including the infinite continuation.

~~~sh
python3 -m research forward_loom_spark 1 3
python3 -m research forward_loom_spark 1 4
python3 -m unittest discover -s tests -p test_forward_loom_spark.py
lake build Rule30.ForwardLoomSparkShortCycle
~~~
