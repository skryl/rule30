# A Y-zero exit to a second arithmetic loop

`Rule30.DoubleRelayDriftResult` proves an eight-label `Two.Realizes`
in `Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift`. Both
natural inputs are independent and unbounded. The layout, including its
single-cell X head and arbitrary continuation, is exactly
[Split](../split/README.md).

* If X < Y the program halts. The stationary detector first sees
  `00001` at sites 9 through 13 on tick 512X + 7.
* If X ≥ Y the program consumes the residual X − Y by transferring every
  other unit into Y, starting with the first unit. The final tested
  counters are **0 and ⌈(X − Y)/2⌉**. A spin follows. The detector never
  matches, even during the transfer.

## Program

| Label | Instruction | Positive or unconditional exit | Zero exit |
| --- | --- | --- | --- |
| first | DECJZ X | second | last |
| second | DECJZ Y | first | bump |
| last | DECJZ Y | halt | spin |
| bump | INC Y | odd | |
| odd | DECJZ X | even | spin |
| even | DECJZ X | bump | spin |
| spin | DECJZ X | spin | spin |
| halt | HALT | | |

The first loop consumes one unit from each register every 512 ticks.
The zero branch of second starts bump. The same Y bank now increments
a positive register. The stationary detector stays inside an alternating
half-line. Computation proceeds to its east.

On the transfer arm write D = X − Y. At times 512Y + 256q, from q = 0
through D, the bank origin lies at physical site 256q. The X head is at
20 + 256q + 512(D − q). The tested counters are D − q and ⌈q/2⌉.
At q = 0 the active label is first, followed one tick later by second or
last. For q > 0 it is odd or even according to the parity of q. Each
even q < D produces a bump instruction two ticks after the test.

## Observation and arithmetic

`observed` and `transfer` use one reader for all active instructions.
It takes only the present row and one spatial bound, for example
max(512X, 512Y + 1). Site −36 separates the initial positive-Y
configurations from those in and after the zero test.

The position of the growing western stripe determines q. For each
candidate j, compute a threshold once using the fixed
[Balance](../balance/README.md) zero bank. Find its first departure
from alternation scanning from site −35 at tick 256j + 12. The readout
takes the first threshold through which the present row has not yet
become alternating. The proof applies
[`Bar.grow`](../../../Rule30/HiddenTileRestartGrowth.lean), which guarantees
two additional alternating sites in nine ticks against any eastern
continuation. Thus all earlier thresholds have passed and the current
one has not. No input, switch time or elapsed tick enters the table.

At the recovered bank origin two local cells distinguish test and bump.
A scan east locates the remaining X head. The code also proves that
the two raw cells immediately west of the origin hold ⌈q/2⌉ modulo 4.
`Flow.digits` reads the independent arithmetic bank at all precisions.
Its inverse-phase decoder returns −⌊q/2⌋ modulo 2ʷ at the corresponding
phase. Negating that residue and adding q mod 2 recovers the positive
Y residue at every width.

## Changing one test

At any enabled test q even with positive remaining X, toggle site
20 + 256q. This makes X zero. `Flow.switch` proves both instruction
paths on the actual rows. Two ticks later the PC bit two sites farther
east reverses. At +34 the two physical output cells change from
addition modulo 4 to hold. On the unedited trajectory those exact two
output bits are reused at +256.

`Flow.rewrite` inserts a shorter X head at any remaining distance,
with legal readout before and after the resulting alternate transfer.
`difference` proves an unbounded effect. With X = Y + q + 2m for
any m > 0, the unedited transfer produces ⌈q/2⌉ + m. The one-site
intervention ends it with ⌈q/2⌉. These are ordinary counter values.
The spin relation preserves the logical result and only requires the
silent half-line physically. The final full readout is at the last
zero test, before spin.

## Replay

```sh
lake build Rule30.DoubleRelayDriftResult
python3 -m research double_relay_drift 9 2 --backend python
python3 -m research double_relay_drift 9 2 --edit 2 0 --backend python
python3 -m unittest discover -s tests -p test_double_relay_drift.py -v
```

The first example reaches Y = 4 at tick 2816. The second flips site
532 at tick 1536 and reaches the final zero test with Y = 1.

The switch to the second loop and its subsequent arithmetic occur
autonomously. Test edits are separate causal checks. The program is
fixed, its moving arithmetic still has one direction, and reusing
the completed quotient in another unbounded loop remains open.
