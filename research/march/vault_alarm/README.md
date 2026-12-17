# A stationary alarm for the stored Boolean result

[March Vault](../vault/README.md) loads two adjacent physical bits, holds
them, applies a two-input gate, and holds its answer. One final command
now sends the answer to **cell zero**. Record that cell from time zero.
Report whenever the last three samples are `010`. No counter, rule
pointer, enable input, moving probe or deadline is needed at the detector.

For any two delays `n,m ≥ 0`, let `L = n+m+3`. Choose any four-bit
mask `f` and input bits `x,y`. With bit zero least significant,

| Bit of f at x + 2y | What cell zero does |
|---|---|
| 1 | Its first `010` ends at tick `2002L + 47`. |
| 0 | It never shows `010`. |

The formula predicts the result of continuously listening. The detector
does not use the formula. With no holds the first possible report is
at 6,053 ticks. XOR (mask 6) triggers on 01 and 10, and remains silent
forever on 00 and 11.

## A common finite patch layout

Write `D = 1001L + 17`. The two inputs are cells `D+3` and `D+4`.
Changing them leaves every other cell untouched. To the left of
`156L+17`, each cell `j` equals the same period-143 background
`Flare.bit (235+j)`. From `D+10` on, the initial row is blank.
The program encodes one load, n holds, the gate, m holds and one release.
Each command takes 26 ticks. The last command has the same three fields
`(0x3543e54, 0x4a6, 0x38102)` for every choice, including both answers.

At tick `26L` the contact starts at `D−13L`. The west has returned to
the periodic background and the low 13 bits determine the outcome.
Both proofs allow arbitrary farther cells to the east.

* For false, the word `0x1c9a` evolves in four ticks to a sealed
  boundary at offset +2. The seal guarantees the periodic trace at
  cell zero forever. A light cone covers all earlier samples, including
  the startup and the four ticks before the seal takes effect.
* For true, `0x17b2` has its first difference from the background at
  offset +5. Its charge is 27. The [arrival proof](../../../Rule30/TrackFrontAlarm.lean)
  gives a first pulse after another `1976L+47` ticks. The same light cone
  covers the join between loading and transmission.

## Verification and scope

[Launch](../../../Rule30/MarchVaultLaunch.lean), [Shield](../../../Rule30/MarchVaultShield.lean),
[Signal](../../../Rule30/MarchVaultSignal.lean), [Route](../../../Rule30/MarchVaultRoute.lean)
and [Alarm](../../../Rule30/MarchVaultAlarm.lean) prove the result in Lean.
`Vault.detects` is the equivalence. `exactTime`, `noTime`, `literal`,
`common` and `flanks` give the stronger contracts.

```sh
lake build Rule30.MarchVaultAlarm
make orbit_fast
python3 -m unittest discover -s tests -p test_march_vault_alarm.py
```

The independent finite replays include every gate and input. Only the
proof establishes silence for all time. This is one scheduled release
from a finite register. The remaining task is to drive such a release
from an arbitrary running queue when it empties, preserving silence for
every nonterminal history.
