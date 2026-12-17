# A generated moving bit controls both outcomes

A single input bit B at site **63** starts one of two Rule 30 runs.
In both runs C starts low at site 59. Five executions of the same
moving program produce **C = B** at site **2,619**. One detector
watches site **1** from the beginning. Its first consecutive zeros
end at tick **16,566** if B is high. If B is low it stays silent
forever.

Both ordinary runs remain sensitive to the generated cell. Flipping
only C at the fifth return, on a separate copy of either run, reverses
the answer. All four runs keep executing the same moving program
indefinitely. The detector never needs to locate C.

## The two inputs

Place `0x3e13341f35fb173` in the first 58 sites starting at site 1.
Place a 54-bit [moving program](../../compass/four/README.md) at site 59. Use
the least significant bit first in both words. As in the
[Harbor receiver](../harbor/README.md), site 0 and the cells
to its west use `Decade.ground 0`, of period 155. The eastern
tail is zero.

| B | Moving word | Initial DBAC | DBAC after five returns |
| --- | --- | --- | --- |
| 0 | `0x1041231c433aa4` | 1000 | 0000 |
| 1 | `0x1041231c433ab4` | 1100 | 0111 |

The raw data sites are offsets 5, 4, 1 and 0 from the start of
the program in DBAC order. The 48 program bits and two spacers are
restored every 512 ticks. The start moves east by 512 sites on each
return.

## Timing and causality

The fifth return occurs at tick 2,560. Both rows have made 256
ten-tick decisions without a report. The detector compares consecutive
bits of the same physical column, including both samples across the
diagnostic split. Dates count from the original start.

| Input B | Fifth C | Operation at tick 2,560 | First 00 | Absorbing state certified at |
| --- | --- | --- | --- | --- |
| 0 | 0 | None | Never | 16,560 |
| 1 | 1 | None | 16,566 | — |
| 0 | 1 | Flip site 2,619 | 17,206 | — |
| 1 | 0 | Flip site 2,619 | Never | 18,760 |

The first two rows use ordinary autonomous evolution. The last two
are causal diagnostics. The generated C cell is decisive in **each**
context, even though the two ordinary snapshots also differ at A, B
and other sites. The different report dates show that the surrounding
state matters.

The tradeoff is precise. The [earlier construction](../harbor/README.md)
tested XOR on four continuations of one snapshot. Here both autonomous
inputs produce a decisive moving cell, and neither has already committed
the receiver to permanent silence at the time of the test. This result
covers one pair of inputs and one particular return. An arbitrary late
computation and a general halt detector remain open.

## Verification

All statements are in `Rule30.Copper.GuardHarbor.Twin`.

* [Program](../../../Rule30/CopperGuardHarborTwinProgram.lean) proves the
  single literal input change, production of C, the exact site of
  the diagnostic intervention and indefinite restoration of the
  correct program on every branch.
* [Check](../../../Rule30/CopperGuardHarborTwinCheck.lean) reduces the finite
  prefixes to a report or an absorbing seal in the Lean kernel.
* [Result](../../../Rule30/CopperGuardHarborTwinResult.lean) proves the full
  histories, exact dates, silence forever and reversal of the
  all-time decision in both contexts.

```sh
lake build Rule30.CopperGuardHarborTwinResult
python3 -m research copper_guard_harbor_twin
python3 -m unittest discover -s tests -p test_copper_guard_harbor_twin.py
```

The ordinary Rule 30 runner replays all four cases through 20,000 ticks
and checks every 54-cell return. The Lean proofs extend past that finite
comparison.
