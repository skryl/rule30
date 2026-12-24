# A second zero test drives unbounded growth

[Transfer and branch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleFork.lean) ·
[All visits and common exterior](../../../Rule30/BobbinRelayRailTwinStageTurnGatedDoubleForkRun.lean) ·
[Replay](bobbin_relay_rail_twin_gated_double_fork.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_double_fork.py)

The [407-ray transfer](TWIN_GATED_DOUBLE.md) reads the rear status
`b = [j ≠ 0]`. Command 10 then subtracts b from the original front i.
Here an [eleven-ray branch](../../../Rule30/GridRevisitClockRailCounterRestart.lean)
uses the **modified** value `k = i−b` to start another register.
A repeated 713-ray word increments this new register at every visit if
k is positive. It leaves it at zero forever if k is zero. No external
observer selects a branch or edits the run.

For any `0 ≤ i,j ≤ N`, use the same displacement `B = 15498N+67` and
westward phase for the whole input square. The far western background
has period 713 and the same absolute phase for all N. The east is blank.
The first debit at tick `1663+15B`, site `15B−294`, is low exactly when
i is zero and j is positive. The rest of the arithmetic requires a
successful debit.

| Read | Tick | Site | Value |
| --- | ---: | ---: | --- |
| Two copies | 1679+15B | 15B−280, 15B−279 | [k ≠ 0] |
| Signal for m ≥ 1 | 1678+15B+495m | 15B−290−218m | [k ≠ 0] |

The second line is the first pulse sample of visit m. Every 15 ticks
move 15 sites east from that sample until the first low. The number of
highs is zero if k is zero and m otherwise. Five ticks after the first
low, six sites farther east, the marker reads `[k ≠ 0]`.

With initial front 221 and B = 220, changing the rear from zero to one
turns off all subsequent increments. Both sides pass the debit. The
first signal at tick 5,473, site 2,792 separates the results. The tests
also include a positive rear which reduces five to four, both inputs
zero and an illegal initial debit.

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_double_fork 0 --length 32
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_double_fork 1 --length 32
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_double_fork
```

The branch consumes the modified front. The complete rear is still
readable at the earlier cut by the [exponential schedule](TWIN_GATED_DOUBLE.md#what-can-be-read).
There is no proof it travels to the new register, or that the same
pair can undergo another conditional subtraction. The signal is a
zero test for this computation. A general halt detector remains open.
