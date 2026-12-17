# A stationary ten-state countdown with a missing high

The [ten-state return](../holly_sixteen_ten/README.md) can enter its alarm state during execution. Changing the common landing command from 438662 to 512408 makes this happen. Every input uses the same command, the same 13,263-tick period and the same receiver. The register still returns to sites 9 through 12. Rule 30 runs continuously after initialization.

For example, state 5 becomes 6, then 4, then 1, then 0. At **tick 54,395** the usual high at site **−749** is absent for the first time. State 7 instead becomes 8 and stays there. These inputs have identical readings at this site on every earlier tick.

| Starting states | Visits until state 0 | First missing high |
| --- | --- | --- |
| 0 | 0 | 1,343 |
| 1, 2 | 1 | 14,606 |
| 3, 4, 9 | 2 | 27,869 |
| 6 | 3 | 41,132 |
| 5 | 4 | 54,395 |
| 7, 8 | never | none |

On a visit that starts in state 0, the sensor loses the high at offset 1,343. The state stays at 0 and later visits also lose that high. Every other tick agrees with the trace from a nonstopping input. This is a finite countdown. The physical signal tests state 0 in this register. An unbounded cyclic tag queue has yet to drive it.

## Detection without a supplied clock

A fixed vertical pattern spans 4,096 ticks in the single column at −749. It consists of the period-101 stock trace with the high at offset 690 removed. The detector needs neither the start phase nor a register read. Its matches are exactly the starts `653 + 13263 k` for visits `k` that start in state 0.

During the long stock segment a match must exhibit the missing high followed by a high 101 ticks later. That local pair pins down the defect. Any candidate window falling too late in a visit includes the common ten-tick blank on the next visit, which cannot occur in the pattern. This rules out early and straddling matches as well.

## Verification

* [Beat](../../../Rule30/HiddenTileHollySixteenBeat.lean) proves the isolated missing high at the pulse launch. [Echo](../../../Rule30/HiddenTileHollySixteenTenEcho.lean) handles the rest of the travel and the receiver.
* [Count](../../../Rule30/HiddenTileHollySixteenTenCount.lean) proves the alternative landing. [CountRun](../../../Rule30/HiddenTileHollySixteenTenCountRun.lean) proves its infinite recurrence and exact entry times.
* [CountEcho](../../../Rule30/HiddenTileHollySixteenTenCountEcho.lean) compares all ticks with a nonstopping input. [CountSync](../../../Rule30/HiddenTileHollySixteenTenCountSync.lean) proves the vertical pattern equivalence at arbitrary start times.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_sixteen_count --turns 5 --full
python -m unittest discover -s tests -p test_hidden_tile_holly_sixteen_count.py
```

The finite replay checks every returned state and full receiver message on one orbit per input. With `--full` it also scans every possible start of the fixed pattern in the observed trace. The proof of indefinite operation specifies a single infinite western supply. [The exterior theorem](../holly_sixteen_west/README.md) shows that the same alarm equivalence holds for a finite input patch between two fixed periodic tails.
