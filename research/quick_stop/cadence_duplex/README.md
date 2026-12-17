# Cadence Duplex

A generated bit on a moving queue can select **either permanent silence or an actual stationary alarm**. Changing the same kind of bit on a later lap shows exactly where this connection fails.

The program has cyclic appendants `(0, 1, 01)`. Its two initial bits are literal. The external reader observes five cells on a single row at each contact. It can reread the generated data after either of two single-cell changes. The physical detector watches **only site 3** on every tick for `11101`. It needs no queue state, contact schedule or verdict supplied during the run.

## Four ordinary orbits

Each tape below is followed by its contact tick. A nonempty command removes the head. A one appends the current rule. A zero appends nothing.

| Input | Tape and tick | First and only alarm |
| --- | --- | ---: |
| 00 | 00 at 0 → 0 at 11 → ε at 22 | 428 |
| 01 | 01 at 0 → 1 at 11 → 1 at 44 → 01 at 352 → repeat | Never |
| 10 | 10 at 0 → 00 at 11 → 0 at 22 → ε at 55 | 340 |
| 11 | 11 at 0 → 10 at 11 → 01 at 44 → 1 at 77 → 0 at 88 → ε at 99 | 384 |

Site 3 repeats `10101111100` up to the first alarm. The alarm ends at the first unexpected high. Every later 45-sample block has a disagreement eleven ticks apart. On 01 the initial rhythm survives forever. [Lean proves](../../../Rule30/QuickStopCadenceDuplexSignal.lean) that an alarm occurs exactly when the source program exhausts the queue for all four inputs.

## Exchanging a generated bit

On 10, the first command appends a zero. On 01, the second command appends a one. Both generated bits become singleton heads at phase two. At those two contacts, pack the entire half-line from the head eastward with the head in the low bit.

| Input | Tick | Head site | Half-line | On a separate copy, invert this head only |
| --- | ---: | ---: | --- | --- |
| 10 | 22 | 75 | `0x510` | 1 → 01 → 1 → 1 → repeat. Site 3 stays quiet forever. |
| 01 | 44 | 97 | `0x511` | 0 → ε at tick 77. The only site 3 alarm ends at 483. |

The edited half-line agrees with the other branch at **every later tick** after translating space and time to the corresponding contact. Even the later contact dates agree relative to the exchange. These are valid ongoing tape computations in both directions. The [switch theorem](../../../Rule30/QuickStopCadenceDuplexSwitch.lean) verifies the single changed site and all later data. The [verdict theorem](../../../Rule30/QuickStopCadenceDuplexVerdict.lean) checks the independent outcomes at site 3.

## The same test on later laps

The unedited 01 orbit presents that same generated one on tick `44 + 352n` for every nonnegative n. Change it on a separate copy at any of these contacts. The resulting queue empties exactly 33 ticks later.

**Only the first such switch reaches the alarm.** For every n from one onward the clock stays in phase forever despite the empty tape. For example the switch at 396 empties the queue at 429 with no report.

[The limit proof](../../../Rule30/QuickStopCadenceDuplexLimit.lean) explains why. The unmodified receiver is in a protected waiting class by tick 594. Starting on beat 27, replacing everything from the moving origin eastward on any one beat cannot alter the clock. At earlier times in this range the replacement is outside the light cone of the future protected region. At later times it leaves that region intact. The general shielding lemma also applies to other receivers entering this class.

## Loading and reading

Use the [Quick Stop western field](../free/README.md) through site 0. Pack `0x505214243b7a5a8e` with its low bit at site 1 and zeros beyond. Set the two input bits at **58 and 54**. All other sites stay fixed. An offline AVX512 search compared candidate spacers against the finite program and switch outcomes. Loading a new two-bit input inserts the two bits directly.

Take the first contact at tick zero. At a contact on tick t, use moving origin `53+t`. Name the bits at offsets 5, 1, 0, 2 and 6 respectively A, B, C, D and E. Form `K = 32A + 2B + C + 4D + 64E`.

| K | Phase | Queue | Wait in eleven-tick beats |
| --- | ---: | --- | --- |
| 5, 7, 37, 39 | 0 | AB | 1 |
| 99 | 0 | A | 1 |
| 101, 102, 33 | 1 | B | 1 on zero, 3 on one |
| 69, 71 | 1 | BA | 1 on zero, 3 on one |
| 0, 1 | 2 | C | 3 on zero, 28 on one |
| 36 | 2 | CA | 3 |
| 68 | 0 | ε | Halt |
| 38, 66 | 2 | ε | Halt |

All noninitial contacts during execution lie on a return of the stationary clock. The preceding four-sample test in [the timing proof](../../../Rule30/QuickStopCadenceDuplexLoop.lean) identifies this phase. The [moving reader](../../../Rule30/QuickStopCadenceDuplex.lean) is external. Its wait rule uses the same five observations as the tape decoder. No physical gate sending timing information from site 3 to the moving reader has been established.

The maximum tape length here is two. Unbounded storage and an always accessible receiver remain open.

```sh
python -m research quick_stop_cadence_duplex
python -m unittest discover -s tests -p test_quick_stop_cadence_duplex.py
lake build Rule30.QuickStopCadenceDuplexResult
```

The [replay](quick_stop_cadence_duplex.py) checks finite runs. [The result](../../../Rule30/QuickStopCadenceDuplexResult.lean) includes all switch laps and all future ticks.
