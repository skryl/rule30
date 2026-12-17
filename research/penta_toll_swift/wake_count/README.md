# A repeating countdown with a physical zero flag

The [half-adder](../wake_adder/README.md) has useful intermediate
phases. Its two input digits count down modulo four every five ticks.
A generated XOR changes the next digit. The carry becomes a high
zero flag exactly when the next pair is `00`.

Four fixed copies of the same spatial test catch one zero. Changing
**any one** of an arbitrarily long sequence of earlier generated
XOR bits in a comparison run moves the first report by ten ticks.
The active arithmetic still uses two digits. Higher clocks grow on
the same row, but these two digits alone determine the zero flag.
The machine wraps at zero and continues. It has no programmed halt.

## Replay

```sh
python3 -m research penta_toll_swift_wake_count --details
python3 -m research penta_toll_swift_wake_count --change 0 --details
python3 -m research penta_toll_swift_wake_count --delay 12 --change 122
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake_count.py' -v
```

The input row is unchanged from the half-adder. Use `D = 648 + 40n`
for any nonnegative `n`. Write B at `D+5` and C at `D+12`. Set
`D+3` and `D+19` high and `D+17` low. The rest is the repeating
background `11100000`, starting at site 0. A moving ray `j` is the
cell at site `D+j−t` on tick `t`.

## One turn

At tick `t = 610 + 5m`, let `a` and `h` be the raw cells on rays 91
and 114. The state is `a + 2h`. At `m = 0` it is `B + 2C`.

| Tick | Actual cells | Value |
| --- | --- | --- |
| t | Rays 112, 113 and 114 | `a, 0, h` |
| t+1 | Ray 114 | `a XOR h` |
| t+2 | Rays 115, 116 and 117 | `1, NOT (a XOR h), h` |
| t+3 | Rays 116 and 117 | Next upper bit and zero flag |
| t+5 | Rays 91 and 114 | `NOT a, NOT (a XOR h)` |

The new state is the old state minus one modulo four. The flag is
`a AND NOT h`, so it reports precisely the transition from 1 to 0.
These updates repeat forever with no additional input. See
[the moving digits](../../../Rule30/PentaTollSwiftWakeCount.lean),
[the gates](../../../Rule30/PentaTollSwiftWakeCountStep.lean) and
[the state invariant](../../../Rule30/PentaTollSwiftWakeCountZero.lean).

## First stationary report

On every row check sites `i = −20, −25, −30, −35`. Each copy tests
for `1101110` starting at `i` and a one at `i+37`. The alarm is high
if any copy passes. All four stay active, with no dates or remembered
state in the detector.

Through tick `763 + 40n`, each copy sees its word exactly once. The
four dates are five ticks apart starting at `748 + 40n`. Of the four
corresponding zero flags, exactly one is high.

| B | C | Four next states | Flags | First report |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0, 3, 2, 1 | `1000` | `748 + 40n` |
| 1 | 0 | 1, 0, 3, 2 | `0100` | `753 + 40n` |
| 0 | 1 | 2, 1, 0, 3 | `0010` | `758 + 40n` |
| 1 | 1 | 3, 2, 1, 0 | `0001` | `763 + 40n` |

The [marker proof](../../../Rule30/PentaTollSwiftWakeCountMarker.lean)
excludes earlier matches. The [first-report proof](../../../Rule30/PentaTollSwiftWakeCountResult.lean)
gives `748 + 40n + 5(B+2C)`. Later reports are possible.

## Sensitivity to one earlier operation

For `0 ≤ m < 27 + 8n`, the optional `--change m` comparison reverses
only the XOR generated on turn `m`. The upper digit stays opposite
on all subsequent turns. The same spatial markers occur, but the
first report moves ten ticks later for `C = 0` or ten ticks earlier
for `C = 1`. The old date is silent. The [single-cell comparison](../../../Rule30/PentaTollSwiftWakeCountCausal.lean)
uses ordinary Rule 30 on both sides of that one change. The tests
also replay independent full cones and check every eligible turn
for `n = 0`.
