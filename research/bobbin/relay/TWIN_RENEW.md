# One live bit, four forward instructions

Every instruction starts with a single cell on the current Rule 30 row.
The next instruction consumes the actual result on a later row, with no
edits in between. Two adjacent bits can supply an OR gate at the same
interface. A following flip gives NOR. All these observations have linear
schedules in the number of commands for a fixed scale.

## Example

The starting cells at sites 0 and −1 hold `!p` and `!q`. Site −2 is high.
At tick 1, site −1 is `p AND q`. The remaining program is common to every
input. At scale one, each instruction takes 2,389 ordinary ticks and moves
1,123 sites west. Sampling the single register after each step gives

| p | q | AND | K | F | F | 0 | 1 | K |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 1 |
| 0 | 1 | 0 | 0 | 1 | 0 | 0 | 1 | 1 |
| 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 1 |
| 1 | 1 | 1 | 1 | 0 | 1 | 0 | 1 | 1 |

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_renew KFF01K
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_twin_renew.py
```

The [replay](bobbin_relay_rail_twin_renew.py) compiles the program once,
using bit-parallel inverse columns to prepare the initial stock. The
ordinary forward runner then simulates all requested contacts. The tests
also check the actual remaining command bits on intermediate rows and
separate trials that flip a single contact before the next command.

## The 19-ray adapter

At tick `t`, ray `n` means site `t − n`. Let `b` be the current register
at ray `n ≥ 2`. The next 19 rays have the code below, low bit first. The
theorem permits every possible configuration east of the register.

| Opcode | Command | 19 rays | Output |
| --- | --- | --- | --- |
| K | Keep | `0x6dede` | b |
| F | Flip | `0x6dee0` | !b |
| 0 | Clear | `0x6dee8` | 0 |
| 1 | Set | `0x6dedf` | 1 |

K and 1 differ only at the immediately adjacent ray `n+1`. Leaving this
ray as an independent second bit `c` gives `b OR c`. This works on an
arbitrary row when the stock farther west matches the gate.

The adapter selects one of the two [front markers](TWIN_STAGE.md) after
four ticks. Each following 3,493-ray record adds 159 pulse periods to the
low marker or 160 to the high marker. The reference period lasts 15 ticks.
With `k ≥ 1` records, the output ray and tick are

```text
n' = n + 19 + 3493 k
t' = t + 4 + 2385 k
```

At this point the low case has finished and the high case still has `k`
periods left. This gives precisely one raw output bit. Both cases expose
exactly the same arbitrary continuation after that bit. This common
continuation allows an arbitrary stream of commands to follow. When the
stream is ultimately periodic the initial row has an ultimately periodic
western exterior shared by all four operand choices. The eastern exterior
is blank.

A separate direct launch uses just 22 rays and a literal period of 3,493
to read the initial AND indefinitely. For `i > 0`, the bit is visible at
tick `5 + 2385 i` and site `−16 − 1108 i`. A diagnostic change to the
AND contact at tick 1 switches every later read in this launch.

## Limits and Lean results

The recurring interface passes one bit. The pulse length is adjustable,
but no argument here stores two independently writable unbounded values
or supplies arbitrary computed pairs to all future NOR gates. The raw
reads move on a known schedule. An intrinsic local halt alarm remains open.

- [Renew.release](../../../Rule30/BobbinRelayRailTwinStageRenew.lean) and [Renew.execute](../../../Rule30/BobbinRelayRailTwinStageRenewRun.lean) prove the four commands for an arbitrary current cell.
- [Renew.either and nor](../../../Rule30/BobbinRelayRailTwinStageRenewLogic.lean) accept two live neighboring operands.
- [Renew.stock](../../../Rule30/BobbinRelayRailTwinStageRenewStock.lean) constructs command stock without consulting the input.
- [Renew.periodic](../../../Rule30/BobbinRelayRailTwinStageRenewPeriod.lean) proves that a positively shifted suffix recurring at a later ordinary tick forces an ultimately periodic spatial tail.
- [Renew.signal, diagnostic and common](../../../Rule30/BobbinRelayRailTwinStageRenewPhysical.lean) give the whole program, single-contact trials and shared exterior.
- [AndWave.signal](../../../Rule30/BobbinRelayRailTwinStageAndWaveRun.lean) and [AndWave.literal](../../../Rule30/BobbinRelayRailTwinStageAndWavePeriod.lean) describe the 22-ray launch.
