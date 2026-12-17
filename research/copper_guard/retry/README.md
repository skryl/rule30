# A later generated Siren copy reaches the fixed station

On this two-input family, one fixed Rule 30 detector first reports
a **later** generated `0110` packet. There are arbitrarily many
earlier, fully parsed `0110` heads on the same orbit. The comparison
input writes forever and never reports. Both use the same program,
strobe, tap calibration, opportunity and station.

The detector watches spatial `01` at sites 0 and 1 on every tick.
Equivalently, the heartbeat at site zero loses its 13-tick period.
The detector receives no address, command ordinal, phase or date.

**Limit.** The installation prepares one reception time in advance.
The earlier packets are genuine visits that pass without a report.
There is no claim that they were transmitted and erased in flight,
or that the station would rearm after losing its one selected packet.
The input-dependent lower preparation uses the same inverse rule on
both inputs. The two initial rows need not agree outside one bit.
An unknown-time connection from arbitrary programs remains open.

## The source generates the trigger

Mark phase 0 of the cyclic tag program `(ε, 01)`. Apply the existing
[Siren](../../compass/siren/README.md) compiler, with its literal `0110` and both
self-copy appendants. Use the [Binary Queue](../../../Rule30/CompassQueueBinary.lean)
moving interpretation. The 28 literal header bits determine the
appendants. The strobe length is 262,144 ordinary ticks.

| Input | First write | Generated one | Subsequent behavior |
| --- | --- | --- | --- |
| `010` | Phase 1 emits `01` | Marked at source step 4 | The flag train grows on every packet |
| `0100` | Phase 1 emits `01` | Unmarked at source step 5 | The `01` cycle repeats forever |

On `010` the first mark produces `0110` at compiled command 16.
Command 20 reads the first complete flag at the head. At command
`20 + 4j` the tape is exactly `j+1` flags. Reading its two ones
writes two fresh copies, so one more flag is present four commands
later. Each such packet is verified against the moving physical
row, including all four calibrated head samples, the intermediate
tapes after each write and the unique positive move durations.

For any n ≥ 0 set `K = 28 + 8n`. The detector misses the first
`2 + 2n` complete heads. At K it receives the leading zero of a
train of `3 + 2n` flags. On the other input the tape at K is
`1000`. It never has adjacent ones at any compiled command.

## One calibration for the two inputs

Write `A(k,v) = 2^k (2 body(v) + 5)` with bijective binary digits
one and two. Let T be the date of the flag command K, computed
from the formula for the train and the initial age of encoded
`010`. This date is used for **both** installations. The live
control reaches K earlier. No control command occurs at T.

The initial ages differ by Δ = 15 × 2^13 strobes. At tap K+1 the
half-period is H = 2^(K+1). For a phase offset d, inspect that tap
on the common reference at age d + 2^K. Advancing by Δ exactly
2^(K−12) times advances by 15H, complementing the tap. Thus
consecutive samples somewhere on that finite list differ. Adding H
if needed orients the crossing high then low.

At the resulting d a genuine K-head is its literal raw bit,
regardless of the tail. The control's high therefore appears at
its own command. At T its additional Δ shift complements the
flag's low, so it is high again. This second check excludes a false
delivery **between** commands. No control is actuated by these
calculations. The physical encoding uses a single phase d fixed
before supplying the input.

## The actual wire

At T the entire half-line west of the incoming bit agrees on both
branches. The bit is at `31 + 41(T+1)`. A low starts the Canal
packet, while a high blocks it. There are T+1 links to the detector.
The first report is exactly `130T + 201` on `010`. All earlier
observations reject. On `0100` every observation rejects forever.

In a separate diagnostic copy, reverse just this physical bit at
T. The alarm vanishes forever despite every earlier flagged visit
and both writes at each one. The changed row also loses every
Binary parse headed by zero. The reverse edit on the control gives
a first report at the prescribed time. Neither ordinary run is edited.

## Verification

| Proof | Guarantee |
| --- | --- |
| [Source](../../../Rule30/CopperGuardRetry.lean), [Train](../../../Rule30/CopperGuardRetryTrain.lean) | Generated first mark, perpetual flag copying, infinite live negative control |
| [Crossing](../../../Rule30/CopperGuardRetryCrossing.lean) | Effective phase selection on any Binary clock |
| [Board](../../../Rule30/CopperGuardRetryBoard.lean), [Move](../../../Rule30/CopperGuardRetryMove.lean) | Physical header, exact tap and full indefinite moving execution |
| [Contact](../../../Rule30/CopperGuardRetryContact.lean), [Encoding](../../../Rule30/CopperGuardRetryEncoding.lean) | True and off-command inputs, common period-533 and blank exteriors |
| [Alarm](../../../Rule30/CopperGuardRetryAlarm.lean), [Veto](../../../Rule30/CopperGuardRetryVeto.lean), [Miss](../../../Rule30/CopperGuardRetryMiss.lean) | Exact stationary detection, single-cell veto and earlier intact 0110 visits |

```sh
lake build Rule30.CopperGuardRetryMiss
make orbit_fast
python3 -m unittest discover -s tests -p test_copper_guard_retry.py
c++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/retry
python3 -m research copper_guard_retry --native /tmp/retry
```

For n = 0 the exact contact tick is 807,199,862,305,325,056.
The first report is at 104,935,982,099,692,257,481. These dates
come from the proved construction and source arithmetic. The finite
tests separately replay source traces, a short two-link terminal
cone with both vetoes and a lower rank of the calibration on the
actual header. They do not advance the complete installation to T.

A direct 128-cell AVX-512 replay of 17,179,869,184 ordinary ticks
on the header gave ray −51 at rank 15, with phase d = 0 in the
crossing test for K = 14. The separate two-link cone delivered
the low at delay 330 and vetoed the high.
