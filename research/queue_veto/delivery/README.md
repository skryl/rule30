# A live Siren train can lose actual tests before delivery

One ordinary Rule 30 orbit performs arbitrarily many **blocked
tests on generated queue bits**, then a successful test on a later
copy. A fixed station watches sites 0 and 1 for 01 from initialization.
Equivalently it can watch site zero for a break in its 13-tick rhythm.

On a second input, the queue keeps executing and the station stays
silent forever. Both inputs use one program and the same periodic
exteriors. The [Lean result](../../../Rule30/QueueVetoDeliveryResult.lean)
covers every number of blocked tests.

**Scope.** The encoder fits a finite series of contacts at known
commands, using a different local station for each. Only the last
has a certified route to the fixed station. The earlier rejections
are genuine local computations with a physical counterfactual.
There is no claim of a reusable receiver at those locations or a
wire to the fixed station from each earlier test. Finding contacts
without preparing a list remains open.

## The two inputs

Use the [Retry source](../../copper_guard/retry/README.md) with rules ε and
01, marked phase zero. On 010 a generated one triggers the
[Siren](../../compass/siren/README.md) routine. On 0100 it never triggers.
Both compiled queues stay live. The marked queue first carries a
generated 0110 at the head at command 20. Processing a flag
appends two more. The flag train has 1+24j copies at command
20+96j. The other queue has 1000 at each of those commands.

Choose n ≥ 0. Gate inputs a and b are the first two actual symbols
at each [selected launch](../../../Rule30/QueueVetoDeliverySource.lean).

| Commands | Which position in a flag | 010 | 0100 |
| --- | --- | --- | --- |
| 21+96j, for j = 0 through n | First one | 11 | 00 |
| 22+96(n+1) | Second one of a later copy | 10 | 00 |

The choice of which position to try is made by the installer.
Many complete packets between tests have no attached gate.

## A physical rejection

At command i the [two taps](../../../Rule30/QueueVetoDeliveryJob.lean)
have ranks i+1 and i+2. The physical contact includes every ray
between them. The first bit travels west through that blank region,
while the second follows its original moving ray. For initial gap g,
after max(0, floor((g−2)/2)) ticks they are one, two or three cells
apart. The [flight proof](../../../Rule30/QueueVetoDeliveryPath.lean)
tracks both bits and every intervening zero at every tick.

The [gate](../../../Rule30/QueueVetoDeliveryGate.lean) computes **¬a OR b**.
A low output launches the conventional Canal packet. A high blocks
it. The table gives the cells preceding b in order of increasing
site, and all sites beyond a are free.

| Separation at meeting | Preceding sites | Ticks to output |
| ---: | --- | ---: |
| 1 | 1100010 | 5 |
| 2 | 0010 | 3 |
| 3 | 001 | 3 |

Each early 11 therefore involves a high traveling toward a high.
The local station emits no 01 through the full 72-tick delivery
window. In a diagnostic copy flip **just the second queue tap at
the meeting**. Now the same local station displays 01 and the full
packet 0x0adb on tick 72. [Replay](../../../Rule30/QueueVetoDeliveryReplay.lean)
identifies this exact one-cell change in physical coordinates.
The same diagnostic on an early 00 still blocks the packet.

These are separate copies for testing causality. The ordinary
successful run has no edits. It encounters the later 10 and opens
the gate with its own low second tap.

## Preserving every test

Each fit sets the two tap values and restores the proper stock below
the gate. The [spacing theorem](../stride/README.md) guarantees at
least 189 cells of separation across 95 ranks starting at rank 23
or higher. This leaves room for seven gate sites and 175 more rays.
The latter cover 31 cells of sender and all 144 additional moving
rays in a 72-tick cone. Hence a new installation
[preserves](../../../Rule30/QueueVetoDeliverySaved.lean) every earlier test,
including its diagnostic result, on one growing sequence of rows.

Both [clocks](../../../Rule30/QueueVetoDeliveryCommand.lean) use stride
5 × 2^18. This leaves the physical ranks unchanged and gives time to
finish each local test before the next queue command. Every live
launch has its unique parse and duration.

For the last test let D be the tick when the gate output is ready,
and set L = D+1. The [fixed station](../../../Rule30/QueueVetoDeliveryStation.lean)
on input 010 first reports at D + 72 + 129L. On 0100 no report
ever occurs. A [one-cell intervention](../../../Rule30/QueueVetoDeliveryVeto.lean)
at the actual last **first tap**, before the flight, suppresses
every report on 010. On 0100 the same change produces a report.
Every parse retaining the old head at that launch is excluded in
either diagnostic.

The [encoder](../../../Rule30/QueueVetoDeliveryEncode.lean) takes 010 and 0100
as its supported inputs. It distinguishes them by length, uses
the explicit future tape formulas above, computes all selected
launch ages and tap spacings, and fits the needed cells backwards.
The two rows can differ at many cells. They have the same patch
interval for each n, the 533-cell Canal period to the west and a
blank eastern background.

## Verification

```sh
lake build Rule30.QueueVetoDeliveryResult
make orbit_fast
python3 -m unittest discover -s tests -p test_queue_veto_delivery.py
python3 -m research queue_veto_delivery --backend avx512
```

For n = 0 the positive first launch at command 21 already occurs
at tick 68,708,693,442,560. The later launch at 118 needs a 242-bit
tick count. The [independent check](queue_veto_delivery.py) replays
the compiled source and its real launch arithmetic separately from
an accelerated physical experiment using much shorter dates and
prescribed gaps. With gaps 1, 2, 3, 17, 32 and 7, all five earlier
highs are blocked on a single unedited row, then the first fixed
report arrives at tick 53,501. Each early blocker flip is also
tested independently. The control stays quiet through that date
and 15 more ticks. The exact long schedule and all-time claims
come from Lean.
