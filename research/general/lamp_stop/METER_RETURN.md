# A recurring high bit steers a stationary alarm

One [dispatch](../grid_revisit/VISIT_CYCLE.md) operation increments a
two-bit word. Its updated high bit goes both ways. It becomes the high
operand of two later operations to the east. It also controls whether
`11010100` ever occurs at physical site zero, reading one cell on eight
consecutive ticks. There is no timer or moving probe in the alarm test.

**The startup selects one visit.** The western patch is fitted against
the source's earlier evolution. The proof does not yet give a receiver
that waits for an unknown visit, or a halting reduction.

## What the orbit does

Choose a source parameter `a` and a visit `j` satisfying
`a + 17 + j = 2375 + 8192 k`. At tick `T = 227 + 12 j`, a single cell
has the updated high value `d`. If the two low bits of `k` are `h b`,
then `d = h XOR b`. One installed polarity bit `p` specifies which
value to recognize.

| Input | After increment | High | Alarm if p = 1 |
|---|---|---|---|
| 00 | 01 | 0 | Silent forever |
| 01 | 10 | 1 | Rings |
| 10 | 11 | 1 | Rings |
| 11 | 00 | 0 | Silent forever |

At the visit, rays 0 through 35 certify the eastern operation. Ray 35
is the physical cell at `pin = 873 + 20 r`, with `r = 2(T+4)`.
Eight cells immediately to its west read `11100000` in increasing site
order. Across all four inputs this adapter emits the same first four
pair values `3030`. Its next trits select one of two paths through a
common plate.

```text
  west                                                     east
  site 0     pulse train     charge   polarity    adapter    d
      |  <----------------- (d XOR p) <-------- 11100000 <---+--->
                                                            |    next two
                                                           ray   high reads
                                                            35
```

At tick `T+4` the common landing arrangement is in place. The arrival
cost at the receiver is `47 + r + (d XOR p)`. Only the shorter path
beats the [terminal checkerboard](METER_LIVE.md). If the detector
word occurs, its last tick is `T + 4 + 52 + 30(47+r)`. In the other
case site zero stays high from that time onward. A backward argument
using the motif `010` in the clock excludes every earlier false alarm,
including observation windows crossing the handoff.

The eastern dispatch continues indefinitely. The next two high reads
occur at ticks `T + 73066` and `T + 98302`. The following output at
`T + 98304` equals `d XOR ((k+1) mod 2)`. A diagnostic change of just
the cell at `(T,pin)` changes the detector decision, both later reads
and that output. The two later arguments and low operand are unchanged.
The ordinary orbit uses no such change.

## Preparation and its limitation

The initial eastern part consists of the source through ray 35, followed
to the east by its usual 20-site period. The western exterior has
period two. To prepare their join, simulate the source's pair on rays
35 and 34 for the ticks strictly before `T`. Invert the western segment
against that stream to obtain the stated adapter and landing geometry.
This uses startup information from the computation. It can encode
information about the answer even though the receiver at tick `T` is
common to all four states. The preparations for different `a` or `j`
are not interchangeable. The single-cell intervention holds that
preparation fixed and tests whether the physical result is really used.

## Replay

```sh
python -m research.general.lamp_stop.meter_return 10550 0
python -m research.general.lamp_stop.meter_return 10550 0 --flip
python -m research.general.lamp_stop.meter_return 10550 0 --accept 0
```

The first example reaches `01 → 10`. Site zero ends its first alarm
word at tick 15553, and both later reads are 1. The diagnostic flip
makes the alarm silent and both reads 0. The third run reverses the
detector polarity alone. The simulator checks the entire prehistory
and 128 ticks beyond the predicted decision. Infinite absence on the
silent branch is a Lean result.

## Proofs

* [ReturnWord](../../../Rule30/LampStopMeterReturnWord.lean) and
  [ReturnGate](../../../Rule30/LampStopMeterReturnGate.lean) give the raw
  register and four-state adapter.
* [ReturnWest](../../../Rule30/LampStopMeterReturnWest.lean),
  [ReturnClock](../../../Rule30/LampStopMeterReturnClock.lean) and
  [ReturnStart](../../../Rule30/LampStopMeterReturnStart.lean) establish
  the path and clock safety at all times.
* [ReturnPrepare](../../../Rule30/LampStopMeterReturnPrepare.lean)
  constructs the initial row and proves periodic exteriors.
  [ReturnAlarm](../../../Rule30/LampStopMeterReturnAlarm.lean) and
  [ReturnReuse](../../../Rule30/LampStopMeterReturnReuse.lean) prove
  `alarm`, `joint` and the one-site diagnostic `doubleUse`.
