# An empty queue, a missed packet and a catch

The cyclic tag program `(10, 0)` alternates appending `10` and `0`
when the next bit is one. A zero is simply deleted. On input `010`
the queue runs out after consuming a zero it wrote itself. **Two
copies of the same physical packet follow. The first misses and the
second breaks the clock at site 2.** On input `011` the program
keeps writing forever. No copy reaches the receiver and the clock
keeps its original rhythm forever.

[Drain.intrinsic and Drain.ordinary](../../../Rule30/CompassQueueFlareResendDrainResult.lean)
prove this equivalence for these two inputs at every station distance.
This is a restricted example. The quiet input establishes a protective
pattern by tick 9, before the active input has finished running. The
proof gives no way to decide an arbitrary future halt.

## One literal input change

Place 27 bits at sites 9 through 35, least significant bit first.
Use the Flare background bit 38+i to the west and zeros to the east.
The patch is `0x4412478` for `010` and `0x4512478` for `011`. Read
the three literal input bits at sites 32, 31 and 29. **Only site 29
changes.** The header is `100` at sites 35 through 37. The installer
takes the third input bit directly. It never evaluates the program.

The [Binary reader](../../../Rule30/CompassQueueFlareResendDrainRun.lean)
uses a moving reference and a command schedule to identify the queue
states. It is external. The physical alarm just sees two consecutive
lows at site 2, with no reference, schedule or reader action.

| Command | Tick on `010` | Queue | Tick on `011` | Queue |
|---|---:|---|---:|---|
| 0 | 0 | `010` | 0 | `011` |
| 1 | 3 | `10` | 3 | `11` |
| 2 | 21 | `00` | 21 | `10` |
| 3 | 33 | `0` | 153 | `010` |
| 4 | 57 | empty | 177 | `10` |

Each live state has a unique next move. At tick 57 on the first run
only the rank-four empty state parses, and no move exists. On the
second run commands 2 and 4 agree in both phase and tape. This
[productive loop](../../../Rule30/CompassQueueFlareResendDrain.lean) continues
indefinitely even as the physical intervals between commands increase.

## What the receiver sees

The gate on the `010` run is open at tick 31. The only occurrences of
`111101` at sites 17 through 22 through the first catch start at 226
and 272. Their four middle cells become `0000` one tick later.

* The first copy completes at tick 227. Phase 7 misses.
* The second completes at tick 273. Phase 9 accepts it. This is the
  first catch of any kind, including contacts without this signature.
* The first `00` at site 2 ends at 303. This is also the first
  violation of the eleven-tick rhythm. The first `0011` across
  sites −2 through 1 follows at 304.

The [retry theorem](../../../Rule30/CompassQueueFlareResendDrainPulse.lean)
also applies the general [two-phase delivery bound](../flare_resend_train/README.md).
After opening, two copies 46 ticks apart must force a catch by the
second completion. This bound is conditional on their reaching the
receiver. For `011` the protective pattern persists and excludes
every such copy.

For station n ≥ 0, shift the patch, background phase, input,
moving taps, packet and receiver 13n sites east. The queue times
and catch are unchanged. Both fixed alarms take 26n more ticks.

## Which cells matter

On the halting orbit, the high at tick 3 appends the final zero.
At tick 21 it waits behind the last original input bit. At tick 33
it is the only bit left. Changing its physical tap at that moment
also changes the empty-state tap at tick 57 from zero to one.

The following are separate **diagnostic** runs. Each flips one
cell once, then resumes ordinary Rule 30. All coordinates are for
station zero. Packet times count completions.

| Single edit at (tick, site) | Tap at (33, 61) | Tap at (57, 83) | Packets through 273 | First spatial alarm |
|---|---:|---:|---|---:|
| None | 0 | 0 | 227, 273 | 304 |
| Writer (3, 34) | 1 | 1 | 194, 260 | 326 |
| Pending (21, 49) | 1 | 0 | none | 2350 |
| Reread (33, 61) | 1 | 1 | 260 | 601 |
| Empty (57, 83) | 0 | 1 | 227 | 601 |

The [one-cell comparisons](../../../Rule30/CompassQueueFlareResendDrainVeto.lean)
show that the reread edit removes every false-head parse at tick 33
and the empty edit removes every empty parse at tick 57, at all ranks.
[Binary.noEmpty](../../../Rule30/CompassQueueFlareResendDrainEmpty.lean) applies
to any Binary clock with its rightmost difference at that empty tap.
These are dependencies of particular cells. The writer edit changes
the reread without changing the pending cell. The pending edit changes
the reread without changing the empty tap. There is no proof of a
single exclusive path. Every diagnostic eventually rings.

Lean verifies the [packet windows](../../../Rule30/CompassQueueFlareResendDrainTests.lean)
and [first spatial alarms](../../../Rule30/CompassQueueFlareResendDrainDelay.lean).
The independent replay checks all displayed taps, packets and alarm
times directly and can use the AVX backend. Only Lean proves silence
at every future tick.

```sh
python3 -m research compass_queue_flare_resend_drain
python3 -m research compass_queue_flare_resend_drain --station 13 --backend python
python3 -m unittest discover -s tests -p 'test_compass_queue_flare_resend_drain.py'
lake build Rule30.CompassQueueFlareResendDrainResult
```
