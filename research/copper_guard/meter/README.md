# Counting westbound clearances

The [Guard packet code](../overview/README.md) admits a test that runs in
parallel with the computation. At each genuine Queue visit sample
its current value. The first high visit is the row **immediately after
the first marked write**. No old-end scan, tape comparison, tap
calibration, launch age or extra delay enters this test.

**Genuine visits are still essential.** Taking the test alone at every
tick gives arbitrarily long false reports on every quiet input. Each
counter uses eight bits, but physical depths are unbounded. These are
measurements of an ordinary Rule 30 orbit. The counters and the visit
qualification remain external.

## Measurement

The panel has fixed strobe period P. At physical tick `P n`, for
positive n, the source site is `P n + source` in absolute coordinates.

1. Check that the source is high. Let D be the distance to the first
   high strictly to its west.
2. Increment counters 1 through D, saturating each at 156. Start all
   counters at zero. Never reset them during the computation.
3. The test is high when any counter equals 155.

Between strobes keep the preceding values. Each D is finite on these
positive strobes. [Strip](../../../Rule30/CopperGuardStrip.lean) proves that
the blank interval at depth d is equivalent to the physical westbound
probe reaching d. Thus the counters can be defined from the current
row without waiting for a probe to complete its flight.

[Meter](../../../Rule30/CopperGuardMeter.lean) proves the exact value. For
each d, let r be the first panel rank whose distance is at least d.
If a and b are the installation and current ages in strobes, the
counter is

```text
min(156, floor(b / 2^r) − floor(a / 2^r)).
```

Every rank occurs for some d. The instrument does not have to know
the ages or the correspondence between ranks and depths.

## Why 155 works

Suppose at least one nonempty packet has been appended. Let L be
`2^k` for the address k just before the **last** packet. The initial
age a is at most L. At a genuine visit the launch age b is confined
by the final packet, even when a prefix has been consumed.

| Final packet | Possible b/L |
| --- | --- |
| Ordinary 0010 | (2468, 2469], 2472, 2496, 2560, 4096 |
| Ordinary 0011 | (3492, 3493], 3496, 3520, 3584, 4096 |
| Fresh 1110 | (2486, 2487] |

A fresh flag gives count 155 at scale `16 L`. Every ordinary case
misses the interval [2480, 2496) and all its dyadic rescalings. The
age subtraction cannot manufacture a hit at a finer scale.
[Scale](../../../Rule30/CopperGuardScale.lean) and
[WindowCount](../../../Rule30/CopperGuardWindowCount.lean) check the bounds.
Before any nonempty append, the preceding argument about a need
not apply. [Delete](../../../Rule30/CopperGuardDelete.lean) excludes the count
for **every** deletion-only prefix, using the last two removed bits.

[Ledger](../../../Rule30/CopperGuardLedger.lean) proves the ordinary-packet
invariant before the first flag. [Chronology](../../../Rule30/CopperGuardChronology.lean)
relates actual Queue visits to elapsed ages for arbitrary programs.
[Observe](../../../Rule30/CopperGuardObserve.lean) proves `firstReading` and
`detectsReading` for the installed system. If i is the first marked
source step, the first high visit is after exactly `4i+4` pops.

## Out-of-sequence reports

[Aliases](../../../Rule30/CopperGuardAliases.lean) proves both limitations for
all inputs. Every fixed finite range of depths eventually saturates.
At arbitrarily late times, the full test stays high for arbitrarily
many consecutive ticks. In particular all ages in
`[155 × 2^r, 156 × 2^r)` give a high for any r with `2^r > a`.
The high windows alone cannot arm a halt receiver.

## Replay

```sh
lake build Rule30.CopperGuardAliases
python3 -m unittest discover -s tests -p 'test_copper_guard*.py'
c++ -O3 -std=c++17 native/copper_guard_meter.cpp -o /tmp/guard-meter
/tmp/guard-meter
```

The [native replay](../../../native/copper_guard_meter.cpp) evolves the exact
right-moving projection on rays −126 through +1 from a seed of
`11` on zeros. The omitted lower rays can never affect this interval.
The compact panel has period 32 and no program header. The example
compares the launch ages for one initial packet with the last slot
marked, using the same source-independent meter for both inputs.

| Packet | First unqualified high | Elapsed tick at pop 4 | Depths high at pop 4 |
| --- | ---: | ---: | --- |
| 0010 | 4,960 | 52,064 | none |
| 0011 | 4,960 | 325,864,288 | 50, 51, 52 |

The visits at elapsed ticks 0, 96, 864 and 2,912 are low on both
inputs. The largest distance encountered in the long test is 67.
An independent `orbit_fast` test checks every strobe of the shorter
trajectory. These checks exercise the compact physical meters.
The full program and event-chain argument is in Lean.
