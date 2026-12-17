# One Sentry watches a generated mark and a productive loop

A cyclic tag program has two instructions. On a one, slot 0 appends
`10` and slot 1 appends `00`. On a zero either slot just pops the
head. The phase advances after every pop. The event to recognize is
**slot 1 about to read a one**. Empty tape is silent.

The detector checks for **01 at sites 0 and 1 every tick**, starting
at installation. It is exact for the seven tapes through length two.
One of the negatives, `10`, continues to generate fresh data forever.
The positive tape `1` generates its own first mark. The two orbits
use the same receiver and two periodic backgrounds.

| Tape | Tape at slot 1 | Launch tick | First 0110 at 25–28 | First report | Permanent silence certified |
| --- | --- | ---: | ---: | ---: | ---: |
| Empty | — | — | 2,759 | Never | 3,140 |
| 0 | Empty | 3 | 1,879 | Never | 2,220 |
| 1 | 10 | 305 | 1,759 | 2,140 | — |
| 00 | 0 | 3 | 3,059 | Never | 4,780 |
| 01 | 1 | 3 | 7,179 | 12,186 | — |
| 10 | 010 | 2,433 | 3,059 | Never | 3,330 |
| 11 | 110 | 2,433 | 6,259 | 16,670 | — |

The 0110 pulse is ambiguous on every tape. The proof uses the closed
set of receiver prefixes to certify all future ticks on negatives.
The numerical replay stops at 29,140, after the last diagnostic
certificate. No horizon appears in the alarm theorem.

## Where does the input go?

The 155-period wall, receiver 0xABF1DE4 at sites 1–28 and spacer
0x4F6FE at 29–47 are fixed. Pack w with the usual [Queue](../../compass_queue/overview/README.md)
body B and compute its age E = B(w)+1. Start with the word 1 shifted
left 16 places. Apply the moving Rule 30 update
`x XOR ((x >> 1) OR (x >> 2))` for 1+E ticks. Place these 17 bits at
48–64 with the least significant at the left. All sites farther right
are zero. The seven initial ages give seven distinct patches.

On rays moving right one site per tick, the header at 64–65 is always
`10`. Read the current slot's bit and append a literal zero to obtain
its instruction. The [reader](../../../Rule30/WatchHeadCycleRead.lean) recovers
the tape in a moving band and computes the next launch. The alarm
checks the fixed pair directly and ignores all this information.

## A live negative

On input `10` slot 0 turns the tape into `010`. Slot 1 consumes the
zero and restores `10`. At every pair i starting with zero, the
calibrated bands in that single orbit read those two tapes at ticks

- 39 × 64ⁱ − 39 for `10`
- 2,472 × 64ⁱ − 39 for `010`

The first two pairs start at 0 and 2,457. The next starts at 159,705.
[The loop proof](../../../Rule30/WatchHeadCycleLoop.lean) checks every transition,
including those beyond the replay. The tape cycles while its physical
addresses and waiting times grow. The stationary receiver has already
entered a permanently silent region by tick 3,330. This also limits
what the example shows. No later symbol can wake that receiver.

## Which cell affects the outcome?

For every nonempty input ray 57 at the second opening carries the
mark bit. In five separate diagnostic trajectories, invert this one
bit at the listed physical position. Leave all other sites alone.

| Tape | Tick | Site | New outcome |
| --- | ---: | ---: | --- |
| 1 | 305 | 362 | Silent forever |
| 00 | 3 | 60 | First report at 330 |
| 01 | 3 | 60 | Silent forever |
| 10 | 2,433 | 2,490 | Silent forever |
| 11 | 2,433 | 2,490 | Silent forever |

Thus every positive loses its report. The `00` case shows an effect in
the other direction too. On `10` the edited cell cannot reach site 1
before tick 4,922. The receiver is already closed by then. The bit
alone is insufficient on arbitrary histories. The main simulations
use no interventions.

## Verification

[Source](../../../Rule30/WatchHeadCycleSource.lean) classifies the program.
[Row](../../../Rule30/WatchHeadCycleRow.lean) verifies the installation and taps.
[Pulse](../../../Rule30/WatchHeadCyclePulse.lean) proves first reports and
silence. [Run](../../../Rule30/WatchHeadCycleRun.lean) proves the simulation
including the quiet interval of every transition.
[Edit](../../../Rule30/WatchHeadCycleEdit.lean) and [Tap](../../../Rule30/WatchHeadCycleTap.lean)
connect the diagnostic results to the physical bit at the marked slot.

~~~sh
lake build Rule30.WatchHeadCycleTap Rule30.WatchHeadCycleLoop
make orbit_fast
python3 -m research watch_head_cycle --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_cycle.py
g++ -O3 -march=native -std=c++17 native/watch_head_first_search.cpp -o /tmp/first-search
/tmp/first-search --cycle 19
~~~

The search uses AVX-512 when available and a scalar fallback. It
discards early contacts and candidates unresolved by the cutoff.
Lean checks the selected layout independently. A receiver for
arbitrarily late first marks on a universal program remains open.
