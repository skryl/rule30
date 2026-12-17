# A generated bit changes the time of a fixed alarm

The [incrementer](../switch/README.md) adds an initial carry to a
binary word. Here its last sum feeds a stationary two-turn loop.
A high sum starts recurring reports. A low sum keeps the detector
silent forever. The alarm always tests the same spatial pattern.
The row receives no writes after initialization.

Run from the repository root. The third example is a separate
diagnostic that changes only one site after arithmetic has finished.

```sh
make orbit_fast preload_fast
python3 -m research penta_toll_swift_drive 1
python3 -m research penta_toll_swift_drive 1 --phase 0
python3 -m research penta_toll_swift_drive 1 --flip 0
python3 -m research penta_toll_swift_drive --cycles 3
python3 -m research penta_toll_swift_drive --disable
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_drive.py'
```

## The arithmetic run

The input and generated word are both least significant bit first.
An extra zero at the input exposes the final carry as a sum bit. For
an input of length `n`, the loop starts at `T = 208611 (n+1)`.
At this time sites 4 and 7 both hold the last sum emitted by site 5.

| Input | Initial carry | Generated digits | Site 7 at the start of the loop | First alarm |
| --- | --- | --- | --- | --- |
| `1` | 1 | `01` | 1 | 428,457 |
| `1` | 0 | `10` | 0 | Never |
| `1` | 1 | `01` | 1, then changed to 0 | 567,531 |

In the first two runs the initial rows differ only at site 7. In the
third run the initial row is unchanged. The diagnostic edit follows
the observation at tick 417,222. It delays the alarm by 139,074 ticks.
Both reporting runs then match every 278,148 ticks. The all-time proof
covers all finite words and rules out early or intervening matches.

For the arithmetic prefix, the western commands contain literal input
choices. The western background can depend on the word. No command
contains a computed carry. See [the joined program](../../../Rule30/PentaTollSwiftWakeDrive.lean)
and [the arithmetic, detector and delay proofs](../../../Rule30/PentaTollSwiftWakeDriveAlarm.lean).

## The stationary loop

Omit the word to start directly on the loop. One periodic western
background serves every phase and both enable settings. Its two
turns take 139,074 ticks altogether. The enabled packet has only
one varying cell at each return, site 7.

| Tick within the loop | Physical observation when enabled |
| --- | --- |
| 0 | Sites 5, 6 and 7 hold `1, 0, q`. |
| 1 | Site 6 holds `NOT q` by a single Rule 30 update. |
| 2 | Site 5 holds `q`. |
| 11,235 | The fixed spatial pattern matches exactly when `q = 1`. |
| 69,537 | Site 5 receives the complement generated earlier at site 6. |
| 139,074 | Site 7 receives that complement and the next cycle starts. |

The alternative temporal detector uses 39 samples of site −5,590.
The replay checks each complete temporal window and checks the spatial
pattern at every possible launch. Use `--quick` to skip the temporal
scan. The finite replay supplies exactly the portion of the western
background needed by its observations.

See [the four inputs](../../../Rule30/PentaTollSwiftWakeLatch.lean)
and [the one-cell return and sensitivity proofs](../../../Rule30/PentaTollSwiftWakeLatchContact.lean).

## How long a period does the returning cell have?

The stationary bit alternates. A different question is the period of
the trajectory moving one site east per tick through that cell.
At the moment it crosses the switch the bit is actually used in
the next local update. These moving periods are unbounded on the
same run, even though the stationary loop is finite.

For any `n`, look back `2^n` cycles along the trajectory through site 7.
The earlier reading is in the restored western region. Two consecutive
cycles have the same earlier reading and opposite current switch values.
Once enough cycles have passed, at least one therefore disagrees with
its own earlier value. Its trajectory has least period strictly larger
than `2^n`. The first `n` moving digits all agree at the two dates.

In the unedited replay, `differing_rays` lists each delay in ticks and
the cycle indices where the readings differ. For example, with the
default enabled phase and three cycles, the switch at cycle 2 differs
at both 139,074 and 278,148 ticks of delay. These comparisons are
checks on the orbit. They supply no signals to the operation or alarm.

The proofs cover [the trajectory comparison](../../../Rule30/PentaTollSwiftWakeDepth.lean),
[the least period](../../../Rule30/PentaTollSwiftWakeDepthPeriod.lean),
[the standalone loop](../../../Rule30/PentaTollSwiftWakeLatchDepth.lean)
and [the same result after arithmetic](../../../Rule30/PentaTollSwiftWakeDriveDepth.lean).
Related proofs locate high periods at [an intermediate carry](../../../Rule30/PentaTollSwiftWakeDepthRelay.lean)
and [a fixed-site operation](../../../Rule30/PentaTollSwiftWakeDepthClock.lean).

**The stationary loop stores one changing bit and one enable bit.**
Large periods along moving trajectories do not establish a writable
unbounded queue. Repeated arithmetic over the entire generated word
and a universal program remain open.
