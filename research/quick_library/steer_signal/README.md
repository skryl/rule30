# A halt detector at one physical cell

For the [growing steering word](../steer_word/README.md), watch
only site 0. The first time the last twelve readings match

```
10?????????0
```

stop the simulator. A question mark accepts either bit. In other
words, for **every** t starting at zero, check for 1 at t, 0 at t+1,
and 0 at t+11. No one supplies a sampling schedule or an estimate of
the running time.

This detects the stop condition of one specific machine. Whether this
machine can simulate a universal source remains open. The same test
has no established connection to halting on Queue or Bell.

## Two inputs differing at site 183

Use the literal word `0x47899649282e86f000000001c5b8` from site 49
upward, least significant bit first. For a second run change just
bit 134 in the initial word. Both runs use the same thirty-cell
controller and the same periodic backgrounds.

| Observation | First input | Second input |
| --- | ---: | ---: |
| Passes completed with no turn | 23 | At least 23 |
| Decision at site 69, tick 264 | 1 | 0 |
| First difference between sites −137 and 0 | 482 | Never |
| First completed signal at site 0 | 485 | Never |

The timing of the two decisions, the difference of one initial site,
eventual detection and permanent silence are proved in
[Lean](../../../Rule30/QuickLibrarySteerSignalRead.lean). The two exact first
arrival dates in the table come from independent finite replays.
The second run reaches an invariant with no future turn. In neither
run does anyone change a cell during evolution.

## Why there are no false positives

The intact background repeats every 137 sites and shifts right by 25
sites per tick. In eleven ticks it moves 275 sites, equivalent to a
single site. When site 0 reads 1 then 0, Rule 30 forces its original
left neighbor to have been 1. Eleven ticks later that 1 is at site
0 on the intact background. A final zero therefore certifies a
disturbance.

At the start of each live pass the intact background covers the
station and at least 18 sites to its right. This protects every tick
before the next decision. [Signal.afterDecision](../../../Rule30/QuickLibrarySteerHeard.lean)
excludes a completed match before a successful turn, including
observations spanning two passes.

## Why a return is always seen

After a successful decision, the original proof provides a westbound
marker at a distance of at least seven sites. The marker moves 19
sites west in 65 ticks. Stop counting full periods when the distance
falls in 3 through 21. Every such distance forces the three readings.
The following t is relative to the start of that last segment.

```
distance    3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20 21
t           6  4  4  2 12 15 16 14 14 12 13 16 17 18 31 25 37 29 30
```

The [finite certificate](../../../Rule30/QuickLibrarySteerSignal.lean) starts
with 72 known cells and the four cells of the marker. Each tick the
left endpoint moves right by one. At the right endpoint, if the last
known bit is 1 the unknown next bit is immaterial. Otherwise discard
one more cell. Every required reading remains in the known interval.
The kernel checks all nineteen cases. The motion law covers every
larger distance.

## Replay

```sh
make orbit_fast
python3 -m research quick_library_steer_signal
node research/quick_library/steer_signal/quick_library_steer_signal.cjs
python3 -m unittest discover -s tests -p test_quick_library_steer_signal.py
```

The [Python version](quick_library_steer_signal.py) samples one
native orbit and separately checks the steering decisions. The
[JavaScript version](quick_library_steer_signal.cjs) independently
evolves the entire light cone and verifies the marker table. It also
checks each choice of three distinct sample times spanning at most
ten ticks. Every three-bit outcome occurs on the silent background
for each such choice. This last statement is a finite computation.
